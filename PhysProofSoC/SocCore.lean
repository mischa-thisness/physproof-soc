import LeanOS.Rv64Isa
import LeanOS.SecurityProof
import LeanOS.Sv39Mmu
import LeanOS.Stage3Isa
import PhysProofSoC.Mac61Tile
import PhysProofSoC.LandauerTile

/-!
# PhysProofSoC.SocCore — Deterministic 4-Phase Stage-3 RV64GC + Verified `custom-0` SoC RTL Model

Cycle-accurate, strictly non-speculative, cacheless System-on-Chip synchronous FSM (`rtlStep`)
for `PhysProof-SoC v0.2`:
- **4-Phase Synchronous FSM (`fetch -> decode -> exec -> wb`):** Zero speculation, zero shared
  caches, fixed 4-cycle instruction retirement refining `LeanOS.Stage3Isa.stepStage3` (and
  backward-compatible with `LeanOS.Rv64.stepSecure`).
- **Full RV64I + RV64M (`mul`/`mulh`/`mulhsu`/`mulhu`/`div*`/`rem*` + `*w`) + RV64W
  (`addiw`/`slliw`/`srliw`/`sraiw`/`addw`/`subw`/`sllw`/`srlw`/`sraw`) + Zicsr + S-Mode CSRs
  (`sstatus`/`stvec`/`sscratch`/`sepc`/`scause`/`stval`/`satp`/`sret`/`sfence.vma`).**
- **8-Entry Hardware-Locked Priority PMP (`pmpaddr0..7` + 8 lock bytes in `pmpcfg0`):**
  Every `L=1` byte and its address latch are immutable until hardware reset.
- **Live 3-Level Sv39 MMU (`translateStage3`):** Separates Sv39 Page Faults (`mcause = 12/13/15`)
  from Physical Vault PMP Access Faults (`mcause = 1/5/7`), with physical `vaultCe = false` and
  `vaultRdataBus = 0#64` on every non-M-mode clock cycle.
- **Verified `custom-0` (`0x0B`) Hardware ISA Instructions:**
  - `pp.mac61 rd, rs1, rs2, rs3` (R4-type, `funct3 = 0, fmt = 0`): 1-instruction constant-time
    $\mathbb{F}_{2^{61}-1}$ Wegman–Carter MAC directly executing `hwMac61`.
  - `pp.zeroize rd, rs1` (R-type, `funct3 = 1, funct7 = 0, rs2 = 0`): M-mode-only 1-cycle Secret
    Vault SRAM zeroizer returning exact Landauer erased-bit count (`popcount64 oldWord`) in `rd`
    and updating `merasure`/`mtoggle`; unconditionally traps `mcause = 2` in U/S-mode with
    `vaultZeroize = false`.
- **Physically `CE`-Gated Secret Vault SRAM (`0x8000_1000..0x8000_1FFF`) + M-Mode MAC61/Zeroizer
  MMIO (`0x1000_1000..0x1000_1047`) + Landauer Telemetry CSRs (`merasure = 0xBC0`, `mtoggle = 0xBC1`).**
-/

namespace PhysProofSoC.SocCore

open LeanOS.Rv64
open LeanOS.SecurityProof
open LeanOS.Sv39Mmu
open LeanOS.Stage3Isa
open PhysProofSoC.Mac61Tile
open PhysProofSoC.LandauerTile

/-! ### Extended SoC MMIO, Supervisor CSRs & Telemetry CSR Addresses -/

/-- Constant-time hardware $\mathbb{F}_{2^{61}-1}$ Wegman–Carter MAC MMIO window (M-mode only). -/
def MAC61_BASE        : BitVec 64 := 0x10001000#64
def MAC61_K1_ADDR     : BitVec 64 := 0x10001000#64
def MAC61_K2_ADDR     : BitVec 64 := 0x10001008#64
def MAC61_MSG_ADDR    : BitVec 64 := 0x10001010#64
def MAC61_TAG_ADDR    : BitVec 64 := 0x10001018#64
def MAC61_EXP_ADDR    : BitVec 64 := 0x10001020#64
def MAC61_VERIFY_ADDR : BitVec 64 := 0x10001028#64

/-- 1-cycle hardware Vault slot zeroizer MMIO strobe (M-mode only). -/
def VAULT_ZEROIZE_ADDR : BitVec 64 := 0x10001040#64

/-- Standard RISC-V Supervisor-mode CSR addresses (Privileged Spec v1.12 §4.1). -/
def CSR_SSTATUS  : BitVec 12 := 0x100#12
def CSR_STVEC    : BitVec 12 := 0x105#12
def CSR_SSCRATCH : BitVec 12 := 0x140#12
def CSR_SEPC     : BitVec 12 := 0x141#12
def CSR_SCAUSE   : BitVec 12 := 0x142#12
def CSR_STVAL    : BitVec 12 := 0x143#12

/-- `sstatus` writable mask over `mstatus` (UXL, MXR, SUM, SPP, UBE, SPIE, SIE). -/
def SSTATUS_MASK : BitVec 64 := 0x00000002000DE122#64

/-- Custom M-mode read-only Landauer bit-erasure & Hamming-toggle telemetry CSRs.
    Bits `[11:8] = 0b1011`: bits `[9:8] = 11` (`PRIV_M` minimum privilege). -/
def CSR_MERASURE : BitVec 12 := 0xBC0#12
def CSR_MTOGGLE  : BitVec 12 := 0xBC1#12

/-- Predicate identifying the SoC-extension M-mode MMIO peripheral window (`0x1000_1000..0x1000_1047`). -/
def inSocMmio (a : BitVec 64) : Bool :=
  MAC61_BASE <= a && a < MAC61_BASE + 0x48#64

/-- Predicate identifying an extended SoC telemetry CSR (`0xBC0` or `0xBC1`). -/
def isSocTelemetryCsr (csr : BitVec 12) : Bool :=
  csr == CSR_MERASURE || csr == CSR_MTOGGLE

/-- Predicate identifying an S-mode CSR tracked beyond `Stage3State`. -/
def isSmodeExtCsr (csr : BitVec 12) : Bool :=
  csr == CSR_SSTATUS || csr == CSR_STVEC || csr == CSR_SSCRATCH ||
  csr == CSR_SEPC || csr == CSR_SCAUSE || csr == CSR_STVAL

/-- Predicate identifying any SoC extension CSR not handled by `LeanOS.Stage3Isa.readCsr3/writeCsr3`. -/
def isSocExtensionCsr (csr : BitVec 12) : Bool :=
  isSocTelemetryCsr csr || isSmodeExtCsr csr

/-! ### Verified `custom-0` (`0x0B`), Extended RV64M & S-Mode Encoders and Decoder -/

/-- Standard RISC-V `custom-0` major opcode (`0b0001011 = 0x0B`). -/
def OPCODE_CUSTOM0 : BitVec 7 := 0b0001011#7

/-- Encode `pp.mac61 rd, rs1, rs2, rs3` (R4-type `custom-0`, `funct3 = 0`, `fmt = 0`):
    computes `rd := hwMac61 (r rs1) (r rs2) (r rs3)` = `(k1 * msg + k2) mod (2^61 - 1)`. -/
def encPpMac61 (rd rs1 rs2 rs3 : BitVec 5) : BitVec 32 :=
  rs3 ++ 0b00#2 ++ rs2 ++ rs1 ++ 0b000#3 ++ rd ++ OPCODE_CUSTOM0

/-- Encode `pp.zeroize rd, rs1` (R-type `custom-0`, `funct3 = 1`, `funct7 = 0`, `rs2 = 0`):
    M-mode-only 1-cycle Vault slot zeroize returning exact `popcount64 oldWord` in `rd`;
    traps `CAUSE_ILLEGAL_INSN (2)` in U-mode and S-mode. -/
def encPpZeroize (rd rs1 : BitVec 5) : BitVec 32 :=
  0b0000000#7 ++ 0#5 ++ rs1 ++ 0b001#3 ++ rd ++ OPCODE_CUSTOM0

private def encOpM (opcode : BitVec 7) (funct3 : BitVec 3) (rd rs1 rs2 : BitVec 5) : BitVec 32 :=
  0b0000001#7 ++ rs2 ++ rs1 ++ funct3 ++ rd ++ opcode

def encMulh   (rd rs1 rs2 : BitVec 5) : BitVec 32 := encOpM 0b0110011#7 0b001#3 rd rs1 rs2
def encMulhsu (rd rs1 rs2 : BitVec 5) : BitVec 32 := encOpM 0b0110011#7 0b010#3 rd rs1 rs2
def encDiv    (rd rs1 rs2 : BitVec 5) : BitVec 32 := encOpM 0b0110011#7 0b100#3 rd rs1 rs2
def encRem    (rd rs1 rs2 : BitVec 5) : BitVec 32 := encOpM 0b0110011#7 0b110#3 rd rs1 rs2
def encMulw   (rd rs1 rs2 : BitVec 5) : BitVec 32 := encOpM 0b0111011#7 0b000#3 rd rs1 rs2
def encDivw   (rd rs1 rs2 : BitVec 5) : BitVec 32 := encOpM 0b0111011#7 0b100#3 rd rs1 rs2
def encDivuw  (rd rs1 rs2 : BitVec 5) : BitVec 32 := encOpM 0b0111011#7 0b101#3 rd rs1 rs2
def encRemw   (rd rs1 rs2 : BitVec 5) : BitVec 32 := encOpM 0b0111011#7 0b110#3 rd rs1 rs2
def encRemuw  (rd rs1 rs2 : BitVec 5) : BitVec 32 := encOpM 0b0111011#7 0b111#3 rd rs1 rs2

/-- Supervisor trap return `SRET` (`0x1020_0073`, RISC-V Privileged Spec §3.3.2). -/
def encSret : BitVec 32 := 0x10200073#32

/-- Complete `PhysProof-SoC v0.2` decoded instruction AST extending `LeanOS.Stage3Isa.Stage3Instr`. -/
inductive SocInstr where
  | stage3    (i : Stage3Instr)
  -- Extended RV64M (completing the full RISC-V M standard extension alongside Stage3Isa)
  | mulh      (rd rs1 rs2 : BitVec 5)
  | mulhsu    (rd rs1 rs2 : BitVec 5)
  | div       (rd rs1 rs2 : BitVec 5)
  | rem       (rd rs1 rs2 : BitVec 5)
  | mulw      (rd rs1 rs2 : BitVec 5)
  | divw      (rd rs1 rs2 : BitVec 5)
  | divuw     (rd rs1 rs2 : BitVec 5)
  | remw      (rd rs1 rs2 : BitVec 5)
  | remuw     (rd rs1 rs2 : BitVec 5)
  -- Supervisor trap return
  | sret
  -- Verified custom-0 (0x0B) Hardware ISA Instructions
  | ppMac61   (rd rs1 rs2 rs3 : BitVec 5)
  | ppZeroize (rd rs1 : BitVec 5)
  deriving DecidableEq, Repr

/-- Exact 32-bit `PhysProof-SoC v0.2` decoder extending `LeanOS.Stage3Isa.decodeStage3`.
    All valid `Stage3Isa` instructions decode cleanly as `.stage3 (decodeStage3 w)`. -/
def decodeSoc (w : BitVec 32) : SocInstr :=
  let opcode := w.extractLsb' 0 7
  let rd     := w.extractLsb' 7 5
  let funct3 := w.extractLsb' 12 3
  let rs1    := w.extractLsb' 15 5
  let rs2    := w.extractLsb' 20 5
  let fmt    := w.extractLsb' 25 2
  let rs3    := w.extractLsb' 27 5
  let funct7 := w.extractLsb' 25 7
  if opcode == OPCODE_CUSTOM0 then
    if funct3 == 0b000#3 && fmt == 0b00#2 then
      .ppMac61 rd rs1 rs2 rs3
    else if funct3 == 0b001#3 && funct7 == 0b0000000#7 && rs2 == 0#5 then
      .ppZeroize rd rs1
    else
      .stage3 (.base (.illegal w))
  else if w == encSret then
    .sret
  else if opcode == 0b0110011#7 && funct7 == 0b0000001#7 then
    if funct3 == 0b001#3 then .mulh rd rs1 rs2
    else if funct3 == 0b010#3 then .mulhsu rd rs1 rs2
    else if funct3 == 0b100#3 then .div rd rs1 rs2
    else if funct3 == 0b110#3 then .rem rd rs1 rs2
    else .stage3 (decodeStage3 w)
  else if opcode == 0b0111011#7 && funct7 == 0b0000001#7 then
    if funct3 == 0b000#3 then .mulw rd rs1 rs2
    else if funct3 == 0b100#3 then .divw rd rs1 rs2
    else if funct3 == 0b101#3 then .divuw rd rs1 rs2
    else if funct3 == 0b110#3 then .remw rd rs1 rs2
    else if funct3 == 0b111#3 then .remuw rd rs1 rs2
    else .stage3 (.base (.illegal w))
  else
    .stage3 (decodeStage3 w)

/-! ### Physical Hardware Vault Chip-Enable, 8-Entry PMP Lock Wires & State Projections -/

/-- Hardware Vault Chip-Enable gate: asserted ONLY in M-mode (`PRIV_M`) for Vault addresses
    permitted by PMP. Physically `false` on every U-mode or S-mode clock cycle. -/
def hwVaultCe (priv : BitVec 2) (addr : BitVec 64) (pmpOk : Bool) : Bool :=
  (priv == PRIV_M) && inVault addr && pmpOk

/-- Hardware Vault Write-Enable gate: asserted ONLY when `hwVaultCe` is asserted on a store. -/
def hwVaultWe (priv : BitVec 2) (addr : BitVec 64) (pmpOk isWrite : Bool) : Bool :=
  hwVaultCe priv addr pmpOk && isWrite

/-- Hardware Vault Read-Data Mux: forces `0#64` on the data bus whenever `vaultCe = false`. -/
def hwVaultRdataBus (vaultCe : Bool) (rawWord : BitVec 64) : BitVec 64 :=
  if vaultCe then rawWord else 0#64

/-- Hardware Vault Zeroize Strobe gate: asserted ONLY in M-mode on a zeroize request. -/
def hwVaultZeroizeEn (priv : BitVec 2) (req : Bool) : Bool :=
  (priv == PRIV_M) && req

/-- Extract all 8 physical hardware PMP lock bits (`pmpcfg0` bits `7, 15, 23, 31, 39, 47, 55, 63`). -/
def pmpLockWireVec (pmpcfg0 : BitVec 64) : BitVec 8 :=
  let l0 : BitVec 8 := if pmpEntryLocked8 pmpcfg0 ⟨0, by decide⟩ then 0x01#8 else 0#8
  let l1 : BitVec 8 := if pmpEntryLocked8 pmpcfg0 ⟨1, by decide⟩ then 0x02#8 else 0#8
  let l2 : BitVec 8 := if pmpEntryLocked8 pmpcfg0 ⟨2, by decide⟩ then 0x04#8 else 0#8
  let l3 : BitVec 8 := if pmpEntryLocked8 pmpcfg0 ⟨3, by decide⟩ then 0x08#8 else 0#8
  let l4 : BitVec 8 := if pmpEntryLocked8 pmpcfg0 ⟨4, by decide⟩ then 0x10#8 else 0#8
  let l5 : BitVec 8 := if pmpEntryLocked8 pmpcfg0 ⟨5, by decide⟩ then 0x20#8 else 0#8
  let l6 : BitVec 8 := if pmpEntryLocked8 pmpcfg0 ⟨6, by decide⟩ then 0x40#8 else 0#8
  let l7 : BitVec 8 := if pmpEntryLocked8 pmpcfg0 ⟨7, by decide⟩ then 0x80#8 else 0#8
  l0 ||| l1 ||| l2 ||| l3 ||| l4 ||| l5 ||| l6 ||| l7

/-- Access the `idx`-th PMP address register (`pmpaddr0..pmpaddr7`) of a `Stage3State`. -/
def pmpAddrAt8 (st : Stage3State) (idx : Fin 8) : BitVec 64 :=
  match idx with
  | ⟨0, _⟩ => st.pmpaddr0
  | ⟨1, _⟩ => st.pmpaddr1
  | ⟨2, _⟩ => st.pmpaddr2
  | ⟨3, _⟩ => st.pmpaddr3
  | ⟨4, _⟩ => st.pmpaddr4
  | ⟨5, _⟩ => st.pmpaddr5
  | ⟨6, _⟩ => st.pmpaddr6
  | ⟨7, _⟩ => st.pmpaddr7

/-- Project `Stage3State` down to Stage-1/2 `SecureState` (for backward-compatible refinement). -/
def toSecureState (st : Stage3State) : SecureState :=
  { pc := st.pc, regs := st.regs, mem := st.mem
  , pmpcfg0 := st.pmpcfg0
  , pmpaddr0 := st.pmpaddr0, pmpaddr1 := st.pmpaddr1
  , pmpaddr2 := st.pmpaddr2, pmpaddr3 := st.pmpaddr3
  , mstatus := st.mstatus, mtvec := st.mtvec, mepc := st.mepc
  , mcause := st.mcause, mtval := st.mtval, satp := st.satp
  , mcycle := st.mcycle, privMode := st.privMode, uartTx := st.uartTx
  , halted := st.halted, trapped := st.trapped }

/-! ### Synchronous FSM Phases, Fetch Status, Observable Hardware Wires & Full SoC State -/

/-- Deterministic 4-phase synchronous FSM state encoding. -/
inductive FsmPhase where
  | fetch
  | decode
  | exec
  | wb
  deriving DecidableEq, Repr

/-- Latched instruction-fetch translation status (separates Sv39 Page Fault from PMP Access Fault). -/
inductive FetchStatus where
  | ok
  | pageFault
  | accessFault
  deriving DecidableEq, Repr

/-- Cycle-by-cycle observable hardware wire bundle (streamed to `soc.wasm` Logic Analyzer
    and proven noninterferent with Secret Vault contents during U-mode execution). -/
structure RtlSignals where
  phase         : FsmPhase   := .fetch
  pc            : BitVec 64  := RESET_PC
  privMode      : BitVec 2   := PRIV_M
  pmpLockBits   : BitVec 8   := 0#8
  vaultCe       : Bool       := false
  vaultWe       : Bool       := false
  vaultRdataBus : BitVec 64  := 0#64
  vaultZeroize  : Bool       := false
  mac61Active   : Bool       := false
  custom0Active : Bool       := false
  sv39Active    : Bool       := false
  uartTxValid   : Bool       := false
  uartTxByte    : BitVec 8   := 0#8
  erasureDelta  : Nat        := 0
  toggleDelta   : Nat        := 0
  deriving DecidableEq, Repr

/-- Complete physical register + microarchitectural latch + peripheral state of `PhysProof-SoC v0.2`. -/
structure SocState where
  arch            : Stage3State := {}
  phase           : FsmPhase    := .fetch
  clkCount        : Nat         := 0
  -- Pipeline / FSM latches
  ir              : BitVec 32   := 0#32
  fetchStatus     : FetchStatus := .ok
  decOp           : SocInstr    := .stage3 (.base (.illegal 0#32))
  pendingArch     : Stage3State := {}
  pendingMacK1    : BitVec 64   := 0#64
  pendingMacK2    : BitVec 64   := 0#64
  pendingMacMsg   : BitVec 64   := 0#64
  pendingMacExp   : BitVec 64   := 0#64
  pendingStvec    : BitVec 64   := 0#64
  pendingSscratch : BitVec 64   := 0#64
  pendingSepc     : BitVec 64   := 0#64
  pendingScause   : BitVec 64   := 0#64
  pendingStval    : BitVec 64   := 0#64
  pendingErasures : Nat         := 0
  pendingToggles  : Nat         := 0
  pendingUartV    : Bool        := false
  pendingUartB    : BitVec 8    := 0#8
  -- Hardware MAC61 peripheral registers
  macK1           : BitVec 64   := 0#64
  macK2           : BitVec 64   := 0#64
  macMsg          : BitVec 64   := 0#64
  macExp          : BitVec 64   := 0#64
  -- Supervisor CSRs (S-mode)
  stvec           : BitVec 64   := 0#64
  sscratch        : BitVec 64   := 0#64
  sepc            : BitVec 64   := 0#64
  scause          : BitVec 64   := 0#64
  stval           : BitVec 64   := 0#64
  -- Hardware Landauer & switching counters
  merasure        : Nat         := 0
  mtoggle         : Nat         := 0
  -- Last-cycle observable wire snapshot
  lastSignals     : RtlSignals  := {}

/-- Construct a reset-vector `SocState` loaded with M-mode ROM (`0x8000_0000`) and
    untrusted Domain A / U-mode payload (`0x8000_2000`). -/
def mkSocState (mRom uRom : List (BitVec 32)) : SocState :=
  let base := mkStage3State mRom uRom []
  { arch := base, pendingArch := base }

/-- Construct a reset-vector Stage-3 `SocState` loaded with M-mode ROM (`0x8000_0000`),
    Domain A code (`0x8000_2000`), and Domain B code (`0x8000_4000`). -/
def mkStage3SocState (mRom domACode domBCode : List (BitVec 32)) : SocState :=
  let base := mkStage3State mRom domACode domBCode
  { arch := base, pendingArch := base }

/-! ### Cycle-Level Execution Helpers (Matching `LeanOS.Stage3Isa.stepStage3` + SoC Extensions) -/

/-- Read a CSR including Landauer telemetry CSRs (`merasure = 0xBC0`, `mtoggle = 0xBC1`)
    and Supervisor CSRs (`sstatus`, `stvec`, `sscratch`, `sepc`, `scause`, `stval`). -/
def readSocCsr (s : SocState) (stf : Stage3State) (csr : BitVec 12) : BitVec 64 :=
  if csr == CSR_MERASURE then BitVec.ofNat 64 s.merasure
  else if csr == CSR_MTOGGLE then BitVec.ofNat 64 s.mtoggle
  else if csr == CSR_SSTATUS then stf.mstatus &&& SSTATUS_MASK
  else if csr == CSR_STVEC then s.stvec
  else if csr == CSR_SSCRATCH then s.sscratch
  else if csr == CSR_SEPC then s.sepc
  else if csr == CSR_SCAUSE then s.scause
  else if csr == CSR_STVAL then s.stval
  else readCsr3 stf csr

/-- Write a CSR, updating either `Stage3State` (via `writeCsr3` with 8-entry PMP locks)
    or the S-mode CSR latches (`stvec`/`sscratch`/`sepc`/`scause`/`stval`). -/
def writeSocCsr (s : SocState) (st : Stage3State) (csr : BitVec 12) (v : BitVec 64) :
    Stage3State × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 :=
  if csr == CSR_SSTATUS then
    ({ st with mstatus := (st.mstatus &&& ~~~SSTATUS_MASK) ||| (v &&& SSTATUS_MASK) },
      s.stvec, s.sscratch, s.sepc, s.scause, s.stval)
  else if csr == CSR_STVEC then (st, v, s.sscratch, s.sepc, s.scause, s.stval)
  else if csr == CSR_SSCRATCH then (st, s.stvec, v, s.sepc, s.scause, s.stval)
  else if csr == CSR_SEPC then (st, s.stvec, s.sscratch, v, s.scause, s.stval)
  else if csr == CSR_SCAUSE then (st, s.stvec, s.sscratch, s.sepc, v, s.stval)
  else if csr == CSR_STVAL then (st, s.stvec, s.sscratch, s.sepc, s.scause, v)
  else (writeCsr3 st csr v, s.stvec, s.sscratch, s.sepc, s.scause, s.stval)

/-- Result of executing the `exec` phase combinational/memory datapath. -/
structure ExecOutcome where
  nextArch      : Stage3State
  nextMacK1     : BitVec 64
  nextMacK2     : BitVec 64
  nextMacMsg    : BitVec 64
  nextMacExp    : BitVec 64
  nextStvec     : BitVec 64
  nextSscratch  : BitVec 64
  nextSepc      : BitVec 64
  nextScause    : BitVec 64
  nextStval     : BitVec 64
  vaultCe       : Bool
  vaultWe       : Bool
  vaultRdata    : BitVec 64
  vaultZeroize  : Bool
  mac61Active   : Bool
  custom0Active : Bool
  uartTxValid   : Bool
  uartTxByte    : BitVec 8
  erasureDelta  : Nat
  toggleDelta   : Nat

/-- Compute exact bit-erasure and toggle delta between pre- and post-instruction PC & destination register. -/
def computeCommitDeltas (oldSt newSt : Stage3State) (rd : BitVec 5) : Nat × Nat :=
  let pcE := bitErasures oldSt.pc newSt.pc
  let pcT := bitToggles oldSt.pc newSt.pc
  let regE := if rd == 0#5 then 0 else bitErasures (readReg3 oldSt rd) (readReg3 newSt rd)
  let regT := if rd == 0#5 then 0 else bitToggles (readReg3 oldSt rd) (readReg3 newSt rd)
  (pcE + regE, pcT + regT)

/-- Zeroize an aligned 8-byte Vault slot `VAULT_BASE + (off &&& 0xFF8#64)` in 1 cycle
    and return `(newMem, erasedBits, toggledBits)`. -/
def hwZeroizeVaultSlot (mem : BitVec 64 → BitVec 8) (off : BitVec 64) :
    (BitVec 64 → BitVec 8) × Nat × Nat :=
  let slotAddr : BitVec 64 := VAULT_BASE + (off &&& 0xFF8#64)
  let oldWord  : BitVec 64 := readU64 mem slotAddr
  let mem' := writeU64 mem slotAddr 0#64
  (mem', bitErasures oldWord 0#64, bitToggles oldWord 0#64)

/-- Top-level `ExecOutcome` builder (keeps `execDatapath` elaboration & proofs fast and modular). -/
def mkOutcome (s : SocState) (next : Stage3State) (rd : BitVec 5 := 0#5)
    (vce vwe : Bool := false) (vrdata : BitVec 64 := 0#64)
    (vzero macAct c0Act uValid : Bool := false) (uByte : BitVec 8 := 0#8)
    (k1 : BitVec 64 := s.macK1) (k2 : BitVec 64 := s.macK2)
    (msg : BitVec 64 := s.macMsg) (exp : BitVec 64 := s.macExp)
    (stvec : BitVec 64 := s.stvec) (sscratch : BitVec 64 := s.sscratch)
    (sepc : BitVec 64 := s.sepc) (scause : BitVec 64 := s.scause)
    (stval : BitVec 64 := s.stval)
    (extraE extraT : Nat := 0) : ExecOutcome :=
  let d := computeCommitDeltas s.arch next rd
  { nextArch := next, nextMacK1 := k1, nextMacK2 := k2, nextMacMsg := msg, nextMacExp := exp
  , nextStvec := stvec, nextSscratch := sscratch, nextSepc := sepc
  , nextScause := scause, nextStval := stval
  , vaultCe := vce, vaultWe := vwe, vaultRdata := vrdata, vaultZeroize := vzero
  , mac61Active := macAct, custom0Active := c0Act
  , uartTxValid := uValid, uartTxByte := uByte
  , erasureDelta := d.1 + extraE, toggleDelta := d.2 + extraT }

/-- Hardware-gated 64-bit load after Sv39 + 8-entry PMP translation (`pa` already passed PMP).
    Returns `(optVal, vaultCe, vaultRdataBus, mac61Active)`. -/
def hwLoad64Phys (s : SocState) (stw : Stage3State) (pa : BitVec 64) :
    Option (BitVec 64) × Bool × BitVec 64 × Bool :=
  if stw.privMode == PRIV_M && inSocMmio pa then
    if pa == MAC61_K1_ADDR then (some s.macK1, false, 0#64, true)
    else if pa == MAC61_K2_ADDR then (some s.macK2, false, 0#64, true)
    else if pa == MAC61_MSG_ADDR then (some s.macMsg, false, 0#64, true)
    else if pa == MAC61_TAG_ADDR then (some (hwMac61 s.macK1 s.macK2 s.macMsg), false, 0#64, true)
    else if pa == MAC61_EXP_ADDR then (some s.macExp, false, 0#64, true)
    else if pa == MAC61_VERIFY_ADDR then
      (some (hwMac61Verify s.macK1 s.macK2 s.macMsg s.macExp), false, 0#64, true)
    else (some 0#64, false, 0#64, true)
  else if inDramRange pa 8 then
    let vce := hwVaultCe stw.privMode pa true
    let raw := readU64 stw.mem pa
    if inVault pa then
      (some (hwVaultRdataBus vce raw), vce, hwVaultRdataBus vce raw, false)
    else
      (some raw, false, 0#64, false)
  else
    (none, false, 0#64, false)

/-- Unified hardware load datapath (`lb`/`lbu`/`lh`/`lhu`/`lw`/`lwu`/`ld`) with live Sv39
    translation, 8-entry PMP defense-in-depth, physical `vaultCe` gating, and MAC61 MMIO. -/
def hwDoLoad (s : SocState) (stf : Stage3State) (nextPc : BitVec 64) (rd : BitVec 5)
    (va : BitVec 64) (width : Nat) (signed : Bool) : ExecOutcome :=
  let stw := bumpWalk stf
  match translateStage3 stw va width .read with
  | .pageFault   => mkOutcome s (trap3 stw CAUSE_LOAD_PAGE_FAULT va)
  | .accessFault => mkOutcome s (trap3 stw CAUSE_LOAD_FAULT va)
  | .ok pa =>
    match width with
    | 1 =>
      if UART0_BASE <= pa && pa < UART0_BASE + 8#64 then
        let b := if pa == UART0_BASE + 5#64 then 0x60#8 else 0#8
        let v := if signed then b.signExtend 64 else b.zeroExtend 64
        mkOutcome s { writeReg3 stw rd v with pc := nextPc } rd
      else if inDram pa then
        let vce := hwVaultCe stw.privMode pa true
        let raw := stw.mem pa
        let b := if inVault pa && !vce then 0#8 else raw
        let v := if signed then b.signExtend 64 else b.zeroExtend 64
        mkOutcome s { writeReg3 stw rd v with pc := nextPc } rd
          (vce := vce) (vrdata := hwVaultRdataBus vce (raw.zeroExtend 64))
      else mkOutcome s (trap3 stw CAUSE_LOAD_FAULT va)
    | 2 =>
      if inDramRange pa 2 then
        let vce := hwVaultCe stw.privMode pa true
        let raw := readU16 stw.mem pa
        let u := if inVault pa && !vce then 0#16 else raw
        let v := if signed then u.signExtend 64 else u.zeroExtend 64
        mkOutcome s { writeReg3 stw rd v with pc := nextPc } rd
          (vce := vce) (vrdata := hwVaultRdataBus vce (raw.zeroExtend 64))
      else mkOutcome s (trap3 stw CAUSE_LOAD_FAULT va)
    | 4 =>
      if inDramRange pa 4 then
        let vce := hwVaultCe stw.privMode pa true
        let raw := readU32 stw.mem pa
        let u := if inVault pa && !vce then 0#32 else raw
        let v := if signed then u.signExtend 64 else u.zeroExtend 64
        mkOutcome s { writeReg3 stw rd v with pc := nextPc } rd
          (vce := vce) (vrdata := hwVaultRdataBus vce (raw.zeroExtend 64))
      else mkOutcome s (trap3 stw CAUSE_LOAD_FAULT va)
    | 8 =>
      let (optVal, vce, vrdata, macAct) := hwLoad64Phys s stw pa
      match optVal with
      | some v =>
        mkOutcome s { writeReg3 stw rd v with pc := nextPc } rd
          (vce := vce) (vrdata := vrdata) (macAct := macAct)
      | none => mkOutcome s (trap3 stw CAUSE_LOAD_FAULT va)
    | _ => mkOutcome s (trap3 stw CAUSE_LOAD_FAULT va)

/-- Unified hardware store datapath (`sb`/`sh`/`sw`/`sd`) with live Sv39 translation, 8-entry
    PMP defense-in-depth, physical `vaultCe`/`vaultWe` gating, Vault Zeroizer MMIO, and MAC61 MMIO. -/
def hwDoStore (s : SocState) (stf : Stage3State) (nextPc : BitVec 64)
    (va val : BitVec 64) (width : Nat) : ExecOutcome :=
  let stw := bumpWalk stf
  match translateStage3 stw va width .write with
  | .pageFault   => mkOutcome s (trap3 stw CAUSE_STORE_PAGE_FAULT va)
  | .accessFault => mkOutcome s (trap3 stw CAUSE_STORE_FAULT va)
  | .ok pa =>
    match width with
    | 1 =>
      let b : BitVec 8 := val.extractLsb' 0 8
      if pa == UART0_BASE then
        mkOutcome s { stw with uartTx := stw.uartTx ++ [b], pc := nextPc }
          (uValid := true) (uByte := b)
      else if UART0_BASE < pa && pa < UART0_BASE + 8#64 then
        mkOutcome s { stw with pc := nextPc }
      else if inDram pa then
        let vce := hwVaultCe stw.privMode pa true
        mkOutcome s { stw with mem := writeByte stw.mem pa b, pc := nextPc }
          (vce := vce) (vwe := vce)
      else mkOutcome s (trap3 stw CAUSE_STORE_FAULT va)
    | 2 =>
      if inDramRange pa 2 then
        let vce := hwVaultCe stw.privMode pa true
        mkOutcome s { stw with mem := writeU16 stw.mem pa (val.extractLsb' 0 16), pc := nextPc }
          (vce := vce) (vwe := vce)
      else mkOutcome s (trap3 stw CAUSE_STORE_FAULT va)
    | 4 =>
      if inDramRange pa 4 then
        let vce := hwVaultCe stw.privMode pa true
        mkOutcome s { stw with mem := writeU32 stw.mem pa (val.extractLsb' 0 32), pc := nextPc }
          (vce := vce) (vwe := vce)
      else mkOutcome s (trap3 stw CAUSE_STORE_FAULT va)
    | 8 =>
      if stw.privMode == PRIV_M && pa == VAULT_ZEROIZE_ADDR then
        let (mem', eZ, tZ) := hwZeroizeVaultSlot stw.mem val
        mkOutcome s { stw with mem := mem', pc := nextPc }
          (vce := true) (vwe := true) (vzero := true) (extraE := eZ) (extraT := tZ)
      else if stw.privMode == PRIV_M && inSocMmio pa then
        let k1'  := if pa == MAC61_K1_ADDR  then val else s.macK1
        let k2'  := if pa == MAC61_K2_ADDR  then val else s.macK2
        let msg' := if pa == MAC61_MSG_ADDR then val else s.macMsg
        let exp' := if pa == MAC61_EXP_ADDR then val else s.macExp
        mkOutcome s { stw with pc := nextPc }
          (macAct := true) (k1 := k1') (k2 := k2') (msg := msg') (exp := exp')
      else if inDramRange pa 8 then
        let vce := hwVaultCe stw.privMode pa true
        mkOutcome s { stw with mem := writeU64 stw.mem pa val, pc := nextPc }
          (vce := vce) (vwe := vce)
      else mkOutcome s (trap3 stw CAUSE_STORE_FAULT va)
    | _ => mkOutcome s (trap3 stw CAUSE_STORE_FAULT va)

/-- Execute a base RV64I + Zicsr + M-priv instruction (`LeanOS.Rv64.Instr`). -/
def execBaseInsn (s : SocState) (stf : Stage3State) (nextPc : BitVec 64)
    (word : BitVec 32) (insn : Instr) : ExecOutcome :=
  let pc := s.arch.pc
  match insn with
  | .lui rd imm20 =>
    mkOutcome s { writeReg3 stf rd ((imm20 ++ 0#12).signExtend 64) with pc := nextPc } rd
  | .auipc rd imm20 =>
    mkOutcome s { writeReg3 stf rd (pc + (imm20 ++ 0#12).signExtend 64) with pc := nextPc } rd
  | .jal rd off =>
    mkOutcome s { writeReg3 stf rd nextPc with pc := pc + off.signExtend 64 } rd
  | .jalr rd rs1 imm12 =>
    let target := (readReg3 stf rs1 + imm12.signExtend 64) &&& ~~~1#64
    mkOutcome s { writeReg3 stf rd nextPc with pc := target } rd
  | .beq rs1 rs2 off =>
    let take := readReg3 stf rs1 == readReg3 stf rs2
    mkOutcome s { stf with pc := if take then pc + off.signExtend 64 else nextPc }
  | .bne rs1 rs2 off =>
    let take := readReg3 stf rs1 != readReg3 stf rs2
    mkOutcome s { stf with pc := if take then pc + off.signExtend 64 else nextPc }
  | .blt rs1 rs2 off =>
    let take := BitVec.slt (readReg3 stf rs1) (readReg3 stf rs2)
    mkOutcome s { stf with pc := if take then pc + off.signExtend 64 else nextPc }
  | .bge rs1 rs2 off =>
    let take := !BitVec.slt (readReg3 stf rs1) (readReg3 stf rs2)
    mkOutcome s { stf with pc := if take then pc + off.signExtend 64 else nextPc }
  | .bltu rs1 rs2 off =>
    let take := BitVec.ult (readReg3 stf rs1) (readReg3 stf rs2)
    mkOutcome s { stf with pc := if take then pc + off.signExtend 64 else nextPc }
  | .bgeu rs1 rs2 off =>
    let take := !BitVec.ult (readReg3 stf rs1) (readReg3 stf rs2)
    mkOutcome s { stf with pc := if take then pc + off.signExtend 64 else nextPc }
  | .lb  rd rs1 imm12 => hwDoLoad s stf nextPc rd (readReg3 stf rs1 + imm12.signExtend 64) 1 true
  | .lbu rd rs1 imm12 => hwDoLoad s stf nextPc rd (readReg3 stf rs1 + imm12.signExtend 64) 1 false
  | .lh  rd rs1 imm12 => hwDoLoad s stf nextPc rd (readReg3 stf rs1 + imm12.signExtend 64) 2 true
  | .lhu rd rs1 imm12 => hwDoLoad s stf nextPc rd (readReg3 stf rs1 + imm12.signExtend 64) 2 false
  | .lw  rd rs1 imm12 => hwDoLoad s stf nextPc rd (readReg3 stf rs1 + imm12.signExtend 64) 4 true
  | .lwu rd rs1 imm12 => hwDoLoad s stf nextPc rd (readReg3 stf rs1 + imm12.signExtend 64) 4 false
  | .ld  rd rs1 imm12 => hwDoLoad s stf nextPc rd (readReg3 stf rs1 + imm12.signExtend 64) 8 false
  | .sb rs1 rs2 imm12 => hwDoStore s stf nextPc (readReg3 stf rs1 + imm12.signExtend 64) (readReg3 stf rs2) 1
  | .sh rs1 rs2 imm12 => hwDoStore s stf nextPc (readReg3 stf rs1 + imm12.signExtend 64) (readReg3 stf rs2) 2
  | .sw rs1 rs2 imm12 => hwDoStore s stf nextPc (readReg3 stf rs1 + imm12.signExtend 64) (readReg3 stf rs2) 4
  | .sd rs1 rs2 imm12 => hwDoStore s stf nextPc (readReg3 stf rs1 + imm12.signExtend 64) (readReg3 stf rs2) 8
  | .addi rd rs1 imm12 =>
    mkOutcome s { writeReg3 stf rd (readReg3 stf rs1 + imm12.signExtend 64) with pc := nextPc } rd
  | .slti rd rs1 imm12 =>
    let v : BitVec 64 := if BitVec.slt (readReg3 stf rs1) (imm12.signExtend 64) then 1#64 else 0#64
    mkOutcome s { writeReg3 stf rd v with pc := nextPc } rd
  | .sltiu rd rs1 imm12 =>
    let v : BitVec 64 := if BitVec.ult (readReg3 stf rs1) (imm12.signExtend 64) then 1#64 else 0#64
    mkOutcome s { writeReg3 stf rd v with pc := nextPc } rd
  | .xori rd rs1 imm12 =>
    mkOutcome s { writeReg3 stf rd (readReg3 stf rs1 ^^^ imm12.signExtend 64) with pc := nextPc } rd
  | .ori rd rs1 imm12 =>
    mkOutcome s { writeReg3 stf rd (readReg3 stf rs1 ||| imm12.signExtend 64) with pc := nextPc } rd
  | .andi rd rs1 imm12 =>
    mkOutcome s { writeReg3 stf rd (readReg3 stf rs1 &&& imm12.signExtend 64) with pc := nextPc } rd
  | .slli rd rs1 shamt =>
    mkOutcome s { writeReg3 stf rd (readReg3 stf rs1 <<< shamt.toNat) with pc := nextPc } rd
  | .srli rd rs1 shamt =>
    mkOutcome s { writeReg3 stf rd (readReg3 stf rs1 >>> shamt.toNat) with pc := nextPc } rd
  | .srai rd rs1 shamt =>
    mkOutcome s { writeReg3 stf rd (BitVec.sshiftRight (readReg3 stf rs1) shamt.toNat) with pc := nextPc } rd
  | .add rd rs1 rs2 =>
    mkOutcome s { writeReg3 stf rd (readReg3 stf rs1 + readReg3 stf rs2) with pc := nextPc } rd
  | .sub rd rs1 rs2 =>
    mkOutcome s { writeReg3 stf rd (readReg3 stf rs1 - readReg3 stf rs2) with pc := nextPc } rd
  | .sll rd rs1 rs2 =>
    let sh := ((readReg3 stf rs2).extractLsb' 0 6).toNat
    mkOutcome s { writeReg3 stf rd (readReg3 stf rs1 <<< sh) with pc := nextPc } rd
  | .slt rd rs1 rs2 =>
    let v : BitVec 64 := if BitVec.slt (readReg3 stf rs1) (readReg3 stf rs2) then 1#64 else 0#64
    mkOutcome s { writeReg3 stf rd v with pc := nextPc } rd
  | .sltu rd rs1 rs2 =>
    let v : BitVec 64 := if BitVec.ult (readReg3 stf rs1) (readReg3 stf rs2) then 1#64 else 0#64
    mkOutcome s { writeReg3 stf rd v with pc := nextPc } rd
  | .xor rd rs1 rs2 =>
    mkOutcome s { writeReg3 stf rd (readReg3 stf rs1 ^^^ readReg3 stf rs2) with pc := nextPc } rd
  | .srl rd rs1 rs2 =>
    let sh := ((readReg3 stf rs2).extractLsb' 0 6).toNat
    mkOutcome s { writeReg3 stf rd (readReg3 stf rs1 >>> sh) with pc := nextPc } rd
  | .sra rd rs1 rs2 =>
    let sh := ((readReg3 stf rs2).extractLsb' 0 6).toNat
    mkOutcome s { writeReg3 stf rd (BitVec.sshiftRight (readReg3 stf rs1) sh) with pc := nextPc } rd
  | .or rd rs1 rs2 =>
    mkOutcome s { writeReg3 stf rd (readReg3 stf rs1 ||| readReg3 stf rs2) with pc := nextPc } rd
  | .and rd rs1 rs2 =>
    mkOutcome s { writeReg3 stf rd (readReg3 stf rs1 &&& readReg3 stf rs2) with pc := nextPc } rd
  | .csrrw rd rs1 csr =>
    if stf.privMode < csrMinPriv csr || csrReadOnly csr then
      mkOutcome s (trap3 stf CAUSE_ILLEGAL_INSN (word.zeroExtend 64))
    else
      let old := readSocCsr s stf csr
      let nw  := readReg3 stf rs1
      let (st2, stv, ssc, sep, sca, stvl) := writeSocCsr s (writeReg3 stf rd old) csr nw
      mkOutcome s { st2 with pc := nextPc } rd
        (stvec := stv) (sscratch := ssc) (sepc := sep) (scause := sca) (stval := stvl)
  | .csrrs rd rs1 csr =>
    if stf.privMode < csrMinPriv csr || (rs1 != 0#5 && csrReadOnly csr) then
      mkOutcome s (trap3 stf CAUSE_ILLEGAL_INSN (word.zeroExtend 64))
    else
      let old  := readSocCsr s stf csr
      let mask := readReg3 stf rs1
      let st2  := writeReg3 stf rd old
      if rs1 != 0#5 then
        let (st3, stv, ssc, sep, sca, stvl) := writeSocCsr s st2 csr (old ||| mask)
        mkOutcome s { st3 with pc := nextPc } rd
          (stvec := stv) (sscratch := ssc) (sepc := sep) (scause := sca) (stval := stvl)
      else
        mkOutcome s { st2 with pc := nextPc } rd
  | .csrrc rd rs1 csr =>
    if stf.privMode < csrMinPriv csr || (rs1 != 0#5 && csrReadOnly csr) then
      mkOutcome s (trap3 stf CAUSE_ILLEGAL_INSN (word.zeroExtend 64))
    else
      let old  := readSocCsr s stf csr
      let mask := readReg3 stf rs1
      let st2  := writeReg3 stf rd old
      if rs1 != 0#5 then
        let (st3, stv, ssc, sep, sca, stvl) := writeSocCsr s st2 csr (old &&& ~~~mask)
        mkOutcome s { st3 with pc := nextPc } rd
          (stvec := stv) (sscratch := ssc) (sepc := sep) (scause := sca) (stval := stvl)
      else
        mkOutcome s { st2 with pc := nextPc } rd
  | .csrrwi rd zimm csr =>
    if stf.privMode < csrMinPriv csr || csrReadOnly csr then
      mkOutcome s (trap3 stf CAUSE_ILLEGAL_INSN (word.zeroExtend 64))
    else
      let old := readSocCsr s stf csr
      let (st2, stv, ssc, sep, sca, stvl) := writeSocCsr s (writeReg3 stf rd old) csr (zimm.zeroExtend 64)
      mkOutcome s { st2 with pc := nextPc } rd
        (stvec := stv) (sscratch := ssc) (sepc := sep) (scause := sca) (stval := stvl)
  | .csrrsi rd zimm csr =>
    if stf.privMode < csrMinPriv csr || (zimm != 0#5 && csrReadOnly csr) then
      mkOutcome s (trap3 stf CAUSE_ILLEGAL_INSN (word.zeroExtend 64))
    else
      let old := readSocCsr s stf csr
      let st2 := writeReg3 stf rd old
      if zimm != 0#5 then
        let (st3, stv, ssc, sep, sca, stvl) := writeSocCsr s st2 csr (old ||| zimm.zeroExtend 64)
        mkOutcome s { st3 with pc := nextPc } rd
          (stvec := stv) (sscratch := ssc) (sepc := sep) (scause := sca) (stval := stvl)
      else
        mkOutcome s { st2 with pc := nextPc } rd
  | .csrrci rd zimm csr =>
    if stf.privMode < csrMinPriv csr || (zimm != 0#5 && csrReadOnly csr) then
      mkOutcome s (trap3 stf CAUSE_ILLEGAL_INSN (word.zeroExtend 64))
    else
      let old := readSocCsr s stf csr
      let st2 := writeReg3 stf rd old
      if zimm != 0#5 then
        let (st3, stv, ssc, sep, sca, stvl) := writeSocCsr s st2 csr (old &&& ~~~(zimm.zeroExtend 64))
        mkOutcome s { st3 with pc := nextPc } rd
          (stvec := stv) (sscratch := ssc) (sepc := sep) (scause := sca) (stval := stvl)
      else
        mkOutcome s { st2 with pc := nextPc } rd
  | .ecall =>
    let cause :=
      if stf.privMode == PRIV_U then CAUSE_ECALL_U
      else if stf.privMode == PRIV_S then CAUSE_ECALL_S
      else CAUSE_ECALL_M
    mkOutcome s (trap3 stf cause 0#64)
  | .wfi =>
    if stf.privMode == PRIV_U then
      mkOutcome s (trap3 stf CAUSE_ILLEGAL_INSN (word.zeroExtend 64))
    else
      mkOutcome s { stf with halted := true, pc := nextPc }
  | .mret =>
    if stf.privMode != PRIV_M then
      mkOutcome s (trap3 stf CAUSE_ILLEGAL_INSN (word.zeroExtend 64))
    else
      let mpp : BitVec 2 := stf.mstatus.extractLsb' 11 2
      let newMstatus := stf.mstatus &&& ~~~0x1800#64
      mkOutcome s { stf with privMode := mpp, mstatus := newMstatus, pc := stf.mepc }
  | .illegal _ =>
    mkOutcome s (trap3 stf CAUSE_ILLEGAL_INSN (word.zeroExtend 64))

/-- Execute a `LeanOS.Stage3Isa.Stage3Instr` instruction (`RV64I + M-subset + W + fence + sfence.vma`). -/
def execStage3Insn (s : SocState) (stf : Stage3State) (nextPc : BitVec 64)
    (word : BitVec 32) (insn : Stage3Instr) : ExecOutcome :=
  match insn with
  | .fence => mkOutcome s { stf with pc := nextPc }
  | .sfenceVma _ _ =>
    if stf.privMode == PRIV_U then
      mkOutcome s (trap3 stf CAUSE_ILLEGAL_INSN (word.zeroExtend 64))
    else
      mkOutcome s { stf with pc := nextPc }
  | .mul rd rs1 rs2 =>
    let val := readReg3 stf rs1 * readReg3 stf rs2
    mkOutcome s { writeReg3 stf rd val with pc := nextPc } rd
  | .mulhu rd rs1 rs2 =>
    let a : Nat := (readReg3 stf rs1).toNat
    let b : Nat := (readReg3 stf rs2).toNat
    let val := BitVec.ofNat 64 ((a * b) >>> 64)
    mkOutcome s { writeReg3 stf rd val with pc := nextPc } rd
  | .divu rd rs1 rs2 =>
    let a := readReg3 stf rs1
    let b := readReg3 stf rs2
    let val := if b == 0#64 then 0xFFFFFFFFFFFFFFFF#64 else BitVec.ofNat 64 (a.toNat / b.toNat)
    mkOutcome s { writeReg3 stf rd val with pc := nextPc } rd
  | .remu rd rs1 rs2 =>
    let a := readReg3 stf rs1
    let b := readReg3 stf rs2
    let val := if b == 0#64 then a else BitVec.ofNat 64 (a.toNat % b.toNat)
    mkOutcome s { writeReg3 stf rd val with pc := nextPc } rd
  | .addiw rd rs1 imm12 =>
    let a32 : BitVec 32 := (readReg3 stf rs1).extractLsb' 0 32
    let r32 : BitVec 32 := a32 + imm12.signExtend 32
    mkOutcome s { writeReg3 stf rd (r32.signExtend 64) with pc := nextPc } rd
  | .slliw rd rs1 shamt =>
    let a32 : BitVec 32 := (readReg3 stf rs1).extractLsb' 0 32
    let r32 : BitVec 32 := a32 <<< shamt.toNat
    mkOutcome s { writeReg3 stf rd (r32.signExtend 64) with pc := nextPc } rd
  | .srliw rd rs1 shamt =>
    let a32 : BitVec 32 := (readReg3 stf rs1).extractLsb' 0 32
    let r32 : BitVec 32 := a32 >>> shamt.toNat
    mkOutcome s { writeReg3 stf rd (r32.signExtend 64) with pc := nextPc } rd
  | .sraiw rd rs1 shamt =>
    let a32 : BitVec 32 := (readReg3 stf rs1).extractLsb' 0 32
    let r32 : BitVec 32 := BitVec.sshiftRight a32 shamt.toNat
    mkOutcome s { writeReg3 stf rd (r32.signExtend 64) with pc := nextPc } rd
  | .addw rd rs1 rs2 =>
    let r32 : BitVec 32 := (readReg3 stf rs1).extractLsb' 0 32 + (readReg3 stf rs2).extractLsb' 0 32
    mkOutcome s { writeReg3 stf rd (r32.signExtend 64) with pc := nextPc } rd
  | .subw rd rs1 rs2 =>
    let r32 : BitVec 32 := (readReg3 stf rs1).extractLsb' 0 32 - (readReg3 stf rs2).extractLsb' 0 32
    mkOutcome s { writeReg3 stf rd (r32.signExtend 64) with pc := nextPc } rd
  | .sllw rd rs1 rs2 =>
    let sh := ((readReg3 stf rs2).extractLsb' 0 5).toNat
    let r32 : BitVec 32 := (readReg3 stf rs1).extractLsb' 0 32 <<< sh
    mkOutcome s { writeReg3 stf rd (r32.signExtend 64) with pc := nextPc } rd
  | .srlw rd rs1 rs2 =>
    let sh := ((readReg3 stf rs2).extractLsb' 0 5).toNat
    let r32 : BitVec 32 := (readReg3 stf rs1).extractLsb' 0 32 >>> sh
    mkOutcome s { writeReg3 stf rd (r32.signExtend 64) with pc := nextPc } rd
  | .sraw rd rs1 rs2 =>
    let sh := ((readReg3 stf rs2).extractLsb' 0 5).toNat
    let r32 : BitVec 32 := BitVec.sshiftRight ((readReg3 stf rs1).extractLsb' 0 32) sh
    mkOutcome s { writeReg3 stf rd (r32.signExtend 64) with pc := nextPc } rd
  | .base baseOp => execBaseInsn s stf nextPc word baseOp

/-- Compute the `exec`-phase architectural transition and physical wire signals from latched
    `s.fetchStatus` and `s.decOp`. -/
def execDatapath (s : SocState) : ExecOutcome :=
  let st := s.arch
  let stf := bumpWalk { st with mcycle := st.mcycle + 1 }
  match s.fetchStatus with
  | .pageFault   => mkOutcome s (trap3 stf CAUSE_FETCH_PAGE_FAULT st.pc)
  | .accessFault => mkOutcome s (trap3 stf CAUSE_FETCH_FAULT st.pc)
  | .ok =>
    let nextPc := st.pc + 4#64
    let word := s.ir
    match s.decOp with
    | .stage3 i3 => execStage3Insn s stf nextPc word i3
    | .mulh rd rs1 rs2 =>
      let a := (readReg3 stf rs1).signExtend 128
      let b := (readReg3 stf rs2).signExtend 128
      let val := (a * b).extractLsb' 64 64
      mkOutcome s { writeReg3 stf rd val with pc := nextPc } rd
    | .mulhsu rd rs1 rs2 =>
      let a := (readReg3 stf rs1).signExtend 128
      let b := (readReg3 stf rs2).zeroExtend 128
      let val := (a * b).extractLsb' 64 64
      mkOutcome s { writeReg3 stf rd val with pc := nextPc } rd
    | .div rd rs1 rs2 =>
      let a := readReg3 stf rs1
      let b := readReg3 stf rs2
      let val :=
        if b == 0#64 then 0xFFFFFFFFFFFFFFFF#64
        else if a == 0x8000000000000000#64 && b == 0xFFFFFFFFFFFFFFFF#64 then a
        else BitVec.sdiv a b
      mkOutcome s { writeReg3 stf rd val with pc := nextPc } rd
    | .rem rd rs1 rs2 =>
      let a := readReg3 stf rs1
      let b := readReg3 stf rs2
      let val :=
        if b == 0#64 then a
        else if a == 0x8000000000000000#64 && b == 0xFFFFFFFFFFFFFFFF#64 then 0#64
        else BitVec.srem a b
      mkOutcome s { writeReg3 stf rd val with pc := nextPc } rd
    | .mulw rd rs1 rs2 =>
      let a32 : BitVec 32 := (readReg3 stf rs1).extractLsb' 0 32
      let b32 : BitVec 32 := (readReg3 stf rs2).extractLsb' 0 32
      mkOutcome s { writeReg3 stf rd ((a32 * b32).signExtend 64) with pc := nextPc } rd
    | .divw rd rs1 rs2 =>
      let a32 : BitVec 32 := (readReg3 stf rs1).extractLsb' 0 32
      let b32 : BitVec 32 := (readReg3 stf rs2).extractLsb' 0 32
      let r32 : BitVec 32 :=
        if b32 == 0#32 then 0xFFFFFFFF#32
        else if a32 == 0x80000000#32 && b32 == 0xFFFFFFFF#32 then a32
        else BitVec.sdiv a32 b32
      mkOutcome s { writeReg3 stf rd (r32.signExtend 64) with pc := nextPc } rd
    | .divuw rd rs1 rs2 =>
      let a32 : BitVec 32 := (readReg3 stf rs1).extractLsb' 0 32
      let b32 : BitVec 32 := (readReg3 stf rs2).extractLsb' 0 32
      let r32 : BitVec 32 :=
        if b32 == 0#32 then 0xFFFFFFFF#32 else BitVec.ofNat 32 (a32.toNat / b32.toNat)
      mkOutcome s { writeReg3 stf rd (r32.signExtend 64) with pc := nextPc } rd
    | .remw rd rs1 rs2 =>
      let a32 : BitVec 32 := (readReg3 stf rs1).extractLsb' 0 32
      let b32 : BitVec 32 := (readReg3 stf rs2).extractLsb' 0 32
      let r32 : BitVec 32 :=
        if b32 == 0#32 then a32
        else if a32 == 0x80000000#32 && b32 == 0xFFFFFFFF#32 then 0#32
        else BitVec.srem a32 b32
      mkOutcome s { writeReg3 stf rd (r32.signExtend 64) with pc := nextPc } rd
    | .remuw rd rs1 rs2 =>
      let a32 : BitVec 32 := (readReg3 stf rs1).extractLsb' 0 32
      let b32 : BitVec 32 := (readReg3 stf rs2).extractLsb' 0 32
      let r32 : BitVec 32 :=
        if b32 == 0#32 then a32 else BitVec.ofNat 32 (a32.toNat % b32.toNat)
      mkOutcome s { writeReg3 stf rd (r32.signExtend 64) with pc := nextPc } rd
    | .sret =>
      if stf.privMode == PRIV_U then
        mkOutcome s (trap3 stf CAUSE_ILLEGAL_INSN (word.zeroExtend 64))
      else
        let spp : BitVec 2 := if stf.mstatus.getLsbD 8 then PRIV_S else PRIV_U
        let newMstatus := stf.mstatus &&& ~~~0x100#64
        mkOutcome s { stf with privMode := spp, mstatus := newMstatus, pc := s.sepc }
    | .ppMac61 rd rs1 rs2 rs3 =>
      let tag := hwMac61 (readReg3 stf rs1) (readReg3 stf rs2) (readReg3 stf rs3)
      mkOutcome s { writeReg3 stf rd tag with pc := nextPc } rd
        (macAct := true) (c0Act := true)
    | .ppZeroize rd rs1 =>
      if stf.privMode != PRIV_M then
        mkOutcome s (trap3 stf CAUSE_ILLEGAL_INSN (word.zeroExtend 64)) (c0Act := true)
      else
        let (mem', eZ, tZ) := hwZeroizeVaultSlot stf.mem (readReg3 stf rs1)
        let st2 := { writeReg3 stf rd (BitVec.ofNat 64 eZ) with mem := mem', pc := nextPc }
        mkOutcome s st2 rd (vce := true) (vwe := true) (vzero := true) (c0Act := true)
          (extraE := eZ) (extraT := tZ)

/-- Execute ONE synchronous hardware clock cycle (`posedge clk`) of `PhysProof-SoC v0.2`. -/
def rtlStep (s : SocState) : SocState :=
  let locks := pmpLockWireVec s.arch.pmpcfg0
  let sv39On := s.arch.privMode != PRIV_M && satpMode s.arch.satp == SATP_MODE_SV39
  if s.arch.halted || s.arch.trapped then
    { s with
        clkCount := s.clkCount + 1
        lastSignals :=
          { phase := s.phase, pc := s.arch.pc, privMode := s.arch.privMode
          , pmpLockBits := locks, sv39Active := sv39On } }
  else
    match s.phase with
    | .fetch =>
      match translateStage3 s.arch s.arch.pc 4 .exec with
      | .pageFault =>
        let sig : RtlSignals :=
          { phase := .fetch, pc := s.arch.pc, privMode := s.arch.privMode
          , pmpLockBits := locks, sv39Active := sv39On }
        { s with
            phase := .decode, clkCount := s.clkCount + 1
            ir := 0#32, fetchStatus := .pageFault, lastSignals := sig }
      | .accessFault =>
        let sig : RtlSignals :=
          { phase := .fetch, pc := s.arch.pc, privMode := s.arch.privMode
          , pmpLockBits := locks, sv39Active := sv39On }
        { s with
            phase := .decode, clkCount := s.clkCount + 1
            ir := 0#32, fetchStatus := .accessFault, lastSignals := sig }
      | .ok pcPa =>
        if !inDramRange pcPa 4 then
          let sig : RtlSignals :=
            { phase := .fetch, pc := s.arch.pc, privMode := s.arch.privMode
            , pmpLockBits := locks, sv39Active := sv39On }
          { s with
              phase := .decode, clkCount := s.clkCount + 1
              ir := 0#32, fetchStatus := .accessFault, lastSignals := sig }
        else
          let vce := hwVaultCe s.arch.privMode pcPa true
          let word := readU32 s.arch.mem pcPa
          let sig : RtlSignals :=
            { phase := .fetch, pc := s.arch.pc, privMode := s.arch.privMode
            , pmpLockBits := locks, vaultCe := vce, vaultWe := false
            , vaultRdataBus := hwVaultRdataBus vce (word.zeroExtend 64)
            , sv39Active := sv39On }
          { s with
              phase := .decode, clkCount := s.clkCount + 1
              ir := word, fetchStatus := .ok, lastSignals := sig }
    | .decode =>
      let op := decodeSoc s.ir
      let sig : RtlSignals :=
        { phase := .decode, pc := s.arch.pc, privMode := s.arch.privMode
        , pmpLockBits := locks, sv39Active := sv39On }
      { s with
          phase := .exec
          clkCount := s.clkCount + 1
          decOp := op
          lastSignals := sig }
    | .exec =>
      let o := execDatapath s
      let sig : RtlSignals :=
        { phase := .exec, pc := s.arch.pc, privMode := s.arch.privMode, pmpLockBits := locks
        , vaultCe := o.vaultCe, vaultWe := o.vaultWe, vaultRdataBus := o.vaultRdata
        , vaultZeroize := o.vaultZeroize, mac61Active := o.mac61Active
        , custom0Active := o.custom0Active, sv39Active := sv39On
        , uartTxValid := o.uartTxValid, uartTxByte := o.uartTxByte
        , erasureDelta := o.erasureDelta, toggleDelta := o.toggleDelta }
      { s with
          phase := .wb
          clkCount := s.clkCount + 1
          pendingArch := o.nextArch
          pendingMacK1 := o.nextMacK1
          pendingMacK2 := o.nextMacK2
          pendingMacMsg := o.nextMacMsg
          pendingMacExp := o.nextMacExp
          pendingStvec := o.nextStvec
          pendingSscratch := o.nextSscratch
          pendingSepc := o.nextSepc
          pendingScause := o.nextScause
          pendingStval := o.nextStval
          pendingErasures := o.erasureDelta
          pendingToggles := o.toggleDelta
          pendingUartV := o.uartTxValid
          pendingUartB := o.uartTxByte
          lastSignals := sig }
    | .wb =>
      let sv39Next := s.pendingArch.privMode != PRIV_M && satpMode s.pendingArch.satp == SATP_MODE_SV39
      let sig : RtlSignals :=
        { phase := .wb, pc := s.pendingArch.pc, privMode := s.pendingArch.privMode
        , pmpLockBits := pmpLockWireVec s.pendingArch.pmpcfg0, sv39Active := sv39Next
        , uartTxValid := s.pendingUartV, uartTxByte := s.pendingUartB
        , erasureDelta := s.pendingErasures, toggleDelta := s.pendingToggles }
      { s with
          arch := s.pendingArch
          phase := .fetch
          clkCount := s.clkCount + 1
          macK1 := s.pendingMacK1
          macK2 := s.pendingMacK2
          macMsg := s.pendingMacMsg
          macExp := s.pendingMacExp
          stvec := s.pendingStvec
          sscratch := s.pendingSscratch
          sepc := s.pendingSepc
          scause := s.pendingScause
          stval := s.pendingStval
          merasure := s.merasure + s.pendingErasures
          mtoggle := s.mtoggle + s.pendingToggles
          lastSignals := sig }

/-- Run `k` synchronous hardware clock cycles (`posedge clk`). -/
def rtlRun : Nat → SocState → SocState
  | 0, s => s
  | k + 1, s => rtlRun k (rtlStep s)

/-- Cycle-step that executes ONLY while `s.arch.privMode == PRIV_U` (pauses cleanly upon
    trap entry into M-mode). -/
def rtlStepWhileUmode (s : SocState) : SocState :=
  if s.arch.privMode == PRIV_U then rtlStep s else s

/-- Run `k` clock cycles while in U-mode (pausing immediately once a trap vectors to M-mode). -/
def rtlRunUmode : Nat → SocState → SocState
  | 0, s => s
  | k + 1, s => rtlRunUmode k (rtlStepWhileUmode s)

/-- Instruction-level U-mode step on `Stage3State` (pauses immediately upon trap entry). -/
def stepStage3WhileUmode (st : Stage3State) : Stage3State :=
  if st.privMode == PRIV_U then stepStage3 st else st

/-- Run `n` Stage-3 instructions while in U-mode. -/
def runStage3Umode : Nat → Stage3State → Stage3State
  | 0, st => st
  | n + 1, st => runStage3Umode n (stepStage3WhileUmode st)

end PhysProofSoC.SocCore
