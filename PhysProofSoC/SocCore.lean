import LeanOS.Rv64Isa
import LeanOS.SecurityProof
import PhysProofSoC.Mac61Tile
import PhysProofSoC.LandauerTile

/-!
# PhysProofSoC.SocCore — Deterministic 4-Phase RV64I + Locked-PMP + Vault-Gated SoC RTL Model

Cycle-accurate, strictly non-speculative, cacheless System-on-Chip synchronous FSM (`rtlStep`)
targeting `PhysProof-SoC v0.1`:
- **4-Phase Synchronous FSM (`fetch -> decode -> exec -> wb`):** Zero speculation, zero shared
  caches, fixed 4-cycle instruction retirement matching `LeanOS.Rv64.stepSecure`.
- **Physically `CE`-Gated Secret Vault SRAM (`0x8000_1000..0x8000_1FFF`):** Hardware decoder
  forces `vaultCe = (privMode == PRIV_M) && inVault(addr) && pmpAllowed`, `vaultWe = vaultCe && isWrite`,
  and `vaultRdataBus = if vaultCe then rawWord else 0#64`.
- **1-Cycle Hardware Vault Zeroizer (`0x1000_1040`, M-mode MMIO):** Writing a Vault slot offset
  clears the 8-byte slot `VAULT_BASE + (off &&& 0xFF8#64)` to `0#64` in one deterministic cycle.
- **Constant-Time $\mathbb{F}_{2^{61}-1}$ Wegman–Carter MAC Engine (`0x1000_1000..0x1000_1028`, M-mode MMIO):**
  Hardware Mersenne-61 datapath proved bit-exact against `LeanOS.ItsCrypto.wcMac61`.
- **Landauer Bit-Erasure & Switching Telemetry CSRs (`merasure = 0xBC0`, `mtoggle = 0xBC1`):**
  Tracks exact `1 -> 0` bit erasures (`bitErasures`) and Hamming toggles (`bitToggles`) on
  committed architectural register/PC updates — with zero leakage of Vault secrets in U-mode.
-/

namespace PhysProofSoC.SocCore

open LeanOS.Rv64
open LeanOS.SecurityProof
open PhysProofSoC.Mac61Tile
open PhysProofSoC.LandauerTile

/-! ### Extended SoC MMIO & Telemetry CSR Addresses (M-Mode Only; PMP-Denied in U-Mode) -/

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

/-- Custom M-mode read-only Landauer bit-erasure & Hamming-toggle telemetry CSRs.
    Bits `[11:8] = 0b1011`: bits `[9:8] = 11` (`PRIV_M` minimum privilege), software-writable=false. -/
def CSR_MERASURE : BitVec 12 := 0xBC0#12
def CSR_MTOGGLE  : BitVec 12 := 0xBC1#12

/-- Predicate identifying the SoC-extension M-mode MMIO peripheral window (`0x1000_1000..0x1000_1047`). -/
def inSocMmio (a : BitVec 64) : Bool :=
  MAC61_BASE <= a && a < MAC61_BASE + 0x48#64

/-- Predicate identifying an extended SoC telemetry CSR (`0xBC0` or `0xBC1`). -/
def isSocTelemetryCsr (csr : BitVec 12) : Bool :=
  csr == CSR_MERASURE || csr == CSR_MTOGGLE

/-! ### Physical Hardware Vault Chip-Enable & Lock Wires (Matching `RtlIr.pmpVaultGateModule`) -/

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

/-- Hardware Vault Zeroize Strobe gate: asserted ONLY in M-mode on a write to `VAULT_ZEROIZE_ADDR`. -/
def hwVaultZeroizeEn (priv : BitVec 2) (req : Bool) : Bool :=
  (priv == PRIV_M) && req

/-- Extract the 4 physical hardware PMP lock bits (`pmpcfg0` bits `7, 15, 23, 31`). -/
def pmpLockWireVec (pmpcfg0 : BitVec 64) : BitVec 4 :=
  let l0 : BitVec 4 := if pmpEntryLocked pmpcfg0 ⟨0, by decide⟩ then 1#4 else 0#4
  let l1 : BitVec 4 := if pmpEntryLocked pmpcfg0 ⟨1, by decide⟩ then 2#4 else 0#4
  let l2 : BitVec 4 := if pmpEntryLocked pmpcfg0 ⟨2, by decide⟩ then 4#4 else 0#4
  let l3 : BitVec 4 := if pmpEntryLocked pmpcfg0 ⟨3, by decide⟩ then 8#4 else 0#4
  l0 ||| l1 ||| l2 ||| l3

/-! ### Synchronous FSM Phases, Observable Hardware Wires & Full SoC State -/

/-- Deterministic 4-phase synchronous FSM state encoding. -/
inductive FsmPhase where
  | fetch
  | decode
  | exec
  | wb
  deriving DecidableEq, Repr

/-- Cycle-by-cycle observable hardware wire bundle (streamed to `soc.wasm` Logic Analyzer
    and proven noninterferent with Secret Vault contents during U-mode execution). -/
structure RtlSignals where
  phase         : FsmPhase   := .fetch
  pc            : BitVec 64  := RESET_PC
  privMode      : BitVec 2   := PRIV_M
  pmpLockBits   : BitVec 4   := 0#4
  vaultCe       : Bool       := false
  vaultWe       : Bool       := false
  vaultRdataBus : BitVec 64  := 0#64
  vaultZeroize  : Bool       := false
  mac61Active   : Bool       := false
  uartTxValid   : Bool       := false
  uartTxByte    : BitVec 8   := 0#8
  erasureDelta  : Nat        := 0
  toggleDelta   : Nat        := 0
  deriving DecidableEq, Repr

/-- Complete physical register + microarchitectural latch + peripheral state of `PhysProof-SoC v0.1`. -/
structure SocState where
  arch            : SecureState := {}
  phase           : FsmPhase    := .fetch
  clkCount        : Nat         := 0
  -- Pipeline / FSM latches
  ir              : BitVec 32   := 0#32
  fetchFault      : Bool        := false
  decOp           : Instr       := .illegal 0#32
  pendingArch     : SecureState := {}
  pendingMacK1    : BitVec 64   := 0#64
  pendingMacK2    : BitVec 64   := 0#64
  pendingMacMsg   : BitVec 64   := 0#64
  pendingMacExp   : BitVec 64   := 0#64
  pendingErasures : Nat         := 0
  pendingToggles  : Nat         := 0
  pendingUartV    : Bool        := false
  pendingUartB    : BitVec 8    := 0#8
  -- Hardware MAC61 peripheral registers
  macK1           : BitVec 64   := 0#64
  macK2           : BitVec 64   := 0#64
  macMsg          : BitVec 64   := 0#64
  macExp          : BitVec 64   := 0#64
  -- Hardware Landauer & switching counters
  merasure        : Nat         := 0
  mtoggle         : Nat         := 0
  -- Last-cycle observable wire snapshot
  lastSignals     : RtlSignals  := {}

/-- Construct a reset-vector `SocState` loaded with M-mode ROM (`0x8000_0000`) and
    untrusted U-mode payload (`0x8000_2000`). -/
def mkSocState (mRom uRom : List (BitVec 32)) : SocState :=
  let base := mkSecureState mRom uRom
  { arch := base, pendingArch := base }

/-! ### Cycle-Level Execution Helpers (Matching `LeanOS.Rv64.stepSecure` + SoC Extensions) -/

/-- Read a CSR including the SoC-specific M-mode telemetry CSRs `merasure` (`0xBC0`)
    and `mtoggle` (`0xBC1`), using `st1` for exact cycle-counter agreement with `stepSecure`. -/
def readSocCsr (st1 : SecureState) (merasure mtoggle : Nat) (csr : BitVec 12) : BitVec 64 :=
  if csr == CSR_MERASURE then BitVec.ofNat 64 merasure
  else if csr == CSR_MTOGGLE then BitVec.ofNat 64 mtoggle
  else readCsrSecure st1 csr

/-- Hardware-gated 64-bit load checking PMP, DRAM, and M-mode MAC61 MMIO.
    Returns `(optVal, vaultCe, vaultRdataBus, mac61Active)`. -/
def hwLoad64 (s : SocState) (addr : BitVec 64) : Option (BitVec 64) × Bool × BitVec 64 × Bool :=
  let allow := pmpAllowRange s.arch addr 8 PMP_R
  if !allow then
    (none, false, 0#64, false)
  else if s.arch.privMode == PRIV_M && inSocMmio addr then
    if addr == MAC61_K1_ADDR then (some s.macK1, false, 0#64, true)
    else if addr == MAC61_K2_ADDR then (some s.macK2, false, 0#64, true)
    else if addr == MAC61_MSG_ADDR then (some s.macMsg, false, 0#64, true)
    else if addr == MAC61_TAG_ADDR then (some (hwMac61 s.macK1 s.macK2 s.macMsg), false, 0#64, true)
    else if addr == MAC61_EXP_ADDR then (some s.macExp, false, 0#64, true)
    else if addr == MAC61_VERIFY_ADDR then
      (some (hwMac61Verify s.macK1 s.macK2 s.macMsg s.macExp), false, 0#64, true)
    else (some 0#64, false, 0#64, true)
  else if inDramRange addr 8 then
    let vce := hwVaultCe s.arch.privMode addr allow
    let raw := readU64 s.arch.mem addr
    if inVault addr then
      (some (hwVaultRdataBus vce raw), vce, hwVaultRdataBus vce raw, false)
    else
      (some raw, false, 0#64, false)
  else
    (none, false, 0#64, false)

/-- Result of executing the `exec` phase combinational/memory datapath. -/
structure ExecOutcome where
  nextArch     : SecureState
  nextMacK1    : BitVec 64
  nextMacK2    : BitVec 64
  nextMacMsg   : BitVec 64
  nextMacExp   : BitVec 64
  vaultCe      : Bool
  vaultWe      : Bool
  vaultRdata   : BitVec 64
  vaultZeroize : Bool
  mac61Active  : Bool
  uartTxValid  : Bool
  uartTxByte   : BitVec 8
  erasureDelta : Nat
  toggleDelta  : Nat

/-- Compute exact bit-erasure and toggle delta between pre- and post-instruction PC & destination register. -/
def computeCommitDeltas (oldSt newSt : SecureState) (rd : BitVec 5) : Nat × Nat :=
  let pcE := bitErasures oldSt.pc newSt.pc
  let pcT := bitToggles oldSt.pc newSt.pc
  let regE := if rd == 0#5 then 0 else bitErasures (readRegSecure oldSt rd) (readRegSecure newSt rd)
  let regT := if rd == 0#5 then 0 else bitToggles (readRegSecure oldSt rd) (readRegSecure newSt rd)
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
def mkOutcome (s : SocState) (next : SecureState) (rd : BitVec 5 := 0#5)
    (vce vwe : Bool := false) (vrdata : BitVec 64 := 0#64)
    (vzero macAct uValid : Bool := false) (uByte : BitVec 8 := 0#8)
    (k1 : BitVec 64 := s.macK1) (k2 : BitVec 64 := s.macK2)
    (msg : BitVec 64 := s.macMsg) (exp : BitVec 64 := s.macExp)
    (extraE extraT : Nat := 0) : ExecOutcome :=
  let d := computeCommitDeltas s.arch next rd
  { nextArch := next, nextMacK1 := k1, nextMacK2 := k2, nextMacMsg := msg, nextMacExp := exp
  , vaultCe := vce, vaultWe := vwe, vaultRdata := vrdata, vaultZeroize := vzero
  , mac61Active := macAct, uartTxValid := uValid, uartTxByte := uByte
  , erasureDelta := d.1 + extraE, toggleDelta := d.2 + extraT }

/-- Compute the `exec`-phase architectural transition and physical wire signals from latched
    `s.decOp` (when `s.fetchFault = false`) or vector `CAUSE_FETCH_FAULT` (when `s.fetchFault = true`). -/
def execDatapath (s : SocState) : ExecOutcome :=
  let st := s.arch
  if s.fetchFault then
    mkOutcome s (trapSecure st CAUSE_FETCH_FAULT st.pc)
  else
    let st1 := { st with mcycle := st.mcycle + 1 }
    let nextPc := st.pc + 4#64
    let word := s.ir
    match s.decOp with
    | .lui rd imm20 =>
      let val : BitVec 64 := (imm20 ++ 0#12).signExtend 64
      mkOutcome s { writeRegSecure st1 rd val with pc := nextPc } rd
    | .auipc rd imm20 =>
      let val : BitVec 64 := st.pc + (imm20 ++ 0#12).signExtend 64
      mkOutcome s { writeRegSecure st1 rd val with pc := nextPc } rd
    | .jal rd off =>
      mkOutcome s { writeRegSecure st1 rd nextPc with pc := st.pc + off.signExtend 64 } rd
    | .jalr rd rs1 imm12 =>
      let target := (readRegSecure st1 rs1 + imm12.signExtend 64) &&& ~~~1#64
      mkOutcome s { writeRegSecure st1 rd nextPc with pc := target } rd
    | .beq rs1 rs2 off =>
      let take := readRegSecure st1 rs1 == readRegSecure st1 rs2
      mkOutcome s { st1 with pc := if take then st.pc + off.signExtend 64 else nextPc }
    | .bne rs1 rs2 off =>
      let take := readRegSecure st1 rs1 != readRegSecure st1 rs2
      mkOutcome s { st1 with pc := if take then st.pc + off.signExtend 64 else nextPc }
    | .blt rs1 rs2 off =>
      let take := BitVec.slt (readRegSecure st1 rs1) (readRegSecure st1 rs2)
      mkOutcome s { st1 with pc := if take then st.pc + off.signExtend 64 else nextPc }
    | .bge rs1 rs2 off =>
      let take := !BitVec.slt (readRegSecure st1 rs1) (readRegSecure st1 rs2)
      mkOutcome s { st1 with pc := if take then st.pc + off.signExtend 64 else nextPc }
    | .bltu rs1 rs2 off =>
      let take := BitVec.ult (readRegSecure st1 rs1) (readRegSecure st1 rs2)
      mkOutcome s { st1 with pc := if take then st.pc + off.signExtend 64 else nextPc }
    | .bgeu rs1 rs2 off =>
      let take := !BitVec.ult (readRegSecure st1 rs1) (readRegSecure st1 rs2)
      mkOutcome s { st1 with pc := if take then st.pc + off.signExtend 64 else nextPc }
    | .lb rd rs1 imm12 =>
      let addr := readRegSecure st1 rs1 + imm12.signExtend 64
      match loadByteSecure st1 addr with
      | some b =>
        let vce := hwVaultCe st1.privMode addr true
        mkOutcome s { writeRegSecure st1 rd (b.signExtend 64) with pc := nextPc } rd
          (vce := vce) (vrdata := hwVaultRdataBus vce (b.zeroExtend 64))
      | none => mkOutcome s (trapSecure st1 CAUSE_LOAD_FAULT addr)
    | .lbu rd rs1 imm12 =>
      let addr := readRegSecure st1 rs1 + imm12.signExtend 64
      match loadByteSecure st1 addr with
      | some b =>
        let vce := hwVaultCe st1.privMode addr true
        mkOutcome s { writeRegSecure st1 rd (b.zeroExtend 64) with pc := nextPc } rd
          (vce := vce) (vrdata := hwVaultRdataBus vce (b.zeroExtend 64))
      | none => mkOutcome s (trapSecure st1 CAUSE_LOAD_FAULT addr)
    | .lh rd rs1 imm12 =>
      let addr := readRegSecure st1 rs1 + imm12.signExtend 64
      if pmpAllowRange st1 addr 2 PMP_R && inDramRange addr 2 then
        let vce := hwVaultCe st1.privMode addr true
        let raw := readU16 st1.mem addr
        mkOutcome s { writeRegSecure st1 rd (raw.signExtend 64) with pc := nextPc } rd
          (vce := vce) (vrdata := hwVaultRdataBus vce (raw.zeroExtend 64))
      else mkOutcome s (trapSecure st1 CAUSE_LOAD_FAULT addr)
    | .lhu rd rs1 imm12 =>
      let addr := readRegSecure st1 rs1 + imm12.signExtend 64
      if pmpAllowRange st1 addr 2 PMP_R && inDramRange addr 2 then
        let vce := hwVaultCe st1.privMode addr true
        let raw := readU16 st1.mem addr
        mkOutcome s { writeRegSecure st1 rd (raw.zeroExtend 64) with pc := nextPc } rd
          (vce := vce) (vrdata := hwVaultRdataBus vce (raw.zeroExtend 64))
      else mkOutcome s (trapSecure st1 CAUSE_LOAD_FAULT addr)
    | .lw rd rs1 imm12 =>
      let addr := readRegSecure st1 rs1 + imm12.signExtend 64
      if pmpAllowRange st1 addr 4 PMP_R && inDramRange addr 4 then
        let vce := hwVaultCe st1.privMode addr true
        let raw := readU32 st1.mem addr
        mkOutcome s { writeRegSecure st1 rd (raw.signExtend 64) with pc := nextPc } rd
          (vce := vce) (vrdata := hwVaultRdataBus vce (raw.zeroExtend 64))
      else mkOutcome s (trapSecure st1 CAUSE_LOAD_FAULT addr)
    | .lwu rd rs1 imm12 =>
      let addr := readRegSecure st1 rs1 + imm12.signExtend 64
      if pmpAllowRange st1 addr 4 PMP_R && inDramRange addr 4 then
        let vce := hwVaultCe st1.privMode addr true
        let raw := readU32 st1.mem addr
        mkOutcome s { writeRegSecure st1 rd (raw.zeroExtend 64) with pc := nextPc } rd
          (vce := vce) (vrdata := hwVaultRdataBus vce (raw.zeroExtend 64))
      else mkOutcome s (trapSecure st1 CAUSE_LOAD_FAULT addr)
    | .ld rd rs1 imm12 =>
      let addr := readRegSecure st1 rs1 + imm12.signExtend 64
      let (optVal, vce, vrdata, macAct) := hwLoad64 s addr
      match optVal with
      | some v =>
        mkOutcome s { writeRegSecure st1 rd v with pc := nextPc } rd
          (vce := vce) (vrdata := vrdata) (macAct := macAct)
      | none => mkOutcome s (trapSecure st1 CAUSE_LOAD_FAULT addr)
    | .sb rs1 rs2 imm12 =>
      let addr := readRegSecure st1 rs1 + imm12.signExtend 64
      let b : BitVec 8 := (readRegSecure st1 rs2).extractLsb' 0 8
      match storeByteSecure st1 addr b with
      | some st2 =>
        let vce := hwVaultCe st1.privMode addr true
        let uValid := addr == UART0_BASE
        mkOutcome s { st2 with pc := nextPc } (vce := vce) (vwe := vce)
          (uValid := uValid) (uByte := if uValid then b else 0#8)
      | none => mkOutcome s (trapSecure st1 CAUSE_STORE_FAULT addr)
    | .sh rs1 rs2 imm12 =>
      let addr := readRegSecure st1 rs1 + imm12.signExtend 64
      let v : BitVec 16 := (readRegSecure st1 rs2).extractLsb' 0 16
      if pmpAllowRange st1 addr 2 PMP_W && inDramRange addr 2 then
        let vce := hwVaultCe st1.privMode addr true
        mkOutcome s { st1 with mem := writeU16 st1.mem addr v, pc := nextPc } (vce := vce) (vwe := vce)
      else mkOutcome s (trapSecure st1 CAUSE_STORE_FAULT addr)
    | .sw rs1 rs2 imm12 =>
      let addr := readRegSecure st1 rs1 + imm12.signExtend 64
      let v : BitVec 32 := (readRegSecure st1 rs2).extractLsb' 0 32
      if pmpAllowRange st1 addr 4 PMP_W && inDramRange addr 4 then
        let vce := hwVaultCe st1.privMode addr true
        mkOutcome s { st1 with mem := writeU32 st1.mem addr v, pc := nextPc } (vce := vce) (vwe := vce)
      else mkOutcome s (trapSecure st1 CAUSE_STORE_FAULT addr)
    | .sd rs1 rs2 imm12 =>
      let addr := readRegSecure st1 rs1 + imm12.signExtend 64
      let v := readRegSecure st1 rs2
      if !pmpAllowRange st1 addr 8 PMP_W then
        mkOutcome s (trapSecure st1 CAUSE_STORE_FAULT addr)
      else if st1.privMode == PRIV_M && addr == VAULT_ZEROIZE_ADDR then
        let (mem', eZ, tZ) := hwZeroizeVaultSlot st1.mem v
        mkOutcome s { st1 with mem := mem', pc := nextPc }
          (vce := true) (vwe := true) (vzero := true) (extraE := eZ) (extraT := tZ)
      else if st1.privMode == PRIV_M && inSocMmio addr then
        let k1'  := if addr == MAC61_K1_ADDR  then v else s.macK1
        let k2'  := if addr == MAC61_K2_ADDR  then v else s.macK2
        let msg' := if addr == MAC61_MSG_ADDR then v else s.macMsg
        let exp' := if addr == MAC61_EXP_ADDR then v else s.macExp
        mkOutcome s { st1 with pc := nextPc } (macAct := true) (k1 := k1') (k2 := k2') (msg := msg') (exp := exp')
      else if inDramRange addr 8 then
        let vce := hwVaultCe st1.privMode addr true
        mkOutcome s { st1 with mem := writeU64 st1.mem addr v, pc := nextPc } (vce := vce) (vwe := vce)
      else
        mkOutcome s (trapSecure st1 CAUSE_STORE_FAULT addr)
    | .addi rd rs1 imm12 =>
      mkOutcome s { writeRegSecure st1 rd (readRegSecure st1 rs1 + imm12.signExtend 64) with pc := nextPc } rd
    | .slti rd rs1 imm12 =>
      let val : BitVec 64 := if BitVec.slt (readRegSecure st1 rs1) (imm12.signExtend 64) then 1#64 else 0#64
      mkOutcome s { writeRegSecure st1 rd val with pc := nextPc } rd
    | .sltiu rd rs1 imm12 =>
      let val : BitVec 64 := if BitVec.ult (readRegSecure st1 rs1) (imm12.signExtend 64) then 1#64 else 0#64
      mkOutcome s { writeRegSecure st1 rd val with pc := nextPc } rd
    | .xori rd rs1 imm12 =>
      mkOutcome s { writeRegSecure st1 rd (readRegSecure st1 rs1 ^^^ imm12.signExtend 64) with pc := nextPc } rd
    | .ori rd rs1 imm12 =>
      mkOutcome s { writeRegSecure st1 rd (readRegSecure st1 rs1 ||| imm12.signExtend 64) with pc := nextPc } rd
    | .andi rd rs1 imm12 =>
      mkOutcome s { writeRegSecure st1 rd (readRegSecure st1 rs1 &&& imm12.signExtend 64) with pc := nextPc } rd
    | .slli rd rs1 shamt =>
      mkOutcome s { writeRegSecure st1 rd (readRegSecure st1 rs1 <<< shamt.toNat) with pc := nextPc } rd
    | .srli rd rs1 shamt =>
      mkOutcome s { writeRegSecure st1 rd (readRegSecure st1 rs1 >>> shamt.toNat) with pc := nextPc } rd
    | .srai rd rs1 shamt =>
      mkOutcome s { writeRegSecure st1 rd (BitVec.sshiftRight (readRegSecure st1 rs1) shamt.toNat) with pc := nextPc } rd
    | .add rd rs1 rs2 =>
      mkOutcome s { writeRegSecure st1 rd (readRegSecure st1 rs1 + readRegSecure st1 rs2) with pc := nextPc } rd
    | .sub rd rs1 rs2 =>
      mkOutcome s { writeRegSecure st1 rd (readRegSecure st1 rs1 - readRegSecure st1 rs2) with pc := nextPc } rd
    | .sll rd rs1 rs2 =>
      let sh := ((readRegSecure st1 rs2).extractLsb' 0 6).toNat
      mkOutcome s { writeRegSecure st1 rd (readRegSecure st1 rs1 <<< sh) with pc := nextPc } rd
    | .slt rd rs1 rs2 =>
      let val : BitVec 64 := if BitVec.slt (readRegSecure st1 rs1) (readRegSecure st1 rs2) then 1#64 else 0#64
      mkOutcome s { writeRegSecure st1 rd val with pc := nextPc } rd
    | .sltu rd rs1 rs2 =>
      let val : BitVec 64 := if BitVec.ult (readRegSecure st1 rs1) (readRegSecure st1 rs2) then 1#64 else 0#64
      mkOutcome s { writeRegSecure st1 rd val with pc := nextPc } rd
    | .xor rd rs1 rs2 =>
      mkOutcome s { writeRegSecure st1 rd (readRegSecure st1 rs1 ^^^ readRegSecure st1 rs2) with pc := nextPc } rd
    | .srl rd rs1 rs2 =>
      let sh := ((readRegSecure st1 rs2).extractLsb' 0 6).toNat
      mkOutcome s { writeRegSecure st1 rd (readRegSecure st1 rs1 >>> sh) with pc := nextPc } rd
    | .sra rd rs1 rs2 =>
      let sh := ((readRegSecure st1 rs2).extractLsb' 0 6).toNat
      mkOutcome s { writeRegSecure st1 rd (BitVec.sshiftRight (readRegSecure st1 rs1) sh) with pc := nextPc } rd
    | .or rd rs1 rs2 =>
      mkOutcome s { writeRegSecure st1 rd (readRegSecure st1 rs1 ||| readRegSecure st1 rs2) with pc := nextPc } rd
    | .and rd rs1 rs2 =>
      mkOutcome s { writeRegSecure st1 rd (readRegSecure st1 rs1 &&& readRegSecure st1 rs2) with pc := nextPc } rd
    | .csrrw rd rs1 csr =>
      if st1.privMode < csrMinPriv csr || csrReadOnly csr then
        mkOutcome s (trapSecure st1 CAUSE_ILLEGAL_INSN (word.zeroExtend 64))
      else
        let old := readSocCsr st1 s.merasure s.mtoggle csr
        let nw  := readRegSecure st1 rs1
        let st2 := writeCsrSecure (writeRegSecure st1 rd old) csr nw
        mkOutcome s { st2 with pc := nextPc } rd
    | .csrrs rd rs1 csr =>
      if st1.privMode < csrMinPriv csr || (rs1 != 0#5 && csrReadOnly csr) then
        mkOutcome s (trapSecure st1 CAUSE_ILLEGAL_INSN (word.zeroExtend 64))
      else
        let old  := readSocCsr st1 s.merasure s.mtoggle csr
        let mask := readRegSecure st1 rs1
        let st2  := writeRegSecure st1 rd old
        let st3  := if rs1 != 0#5 then writeCsrSecure st2 csr (old ||| mask) else st2
        mkOutcome s { st3 with pc := nextPc } rd
    | .csrrc rd rs1 csr =>
      if st1.privMode < csrMinPriv csr || (rs1 != 0#5 && csrReadOnly csr) then
        mkOutcome s (trapSecure st1 CAUSE_ILLEGAL_INSN (word.zeroExtend 64))
      else
        let old  := readSocCsr st1 s.merasure s.mtoggle csr
        let mask := readRegSecure st1 rs1
        let st2  := writeRegSecure st1 rd old
        let st3  := if rs1 != 0#5 then writeCsrSecure st2 csr (old &&& ~~~mask) else st2
        mkOutcome s { st3 with pc := nextPc } rd
    | .csrrwi rd zimm csr =>
      if st1.privMode < csrMinPriv csr || csrReadOnly csr then
        mkOutcome s (trapSecure st1 CAUSE_ILLEGAL_INSN (word.zeroExtend 64))
      else
        let old := readSocCsr st1 s.merasure s.mtoggle csr
        let nw  := zimm.zeroExtend 64
        let st2 := writeCsrSecure (writeRegSecure st1 rd old) csr nw
        mkOutcome s { st2 with pc := nextPc } rd
    | .csrrsi rd zimm csr =>
      if st1.privMode < csrMinPriv csr || (zimm != 0#5 && csrReadOnly csr) then
        mkOutcome s (trapSecure st1 CAUSE_ILLEGAL_INSN (word.zeroExtend 64))
      else
        let old  := readSocCsr st1 s.merasure s.mtoggle csr
        let mask := zimm.zeroExtend 64
        let st2  := writeRegSecure st1 rd old
        let st3  := if zimm != 0#5 then writeCsrSecure st2 csr (old ||| mask) else st2
        mkOutcome s { st3 with pc := nextPc } rd
    | .csrrci rd zimm csr =>
      if st1.privMode < csrMinPriv csr || (zimm != 0#5 && csrReadOnly csr) then
        mkOutcome s (trapSecure st1 CAUSE_ILLEGAL_INSN (word.zeroExtend 64))
      else
        let old  := readSocCsr st1 s.merasure s.mtoggle csr
        let mask := zimm.zeroExtend 64
        let st2  := writeRegSecure st1 rd old
        let st3  := if zimm != 0#5 then writeCsrSecure st2 csr (old &&& ~~~mask) else st2
        mkOutcome s { st3 with pc := nextPc } rd
    | .ecall =>
      let cause :=
        if st1.privMode == PRIV_U then CAUSE_ECALL_U
        else if st1.privMode == PRIV_S then CAUSE_ECALL_S
        else CAUSE_ECALL_M
      mkOutcome s (trapSecure st1 cause 0#64)
    | .wfi =>
      if st1.privMode == PRIV_U then
        mkOutcome s (trapSecure st1 CAUSE_ILLEGAL_INSN (word.zeroExtend 64))
      else
        mkOutcome s { st1 with halted := true, pc := nextPc }
    | .mret =>
      if st1.privMode != PRIV_M then
        mkOutcome s (trapSecure st1 CAUSE_ILLEGAL_INSN (word.zeroExtend 64))
      else
        let mpp : BitVec 2 := st1.mstatus.extractLsb' 11 2
        let newMstatus := st1.mstatus &&& ~~~0x1800#64
        mkOutcome s { st1 with privMode := mpp, mstatus := newMstatus, pc := st1.mepc }
    | .illegal _ =>
      mkOutcome s (trapSecure st1 CAUSE_ILLEGAL_INSN (word.zeroExtend 64))

/-- Execute ONE synchronous hardware clock cycle (`posedge clk`) of `PhysProof-SoC v0.1`. -/
def rtlStep (s : SocState) : SocState :=
  let locks := pmpLockWireVec s.arch.pmpcfg0
  if s.arch.halted || s.arch.trapped then
    { s with
        clkCount := s.clkCount + 1
        lastSignals :=
          { phase := s.phase, pc := s.arch.pc, privMode := s.arch.privMode, pmpLockBits := locks } }
  else
    match s.phase with
    | .fetch =>
      let ok := pmpAllowRange s.arch s.arch.pc 4 PMP_X && inDramRange s.arch.pc 4
      let vce := hwVaultCe s.arch.privMode s.arch.pc ok
      let word := if ok then readU32 s.arch.mem s.arch.pc else 0#32
      let sig : RtlSignals :=
        { phase := .fetch, pc := s.arch.pc, privMode := s.arch.privMode, pmpLockBits := locks
        , vaultCe := vce, vaultWe := false, vaultRdataBus := hwVaultRdataBus vce (word.zeroExtend 64) }
      { s with
          phase := .decode
          clkCount := s.clkCount + 1
          ir := word
          fetchFault := !ok
          lastSignals := sig }
    | .decode =>
      let op := decode s.ir
      let sig : RtlSignals :=
        { phase := .decode, pc := s.arch.pc, privMode := s.arch.privMode, pmpLockBits := locks }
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
          pendingErasures := o.erasureDelta
          pendingToggles := o.toggleDelta
          pendingUartV := o.uartTxValid
          pendingUartB := o.uartTxByte
          lastSignals := sig }
    | .wb =>
      let sig : RtlSignals :=
        { phase := .wb, pc := s.pendingArch.pc, privMode := s.pendingArch.privMode
        , pmpLockBits := pmpLockWireVec s.pendingArch.pmpcfg0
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
          merasure := s.merasure + s.pendingErasures
          mtoggle := s.mtoggle + s.pendingToggles
          lastSignals := sig }

/-- Run `k` synchronous hardware clock cycles (`posedge clk`). -/
def rtlRun : Nat → SocState → SocState
  | 0, s => s
  | k + 1, s => rtlRun k (rtlStep s)

/-- Cycle-step that executes ONLY while `s.arch.privMode == PRIV_U` (pauses cleanly upon
    trap entry into M-mode, mirroring `LeanOS.Rv64.stepWhileUmode` at single-cycle granularity). -/
def rtlStepWhileUmode (s : SocState) : SocState :=
  if s.arch.privMode == PRIV_U then rtlStep s else s

/-- Run `k` clock cycles while in U-mode (pausing immediately once a trap vectors to M-mode). -/
def rtlRunUmode : Nat → SocState → SocState
  | 0, s => s
  | k + 1, s => rtlRunUmode k (rtlStepWhileUmode s)

end PhysProofSoC.SocCore
