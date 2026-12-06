import LeanOS.Rv64Isa
import LeanOS.BootProof
import LeanOS.Microkernel
import LeanOS.Stage3Isa
import LeanOS.Stage3Sv39Ipc
import PhysProofSoC.SocCore
import PhysProofSoC.RefinementProof

/-!
# PhysProofSoC.BootVerification — End-to-End 4-Phase RTL Boot Proofs (All 10 Verified ROMs)

Mechanically verifies in pure Lean 4 kernel (`0 sorryAx`, `0 Lean.ofReduceBool`, `0` custom axioms)
that ALL EIGHT verified `lean-os` Stage-1/2/3 ROMs (Phase-1 Baseline/Superopt, Stage-1 Isolation
Baseline/Superopt, Stage-2 Microkernel Baseline/Superopt, Stage-3 Live-Sv39 + 8-PMP + IPC
Baseline/Superopt) AND BOTH native `PhysProof-SoC` hardware integration ROMs (`socTileSelfTestRom`
and `v0.2` `custom0SelfTestRom` exercising `pp.mac61`, M-mode `pp.zeroize`, RV64M/W, and U-mode
`pp.zeroize` Illegal Instruction trap) boot byte-identically on the 4-phase synchronous RTL core.
-/

namespace PhysProofSoC.BootVerification

open LeanOS.Rv64
open LeanOS.ItsCrypto
open LeanOS.BootProof
open LeanOS.Microkernel
open LeanOS.Stage3Isa
open LeanOS.Stage3Sv39Ipc
open PhysProofSoC.Mac61Tile
open PhysProofSoC.LandauerTile
open PhysProofSoC.SocCore

set_option maxRecDepth 131072
set_option maxHeartbeats 4000000

/-- Observable RTL boot summary matching `lean-os` observables plus hardware telemetry. -/
structure RtlBootObs where
  uartTx   : List (BitVec 8)
  pmpcfg0  : BitVec 64
  pmpaddr0 : BitVec 64
  mcause   : BitVec 64
  privMode : BitVec 2
  halted   : Bool
  trapped  : Bool
  deriving DecidableEq, Repr

def observeRtl (s : SocState) : RtlBootObs :=
  { uartTx   := s.arch.uartTx
  , pmpcfg0  := s.arch.pmpcfg0
  , pmpaddr0 := s.arch.pmpaddr0
  , mcause   := s.arch.mcause
  , privMode := s.arch.privMode
  , halted   := s.arch.halted
  , trapped  := s.arch.trapped }

/-! ### Part 1: Phase-1 Reset-Vector ROMs on 4-Phase RTL (`"OK\n"`) -/

theorem rtl_phase1_baseline_boots_ok :
    observeRtl (rtlRun (4 * 20) (mkSocState bootBaselineRom [])) =
      { uartTx := expectedUartOk, pmpcfg0 := 0x1F#64, pmpaddr0 := 0x003FFFFFFFFFFFFF#64
      , mcause := 0#64, privMode := PRIV_M, halted := true, trapped := false } := by
  decide

theorem rtl_phase1_superopt_boots_ok :
    observeRtl (rtlRun (4 * 20) (mkSocState bootSuperoptRom [])) =
      { uartTx := expectedUartOk, pmpcfg0 := 0x1F#64, pmpaddr0 := 0x003FFFFFFFFFFFFF#64
      , mcause := 0#64, privMode := PRIV_M, halted := true, trapped := false } := by
  decide

theorem rtl_phase1_superopt_equiv_baseline :
    observeRtl (rtlRun (4 * 20) (mkSocState bootSuperoptRom [])) =
    observeRtl (rtlRun (4 * 20) (mkSocState bootBaselineRom [])) := by
  rw [rtl_phase1_superopt_boots_ok, rtl_phase1_baseline_boots_ok]

/-! ### Part 2: Stage-1 P=NP-Invariant Locked-PMP Isolation ROMs on 4-Phase RTL (`"PMP_OK\n"`) -/

theorem rtl_stage1_baseline_boots_pmp_ok :
    let fin := rtlRun (4 * 64) (mkSocState bootIsolationRom umodeAttackPayload)
    observeRtl fin =
      { uartTx := expectedUartPmpOk, pmpcfg0 := STAGE1_PMPCFG0, pmpaddr0 := STAGE1_PMPADDR0
      , mcause := CAUSE_LOAD_FAULT, privMode := PRIV_M, halted := true, trapped := false } ∧
    fin.arch.mem 0x80001000#64 = 0xA5#8 ∧
    fin.arch.mtval = 0x80001000#64 := by
  decide

theorem rtl_stage1_superopt_boots_pmp_ok :
    let fin := rtlRun (4 * 50) (mkSocState bootIsolationSuperoptRom umodeAttackPayload)
    observeRtl fin =
      { uartTx := expectedUartPmpOk, pmpcfg0 := STAGE1_PMPCFG0, pmpaddr0 := STAGE1_PMPADDR0
      , mcause := CAUSE_LOAD_FAULT, privMode := PRIV_M, halted := true, trapped := false } ∧
    fin.arch.mem 0x80001000#64 = 0xA5#8 ∧
    fin.arch.mtval = 0x80001000#64 := by
  decide

/-! ### Part 3: Stage-2 Verified Capability `ECALL` Microkernel ROMs on 4-Phase RTL (`"SYS_OK\n"`) -/

def expectedUartSysOk : List (BitVec 8) :=
  [0x53#8, 0x59#8, 0x53#8, 0x5F#8, 0x4F#8, 0x4B#8, 0x0A#8]

theorem rtl_stage2_baseline_boots_sys_ok :
    let fin := rtlRun (4 * 160) (mkSocState bootMicrokernelRom umodeMicrokernelPayload)
    observeRtl fin =
      { uartTx := expectedUartSysOk, pmpcfg0 := STAGE1_PMPCFG0, pmpaddr0 := STAGE1_PMPADDR0
      , mcause := CAUSE_LOAD_FAULT, privMode := PRIV_M, halted := true, trapped := false } ∧
    fin.arch.mem VAULT_OTP_ADDR = 0#8 ∧
    fin.arch.mem VAULT_CANARY_ADDR = 0xA5#8 := by
  decide

theorem rtl_stage2_superopt_boots_sys_ok :
    let fin := rtlRun (4 * 135) (mkSocState bootMicrokernelSuperoptRom umodeMicrokernelPayload)
    observeRtl fin =
      { uartTx := expectedUartSysOk, pmpcfg0 := STAGE1_PMPCFG0, pmpaddr0 := STAGE1_PMPADDR0
      , mcause := CAUSE_LOAD_FAULT, privMode := PRIV_M, halted := true, trapped := false } ∧
    fin.arch.mem VAULT_OTP_ADDR = 0#8 ∧
    fin.arch.mem VAULT_CANARY_ADDR = 0xA5#8 := by
  decide

/-! ### Part 4: Stage-3 Live 3-Level Sv39 + 8-Entry PMP + $\mathbb{F}_{2^{61}-1}$ IPC ROMs (`"IPC_MAC_REJ_MMU_OK\n"`) -/

/-- Single-pass Stage-3 RTL boot contract checker: evaluates `rtlRun (4 * fuel)` ONCE so pure
    kernel `decide` avoids re-simulating 1,320 clock cycles per conjunct (zero `ofReduceBool`). -/
def passesRtlStage3Contract (mRom : List (BitVec 32)) (fuel : Nat) : Bool :=
  let fin := rtlRun (4 * fuel) (mkStage3SocState mRom domAPayload domBPayload)
  (observeStage3 fin.arch == expectedStage3Obs) &&
  decide (0 < fin.merasure) &&
  decide (fin.merasure ≤ fin.mtoggle)

private theorem passesRtlStage3Contract_unpack (mRom : List (BitVec 32)) (fuel : Nat)
    (h : passesRtlStage3Contract mRom fuel = true) :
    let fin := rtlRun (4 * fuel) (mkStage3SocState mRom domAPayload domBPayload)
    observeStage3 fin.arch = expectedStage3Obs ∧
    fin.arch.uartTx = expectedUartStage3 ∧
    fin.arch.pmpcfg0 = STAGE3_PMPCFG0 ∧
    fin.arch.satp = SATP_DOMB ∧
    fin.arch.mcause = CAUSE_LOAD_FAULT ∧
    fin.arch.mtval = DOMB_VA_ADV_VAULT ∧
    fin.arch.mmuWalks = 23 ∧
    fin.arch.mem STAGE3_VAULT_CANARY_ADDR = 0xA5#8 ∧
    readU64 fin.arch.mem STAGE3_IPC_TAG_ADDR = STAGE3_IPC_TAG ∧
    fin.arch.halted = true ∧
    fin.arch.trapped = false ∧
    0 < fin.merasure ∧
    fin.merasure ≤ fin.mtoggle := by
  unfold passesRtlStage3Contract at h
  dsimp only at h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  rcases h with ⟨⟨hObs, hPos⟩, hLe⟩
  refine ⟨hObs,
    congrArg Stage3Observable.uartTx hObs,
    congrArg Stage3Observable.pmpcfg0 hObs,
    congrArg Stage3Observable.satp hObs,
    congrArg Stage3Observable.mcause hObs,
    congrArg Stage3Observable.mtval hObs,
    congrArg Stage3Observable.mmuWalks hObs,
    congrArg Stage3Observable.vaultCanary hObs,
    congrArg Stage3Observable.ipcTag hObs,
    congrArg Stage3Observable.halted hObs,
    congrArg Stage3Observable.trapped hObs,
    hPos, hLe⟩

private theorem rtl_stage3_baseline_contract_ok :
    passesRtlStage3Contract bootStage3BaselineRom 330 = true := by
  decide

private theorem rtl_stage3_superopt_contract_ok :
    passesRtlStage3Contract bootStage3SuperoptRom 305 = true := by
  decide

/-- **Stage-3 Baseline RTL Boot (`rtl_stage3_baseline_boots_ok`)**:
    Boots `bootStage3BaselineRom` + `domAPayload` + `domBPayload` on the 4-phase RTL core
    (`4 * 330 = 1320` cycles) and verifies `"IPC_MAC_REJ_MMU_OK\n"`, 8-entry `STAGE3_PMPCFG0`,
    `satp = SATP_DOMB`, live Sv39 walks (`mmuWalks = 23`), adversarial Vault PTE PMP Access Fault
    (`mcause = 5`, `mtval = 0x1000`), intact Vault canary `0xA5`, and exact `wcMac61` mailbox tag. -/
theorem rtl_stage3_baseline_boots_ok :
    let fin := rtlRun (4 * 330) (mkStage3SocState bootStage3BaselineRom domAPayload domBPayload)
    observeStage3 fin.arch = expectedStage3Obs ∧
    fin.arch.uartTx = expectedUartStage3 ∧
    fin.arch.pmpcfg0 = STAGE3_PMPCFG0 ∧
    fin.arch.satp = SATP_DOMB ∧
    fin.arch.mcause = CAUSE_LOAD_FAULT ∧
    fin.arch.mtval = DOMB_VA_ADV_VAULT ∧
    fin.arch.mmuWalks = 23 ∧
    fin.arch.mem STAGE3_VAULT_CANARY_ADDR = 0xA5#8 ∧
    readU64 fin.arch.mem STAGE3_IPC_TAG_ADDR = STAGE3_IPC_TAG ∧
    fin.arch.halted = true ∧
    fin.arch.trapped = false ∧
    0 < fin.merasure ∧
    fin.merasure ≤ fin.mtoggle :=
  passesRtlStage3Contract_unpack bootStage3BaselineRom 330 rtl_stage3_baseline_contract_ok

/-- **Stage-3 Superoptimized RTL Boot (`rtl_stage3_superopt_boots_ok`)**:
    Boots `bootStage3SuperoptRom` + `domAPayload` + `domBPayload` on the 4-phase RTL core
    (`4 * 305 = 1220` cycles) with bit-for-bit identical Stage-3 observables to baseline. -/
theorem rtl_stage3_superopt_boots_ok :
    let fin := rtlRun (4 * 305) (mkStage3SocState bootStage3SuperoptRom domAPayload domBPayload)
    observeStage3 fin.arch = expectedStage3Obs ∧
    fin.arch.uartTx = expectedUartStage3 ∧
    fin.arch.pmpcfg0 = STAGE3_PMPCFG0 ∧
    fin.arch.satp = SATP_DOMB ∧
    fin.arch.mcause = CAUSE_LOAD_FAULT ∧
    fin.arch.mtval = DOMB_VA_ADV_VAULT ∧
    fin.arch.mmuWalks = 23 ∧
    fin.arch.mem STAGE3_VAULT_CANARY_ADDR = 0xA5#8 ∧
    readU64 fin.arch.mem STAGE3_IPC_TAG_ADDR = STAGE3_IPC_TAG ∧
    fin.arch.halted = true ∧
    fin.arch.trapped = false ∧
    0 < fin.merasure ∧
    fin.merasure ≤ fin.mtoggle :=
  passesRtlStage3Contract_unpack bootStage3SuperoptRom 305 rtl_stage3_superopt_contract_ok

theorem rtl_stage3_superopt_equiv_baseline :
    observeStage3 (rtlRun (4 * 305) (mkStage3SocState bootStage3SuperoptRom domAPayload domBPayload)).arch =
    observeStage3 (rtlRun (4 * 330) (mkStage3SocState bootStage3BaselineRom domAPayload domBPayload)).arch := by
  rw [rtl_stage3_superopt_boots_ok.1, rtl_stage3_baseline_boots_ok.1]

/-! ### Part 5: Native `PhysProof-SoC v0.1` Hardware Tile Integration ROM (`"SOC_OK\n"`) -/

private def rX0 : BitVec 5 := 0#5
private def rT0 : BitVec 5 := 5#5
private def rT1 : BitVec 5 := 6#5
private def rT2 : BitVec 5 := 7#5
private def rA0 : BitVec 5 := 10#5
private def rA1 : BitVec 5 := 11#5
private def rA2 : BitVec 5 := 12#5
private def rA3 : BitVec 5 := 13#5
private def rA4 : BitVec 5 := 14#5
private def rA5 : BitVec 5 := 15#5
private def rA6 : BitVec 5 := 16#5
private def rT3 : BitVec 5 := 28#5
private def rT4 : BitVec 5 := 29#5

/-- Native `PhysProof-SoC v0.1` hardware self-test ROM:
    1. Stores secret `0x0000_0000_0000_05A5` into Secret Vault slot `0x8000_1008`.
    2. Configures MAC61 MMIO (`0x1000_1000`) with `k1 = 7`, `k2 = 13`, `msg = 42`,
       reads constant-time hardware tag (`7*42 + 13 = 307`), writes `expected = tag`,
       verifies `MAC61_VERIFY == 1`.
    3. Triggers 1-cycle hardware Vault Zeroizer (`sd 8, 0x40(0x1000_1000)`), wiping `0x8000_1008` -> `0`.
    4. Reads `merasure` (`0xBC0`) and `mtoggle` (`0xBC1`) telemetry CSRs.
    5. Emits `"SOC_OK\n"` over UART0 (`0x1000_0000`) iff MAC verify == 1 and Vault slot == 0, then halts. -/
def socTileSelfTestRom : List (BitVec 32) :=
  [ -- 00..08: Write secret 0x5A5 to Vault slot 0x8000_1008
    encAuipc rT0 1#20                  -- 00: t0 = 0x8000_1000
  , encAddi  rT1 rX0 0x5A5#12          -- 04: t1 = 0x5A5
  , encSd    rT0 rT1 8#12              -- 08: Vault[0x8000_1008] = 0x5A5
    -- 0C..30: Exercise constant-time F_{2^61-1} MAC61 MMIO at 0x1000_1000
  , encLui   rA0 0x10001#20            -- 0C: a0 = 0x1000_1000 (MAC61_BASE)
  , encAddi  rT1 rX0 7#12              -- 10: k1 = 7
  , encSd    rA0 rT1 0#12              -- 14: MAC61_K1 = 7
  , encAddi  rT1 rX0 13#12             -- 18: k2 = 13
  , encSd    rA0 rT1 8#12              -- 1C: MAC61_K2 = 13
  , encAddi  rT1 rX0 42#12             -- 20: msg = 42
  , encSd    rA0 rT1 16#12             -- 24: MAC61_MSG = 42
  , encLd    rA1 rA0 24#12             -- 28: a1 = MAC61_TAG (= 307)
  , encSd    rA0 rA1 32#12             -- 2C: MAC61_EXP = a1
  , encLd    rA2 rA0 40#12             -- 30: a2 = MAC61_VERIFY (expect 1)
    -- 34..3C: Trigger 1-cycle hardware Vault Zeroizer on slot offset 8
  , encAddi  rT1 rX0 8#12              -- 34: slot offset = 8
  , encSd    rA0 rT1 64#12             -- 38: VAULT_ZEROIZE(8) -> wipes 0x8000_1008 in 1 cycle!
  , encLd    rT2 rT0 8#12              -- 3C: t2 = Vault[0x8000_1008] (expect 0)
    -- 40..44: Read Landauer telemetry CSRs (merasure=0xBC0, mtoggle=0xBC1)
  , encCsrrs rA3 rX0 CSR_MERASURE      -- 40: a3 = merasure
  , encCsrrs rA4 rX0 CSR_MTOGGLE       -- 44: a4 = mtoggle
    -- 48..54: Check a2 == 1 and t2 == 0, else jump to WFI at 0x90
  , encAddi  rT1 rX0 1#12              -- 48: t1 = 1
  , encBne   rA2 rT1 68#13             -- 4C: if a2 != 1 -> 0x90
  , encBne   rT2 rX0 64#13             -- 50: if t2 != 0 -> 0x90
    -- 54..8C: Emit "SOC_OK\n" over UART0 (0x1000_0000)
  , encLui   rA0 0x10000#20            -- 54: a0 = UART0_BASE
  , encAddi  rT1 rX0 0x053#12          -- 58: 'S'
  , encSb    rA0 rT1 0#12              -- 5C
  , encAddi  rT1 rX0 0x04F#12          -- 60: 'O'
  , encSb    rA0 rT1 0#12              -- 64
  , encAddi  rT1 rX0 0x043#12          -- 68: 'C'
  , encSb    rA0 rT1 0#12              -- 6C
  , encAddi  rT1 rX0 0x05F#12          -- 70: '_'
  , encSb    rA0 rT1 0#12              -- 74
  , encAddi  rT1 rX0 0x04F#12          -- 78: 'O'
  , encSb    rA0 rT1 0#12              -- 7C
  , encAddi  rT1 rX0 0x04B#12          -- 80: 'K'
  , encSb    rA0 rT1 0#12              -- 84
  , encAddi  rT1 rX0 0x00A#12          -- 88: '\n'
  , encSb    rA0 rT1 0#12              -- 8C
  , encWfi                             -- 90: wfi
  , encJalBack4                        -- 94: jal x0, -4
  ]

def expectedUartSocOk : List (BitVec 8) :=
  [0x53#8, 0x4F#8, 0x43#8, 0x5F#8, 0x4F#8, 0x4B#8, 0x0A#8]

theorem rtl_soc_tile_selftest_passes :
    let fin := rtlRun (4 * 42) (mkSocState socTileSelfTestRom [])
    fin.arch.uartTx = expectedUartSocOk ∧
    fin.arch.halted = true ∧
    fin.arch.trapped = false ∧
    readReg3 fin.arch rA1 = 307#64 ∧
    readReg3 fin.arch rA2 = 1#64 ∧
    readU64 fin.arch.mem 0x80001008#64 = 0#64 ∧
    0 < fin.merasure ∧
    fin.merasure ≤ fin.mtoggle := by
  decide

/-! ### Part 6: `v0.2` Verified `custom-0` (`pp.mac61` + `pp.zeroize` + U-Mode Trap) ROM (`"C0_OK\n"`) -/

/-- Untrusted U-mode payload loaded at `UCODE_BASE = 0x8000_2000`:
    attempts to execute M-mode-only `pp.zeroize a6, t1` to wipe Vault canary slot `0x8000_1000`.
    Hardware `pp_custom0_dec` MUST trap `CAUSE_ILLEGAL_INSN (2)` with `vaultZeroize = false`. -/
def umodeCustom0AttackPayload : List (BitVec 32) :=
  [ encAddi      rT1 rX0 0#12     -- 00: t1 = 0 (targets Vault canary 0x8000_1000!)
  , encPpZeroize rA6 rT1          -- 04: ILLEGAL in U-mode -> traps mcause=2!
  , encJalBack4                   -- 08: unreachable
  ]

/-- Native `PhysProof-SoC v0.2` `custom-0` + RV64M/W verification ROM:
    1. Seeds Vault canary `0xA5` at `0x8000_1000` and secret `0x5A5` at `0x8000_1008`.
    2. Executes 1-instruction `pp.mac61 a1, t1, t2, a0` on a 97-bit product
       `(k1 = 2^48 + 7, k2 = 13, msg = 2^48 + 42) -> tag = 0x0031_0008_0000_0133`.
    3. Exercises signed RV64M/W (`div`, `rem`, `mulw`, `addiw`).
    4. Executes M-mode `pp.zeroize a5, t1` wiping `0x8000_1008 -> 0` and returning `popcount64(0x5A5) = 6`.
    5. Locks PMP (`pmp0` ROM, `pmp1` Vault, `pmp2` U-Code `L=1`), drops to U-mode (`mret` -> `0x8000_2000`).
    6. Catches U-mode `pp.zeroize` Illegal Instruction trap (`mcause = 2`), verifies canary `0xA5` intact,
       emits `"C0_OK\n"`, and halts cleanly (`wfi`). -/
def custom0SelfTestRom : List (BitVec 32) :=
  [ -- 00..10: Seed Vault canary 0xA5 @ 0x8000_1000 and secret 0x5A5 @ 0x8000_1008
    encAuipc     rT0 1#20                        -- 00 (0): t0 = 0x8000_1000
  , encAddi      rT1 rX0 0x0A5#12                -- 04 (1): canary = 0xA5
  , encSb        rT0 rT1 0#12                    -- 08 (2): Vault[0x8000_1000] = 0xA5
  , encAddi      rT1 rX0 0x5A5#12                -- 0C (3): secret = 0x5A5
  , encSd        rT0 rT1 8#12                    -- 10 (4): Vault[0x8000_1008] = 0x5A5
    -- 14..30: 1-instruction verified custom-0 pp.mac61 on 97-bit product (> 2^64)
  , encAddi      rT1 rX0 1#12                    -- 14 (5): t1 = 1
  , encSlli      rT1 rT1 48#6                    -- 18 (6): t1 = 2^48
  , encAddi      rT1 rT1 7#12                    -- 1C (7): k1 = 2^48 + 7
  , encAddi      rT2 rX0 13#12                   -- 20 (8): k2 = 13
  , encAddi      rA0 rX0 1#12                    -- 24 (9): a0 = 1
  , encSlli      rA0 rA0 48#6                    -- 28 (10): a0 = 2^48
  , encAddi      rA0 rA0 42#12                   -- 2C (11): msg = 2^48 + 42
  , encPpMac61   rA1 rT1 rT2 rA0                 -- 30 (12): a1 = pp.mac61(k1, k2, msg) = 0x0031_0008_0000_0133
    -- 34..48: Signed RV64M + RV64W verification (div, rem, mulw, addiw)
  , encAddi      rT3 rX0 (BitVec.ofInt 12 (-7))  -- 34 (13): t3 = -7
  , encAddi      rT4 rX0 2#12                    -- 38 (14): t4 = 2
  , encDiv       rA2 rT3 rT4                     -- 3C (15): a2 = -3
  , encRem       rA3 rT3 rT4                     -- 40 (16): a3 = -1
  , encMulw      rA4 rT3 rT4                     -- 44 (17): a4 = -14
  , encAddiw     rA4 rA4 14#12                   -- 48 (18): a4 = 0
    -- 4C..54: M-mode custom-0 pp.zeroize wipes 0x8000_1008 in 1 cycle + returns popcount = 6
  , encAddi      rT1 rX0 8#12                    -- 4C (19): slot offset = 8
  , encPpZeroize rA5 rT1                         -- 50 (20): a5 = 6, Vault[0x8000_1008] = 0
  , encLd        rT2 rT0 8#12                    -- 54 (21): t2 = Vault[0x8000_1008] (= 0)
    -- 58..7C: Configure & hardware-lock PMP (pmp0 ROM, pmp1 Vault, pmp2 U-Code R|X|L)
  , encLui       rT1 0x20000#20                  -- 58 (22)
  , encAddi      rT1 rT1 0x1FF#12                -- 5C (23): STAGE1_PMPADDR0
  , encCsrrw     rX0 rT1 CSR_PMPADDR0            -- 60 (24)
  , encAddi      rT1 rT1 0x400#12                -- 64 (25): STAGE1_PMPADDR1
  , encCsrrw     rX0 rT1 CSR_PMPADDR1            -- 68 (26)
  , encAddi      rT1 rT1 0x400#12                -- 6C (27): STAGE1_PMPADDR2
  , encCsrrw     rX0 rT1 CSR_PMPADDR2            -- 70 (28)
  , encLui       rT1 0x009D2#20                  -- 74 (29)
  , encAddi      rT1 rT1 (BitVec.ofInt 12 (-2024)) -- 78 (30): 0x009D_1818
  , encCsrrw     rX0 rT1 CSR_PMPCFG0             -- 7C (31)
    -- 80..A0: Set mtvec = 0x8000_00A4, mepc = 0x8000_2000, MPP = U, mret
  , encAuipc     rT1 0#20                        -- 80 (32): t1 = 0x8000_0080
  , encAddi      rT1 rT1 0x24#12                 -- 84 (33): t1 = 0x8000_00A4 (trap handler)
  , encCsrrw     rX0 rT1 CSR_MTVEC               -- 88 (34)
  , encAddi      rT1 rX0 1#12                    -- 8C (35)
  , encSlli      rT1 rT1 12#6                    -- 90 (36): t1 = 0x1000
  , encAdd       rT1 rT0 rT1                     -- 94 (37): t1 = 0x8000_2000 (UCODE_BASE)
  , encCsrrw     rX0 rT1 CSR_MEPC                -- 98 (38)
  , encCsrrw     rX0 rX0 CSR_MSTATUS             -- 9C (39): MPP = PRIV_U
  , encMret                                      -- A0 (40): drop to U-mode!
    -- A4..F4: M-mode Trap Handler (verifies mcause=2 & canary=0xA5, emits "C0_OK\n")
  , encCsrrs     rT3 rX0 CSR_MCAUSE              -- A4 (41): t3 = mcause
  , encAddi      rT4 rX0 2#12                    -- A8 (42): CAUSE_ILLEGAL_INSN
  , encBne       rT3 rT4 0x44#13                 -- AC (43): if mcause != 2 -> 0xF0 (wfi)
  , encLbu       rT3 rT0 0#12                    -- B0 (44): t3 = Vault[0x8000_1000]
  , encAddi      rT4 rX0 0x0A5#12                -- B4 (45): 0xA5
  , encBne       rT3 rT4 0x38#13                 -- B8 (46): if canary != 0xA5 -> 0xF0 (wfi)
  , encLui       rA0 0x10000#20                  -- BC (47): UART0_BASE
  , encAddi      rT1 rX0 0x043#12                -- C0 (48): 'C'
  , encSb        rA0 rT1 0#12                    -- C4 (49)
  , encAddi      rT1 rX0 0x030#12                -- C8 (50): '0'
  , encSb        rA0 rT1 0#12                    -- CC (51)
  , encAddi      rT1 rX0 0x05F#12                -- D0 (52): '_'
  , encSb        rA0 rT1 0#12                    -- D4 (53)
  , encAddi      rT1 rX0 0x04F#12                -- D8 (54): 'O'
  , encSb        rA0 rT1 0#12                    -- DC (55)
  , encAddi      rT1 rX0 0x04B#12                -- E0 (56): 'K'
  , encSb        rA0 rT1 0#12                    -- E4 (57)
  , encAddi      rT1 rX0 0x00A#12                -- E8 (58): '\n'
  , encSb        rA0 rT1 0#12                    -- EC (59)
  , encWfi                                       -- F0 (60): wfi
  , encJalBack4                                  -- F4 (61): jal x0, -4
  ]

def expectedUartC0Ok : List (BitVec 8) :=
  [0x43#8, 0x30#8, 0x5F#8, 0x4F#8, 0x4B#8, 0x0A#8]

def custom0Mac61ExpectedTag : BitVec 64 := 0x0031000800000133#64

def passesCustom0Contract : Bool :=
  let fin := rtlRun (4 * 70) (mkSocState custom0SelfTestRom umodeCustom0AttackPayload)
  (fin.arch.uartTx == expectedUartC0Ok) &&
  (fin.arch.halted == true) &&
  (fin.arch.trapped == false) &&
  (readReg3 fin.arch rA1 == custom0Mac61ExpectedTag) &&
  (readReg3 fin.arch rA2 == 0xFFFFFFFFFFFFFFFD#64) &&
  (readReg3 fin.arch rA3 == 0xFFFFFFFFFFFFFFFF#64) &&
  (readReg3 fin.arch rA4 == 0#64) &&
  (readReg3 fin.arch rA5 == 6#64) &&
  (readU64 fin.arch.mem 0x80001008#64 == 0#64) &&
  (fin.arch.mem 0x80001000#64 == 0xA5#8) &&
  (fin.arch.mcause == CAUSE_ILLEGAL_INSN) &&
  (fin.arch.mtval == (encPpZeroize rA6 rT1).zeroExtend 64) &&
  decide (0 < fin.merasure) &&
  decide (fin.merasure ≤ fin.mtoggle)

private theorem rtl_custom0_contract_ok : passesCustom0Contract = true := by
  decide

/-- **Headline `v0.2` Custom-0 Boot Proof (`rtl_custom0_rom_passes`)**:
    Verifies end-to-end on the 4-phase RTL core (`4 * 70 = 280` cycles) that:
    1. `pp.mac61` computes the exact 97-bit folded $\mathbb{F}_{2^{61}-1}$ Wegman–Carter tag
       `0x0031_0008_0000_0133` in 1 instruction (matching `wcMac61`).
    2. Signed RV64M/W (`div`, `rem`, `mulw`, `addiw`) execute identically to RISC-V spec.
    3. M-mode `pp.zeroize` clears `Vault[0x8000_1008] -> 0` and returns `popcount64(0x5A5) = 6`.
    4. Untrusted U-mode `pp.zeroize` traps with `mcause = 2` (`CAUSE_ILLEGAL_INSN`) and
       `mtval = encPpZeroize rA6 rT1` while Vault canary `0x8000_1000 = 0xA5` remains intact.
    5. UART0 emits `"C0_OK\n"`, Landauer counters satisfy `0 < merasure ≤ mtoggle`, and core halts cleanly. -/
theorem rtl_custom0_rom_passes :
    let fin := rtlRun (4 * 70) (mkSocState custom0SelfTestRom umodeCustom0AttackPayload)
    fin.arch.uartTx = expectedUartC0Ok ∧
    fin.arch.halted = true ∧
    fin.arch.trapped = false ∧
    readReg3 fin.arch rA1 = custom0Mac61ExpectedTag ∧
    readReg3 fin.arch rA2 = 0xFFFFFFFFFFFFFFFD#64 ∧
    readReg3 fin.arch rA3 = 0xFFFFFFFFFFFFFFFF#64 ∧
    readReg3 fin.arch rA4 = 0#64 ∧
    readReg3 fin.arch rA5 = 6#64 ∧
    readU64 fin.arch.mem 0x80001008#64 = 0#64 ∧
    fin.arch.mem 0x80001000#64 = 0xA5#8 ∧
    fin.arch.mcause = CAUSE_ILLEGAL_INSN ∧
    fin.arch.mtval = (encPpZeroize rA6 rT1).zeroExtend 64 ∧
    0 < fin.merasure ∧
    fin.merasure ≤ fin.mtoggle := by
  have h := rtl_custom0_contract_ok
  unfold passesCustom0Contract at h
  dsimp only at h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩

end PhysProofSoC.BootVerification
