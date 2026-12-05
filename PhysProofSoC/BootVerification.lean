import LeanOS.Rv64Isa
import LeanOS.BootProof
import LeanOS.Microkernel
import PhysProofSoC.SocCore
import PhysProofSoC.RefinementProof

/-!
# PhysProofSoC.BootVerification — End-to-End 4-Phase RTL Boot Proofs (All 6 `lean-os` ROMs + SoC Tile ROM)

Mechanically verifies in pure Lean 4 kernel (`0 sorryAx`, `0 Lean.ofReduceBool`, `0` custom axioms)
that ALL SIX verified `lean-os` Stage-1/2 ROMs AND our native `PhysProof-SoC` tile integration ROM
(exercising the constant-time $\mathbb{F}_{2^{61}-1}$ MAC61 MMIO engine, 1-cycle hardware Vault
Zeroizer, and Landauer `merasure`/`mtoggle` telemetry CSRs) boot byte-identically on the 4-phase
synchronous RTL machine (`rtlRun`).
-/

namespace PhysProofSoC.BootVerification

open LeanOS.Rv64
open LeanOS.BootProof
open LeanOS.Microkernel
open PhysProofSoC.Mac61Tile
open PhysProofSoC.SocCore

set_option maxRecDepth 65536
set_option maxHeartbeats 1600000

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

/-! ### Part 4: Native `PhysProof-SoC` Hardware Tile Integration ROM (`"SOC_OK\n"`) -/

private def rX0 : BitVec 5 := 0#5
private def rT0 : BitVec 5 := 5#5
private def rT1 : BitVec 5 := 6#5
private def rT2 : BitVec 5 := 7#5
private def rA0 : BitVec 5 := 10#5
private def rA1 : BitVec 5 := 11#5
private def rA2 : BitVec 5 := 12#5
private def rA3 : BitVec 5 := 13#5
private def rA4 : BitVec 5 := 14#5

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
    -- 0C..2C: Exercise constant-time F_{2^61-1} MAC61 MMIO at 0x1000_1000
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
    readRegSecure fin.arch rA1 = 307#64 ∧
    readRegSecure fin.arch rA2 = 1#64 ∧
    readU64 fin.arch.mem 0x80001008#64 = 0#64 ∧
    0 < fin.merasure ∧
    fin.merasure ≤ fin.mtoggle := by
  decide

end PhysProofSoC.BootVerification
