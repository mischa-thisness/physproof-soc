import LeanOS.Rv64Isa
import LeanOS.SecurityProof
import LeanOS.ItsCrypto
import PhysProofSoC.SocCore

/-!
# PhysProofSoC.RefinementProof — Pure Kernel Hardware-to-ISA Refinement & Wire Noninterference

Mechanically verifies the complete hardware security & functional refinement stack for
`PhysProof-SoC v0.1` with **0 `sorryAx`**, **0 `Lean.ofReduceBool`**, and **0 custom axioms**
(`⊆ [propext, Classical.choice, Quot.sound]`):

1. `rtl_vault_ce_low_in_umode`: **Single-Cycle Physical Vault Gate Isolation** — on EVERY clock
   cycle (`fetch`/`decode`/`exec`/`wb`) where `privMode = PRIV_U`, hardware wires `vaultCe`,
   `vaultWe`, `vaultZeroize` are `false` and `vaultRdataBus = 0#64`.
2. `rtl_inst_refines_stepSecure`: **Instruction-Level ISA Refinement** — 4 synchronous hardware
   clock cycles (`rtlRun 4`) from `.fetch` project identically to `LeanOS.Rv64.stepSecure` for
   all standard RV64I + Zicsr + PMP + DRAM + UART0 instructions.
3. `rtl_umode_inst_refines_stepSecure` & `rtl_n_umode_insts_refines_runUmode`: **Unconditional
   U-Mode Refinement** — under Stage-1 PMP, ANY arbitrary untrusted U-mode binary executes on
   the 4-phase RTL core identically to `LeanOS.Rv64.runUmode` with zero instruction restrictions.
4. `rtl_pmp_lock_wire_immutable`: **Multi-Cycle Hardware PMP Lock Immutability** — once `L=1`
   is latched on PMP entry `idx`, its config byte and address register remain immutable across
   ANY `k : Nat` clock cycles.
5. `rtl_vault_zeroize_clears_slot`: **1-Cycle Hardware Vault Zeroization + Exact Landauer Count**
   — M-mode store to `VAULT_ZEROIZE_ADDR` clears the target 8-byte Vault slot to `0#64`, preserves
   all other Vault bytes, and accounts for exact `popcount64 oldWord` bit erasures.
6. `rtl_mac61_mmio_refines_itscrypto`: **Hardware MAC61 MMIO Refinement** — M-mode `ld` from
   `MAC61_TAG_ADDR` returns exact `LeanOS.ItsCrypto.wcMac61`.
7. `rtl_cycle_vault_noninterference`: **Cycle-Accurate Wire-Level Noninterference** — across
   ANY `k : Nat` individual clock cycles of arbitrary untrusted U-mode execution, two `SocState`s
   agreeing outside the 4 KB Secret Vault produce bit-for-bit identical architectural state,
   FSM latches, `merasure`/`mtoggle` counters, AND observable `RtlSignals` bus wires.
-/

namespace PhysProofSoC.RefinementProof

open LeanOS.Rv64
open LeanOS.SecurityProof
open LeanOS.ItsCrypto
open PhysProofSoC.Mac61Tile
open PhysProofSoC.LandauerTile
open PhysProofSoC.SocCore

/-! ### Section 1: Single-Cycle Physical Vault Gate Isolation (`vaultCe = 0` in U-Mode) -/

theorem hwVaultCe_umode (addr : BitVec 64) (ok : Bool) :
    hwVaultCe PRIV_U addr ok = false := by
  simp [hwVaultCe, PRIV_U, PRIV_M]

theorem hwLoad64_umode_vault (s : SocState) (addr : BitVec 64)
    (hU : s.arch.privMode = PRIV_U) :
    (hwLoad64 s addr).2.1 = false ∧ (hwLoad64 s addr).2.2.1 = 0#64 := by
  unfold hwLoad64
  simp only [hU, show (PRIV_U == PRIV_M) = false by decide, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  by_cases hAllow : pmpAllowRange s.arch addr 8 PMP_R = true
  · simp only [hAllow, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    by_cases hDram : inDramRange addr 8 = true
    · simp only [hDram, ↓reduceIte]
      by_cases hV : inVault addr = true
      · simp [hV, hwVaultCe_umode, hwVaultRdataBus]
      · simp [hV]
    · simp [hDram]
  · simp [hAllow]

private def VaultQuiet (o : ExecOutcome) : Prop :=
  o.vaultCe = false ∧ o.vaultWe = false ∧ o.vaultRdata = 0#64 ∧ o.vaultZeroize = false

private theorem mkOutcome_vaultQuiet {s : SocState} {n : SecureState} {rd : BitVec 5}
    {vce vwe : Bool} {vr : BitVec 64} {vz ma uv : Bool} {ub : BitVec 8}
    {k1 k2 m e : BitVec 64} {eE eT : Nat}
    (h1 : vce = false) (h2 : vwe = false) (h3 : vr = 0#64) (h4 : vz = false) :
    VaultQuiet (mkOutcome s n rd vce vwe vr vz ma uv ub k1 k2 m e eE eT) :=
  ⟨h1, h2, h3, h4⟩

theorem execDatapath_umode_vault (s : SocState) (hU : s.arch.privMode = PRIV_U) :
    (execDatapath s).vaultCe = false ∧
    (execDatapath s).vaultWe = false ∧
    (execDatapath s).vaultRdata = 0#64 ∧
    (execDatapath s).vaultZeroize = false := by
  change VaultQuiet (execDatapath s)
  unfold execDatapath
  dsimp only
  cases s.fetchFault
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hPrivFalse : (s.arch.privMode == PRIV_M) = false := by rw [hU]; decide
    have hVceF : ∀ a, hwVaultCe s.arch.privMode a true = false := fun a => by rw [hU]; exact hwVaultCe_umode a true
    have hVrF  : ∀ a w, hwVaultRdataBus (hwVaultCe s.arch.privMode a true) w = 0#64 := fun a w => by
      rw [hVceF a]; rfl
    cases s.decOp with
    | lb _ _ _ => dsimp only; split; exact mkOutcome_vaultQuiet (hVceF _) rfl (hVrF _ _) rfl; exact mkOutcome_vaultQuiet rfl rfl rfl rfl
    | lbu _ _ _ => dsimp only; split; exact mkOutcome_vaultQuiet (hVceF _) rfl (hVrF _ _) rfl; exact mkOutcome_vaultQuiet rfl rfl rfl rfl
    | lh _ _ _ => dsimp only; split; exact mkOutcome_vaultQuiet (hVceF _) rfl (hVrF _ _) rfl; exact mkOutcome_vaultQuiet rfl rfl rfl rfl
    | lhu _ _ _ => dsimp only; split; exact mkOutcome_vaultQuiet (hVceF _) rfl (hVrF _ _) rfl; exact mkOutcome_vaultQuiet rfl rfl rfl rfl
    | lw _ _ _ => dsimp only; split; exact mkOutcome_vaultQuiet (hVceF _) rfl (hVrF _ _) rfl; exact mkOutcome_vaultQuiet rfl rfl rfl rfl
    | lwu _ _ _ => dsimp only; split; exact mkOutcome_vaultQuiet (hVceF _) rfl (hVrF _ _) rfl; exact mkOutcome_vaultQuiet rfl rfl rfl rfl
    | ld _ rs1 imm12 =>
      dsimp only
      have hL := hwLoad64_umode_vault s (readRegSecure { s.arch with mcycle := s.arch.mcycle + 1 } rs1 + imm12.signExtend 64) hU
      cases hEq : hwLoad64 s (readRegSecure { s.arch with mcycle := s.arch.mcycle + 1 } rs1 + imm12.signExtend 64) with
      | mk optVal rest =>
        cases rest with
        | mk vce rest2 =>
          cases rest2 with
          | mk vrdata macAct =>
            rw [hEq] at hL
            cases optVal with
            | none => exact mkOutcome_vaultQuiet rfl rfl rfl rfl
            | some v => exact mkOutcome_vaultQuiet hL.1 rfl hL.2 rfl
    | sb _ _ _ => dsimp only; split; exact mkOutcome_vaultQuiet (hVceF _) (hVceF _) rfl rfl; exact mkOutcome_vaultQuiet rfl rfl rfl rfl
    | sh _ _ _ => dsimp only; split; exact mkOutcome_vaultQuiet (hVceF _) (hVceF _) rfl rfl; exact mkOutcome_vaultQuiet rfl rfl rfl rfl
    | sw _ _ _ => dsimp only; split; exact mkOutcome_vaultQuiet (hVceF _) (hVceF _) rfl rfl; exact mkOutcome_vaultQuiet rfl rfl rfl rfl
    | sd _ _ _ =>
      dsimp only
      simp only [hPrivFalse, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      split
      · exact mkOutcome_vaultQuiet rfl rfl rfl rfl
      · split
        · exact mkOutcome_vaultQuiet (hVceF _) (hVceF _) rfl rfl
        · exact mkOutcome_vaultQuiet rfl rfl rfl rfl
    | csrrw _ _ _ => dsimp only; split <;> exact mkOutcome_vaultQuiet rfl rfl rfl rfl
    | csrrs _ _ _ => dsimp only; split <;> exact mkOutcome_vaultQuiet rfl rfl rfl rfl
    | csrrc _ _ _ => dsimp only; split <;> exact mkOutcome_vaultQuiet rfl rfl rfl rfl
    | csrrwi _ _ _ => dsimp only; split <;> exact mkOutcome_vaultQuiet rfl rfl rfl rfl
    | csrrsi _ _ _ => dsimp only; split <;> exact mkOutcome_vaultQuiet rfl rfl rfl rfl
    | csrrci _ _ _ => dsimp only; split <;> exact mkOutcome_vaultQuiet rfl rfl rfl rfl
    | wfi => dsimp only; split <;> exact mkOutcome_vaultQuiet rfl rfl rfl rfl
    | mret => dsimp only; split <;> exact mkOutcome_vaultQuiet rfl rfl rfl rfl
    | _ => exact mkOutcome_vaultQuiet rfl rfl rfl rfl
  · exact mkOutcome_vaultQuiet rfl rfl rfl rfl

/-- **Headline Theorem 1 (`rtl_vault_ce_low_in_umode`)**:
    On EVERY synchronous hardware clock cycle (`fetch`, `decode`, `exec`, or `wb`) where the CPU
    is in U-mode (`privMode = PRIV_U`), physical Vault wires `vaultCe`, `vaultWe`, and
    `vaultZeroize` are strictly `false` and `vaultRdataBus = 0#64`. -/
theorem rtl_vault_ce_low_in_umode (s : SocState) (hU : s.arch.privMode = PRIV_U) :
    (rtlStep s).lastSignals.vaultCe = false ∧
    (rtlStep s).lastSignals.vaultWe = false ∧
    (rtlStep s).lastSignals.vaultRdataBus = 0#64 ∧
    (rtlStep s).lastSignals.vaultZeroize = false := by
  unfold rtlStep
  by_cases hH : (s.arch.halted || s.arch.trapped) = true
  · simp [hH]
  · simp only [hH, Bool.false_eq_true, ↓reduceIte]
    cases s.phase
    · simp [hU, hwVaultCe_umode, hwVaultRdataBus]
    · exact ⟨rfl, rfl, rfl, rfl⟩
    · exact execDatapath_umode_vault s hU
    · exact ⟨rfl, rfl, rfl, rfl⟩

/-! ### Section 2: Instruction-Level Golden ISA Refinement (`rtlRun 4` = `stepSecure`) -/

def isStandardRv64Step (s : SocState) : Prop :=
  (s.arch.privMode = PRIV_M ∨ ∀ a, inVault a = true → pmpAllow s.arch a PMP_R = false) ∧
  (∀ a, inSocMmio a = true → s.arch.privMode = PRIV_M →
    match decode (readU32 s.arch.mem s.arch.pc) with
    | .ld _ rs1 imm12 => readRegSecure s.arch rs1 + imm12.signExtend 64 ≠ a
    | .sd rs1 _ imm12 => readRegSecure s.arch rs1 + imm12.signExtend 64 ≠ a
    | _ => True) ∧
  (match decode (readU32 s.arch.mem s.arch.pc) with
   | .csrrw _ _ csr | .csrrs _ _ csr | .csrrc _ _ csr
   | .csrrwi _ _ csr | .csrrsi _ _ csr | .csrrci _ _ csr =>
     isSocTelemetryCsr csr = false
   | _ => True)

private theorem readSocCsr_std (st1 : SecureState) (e t : Nat) (csr : BitVec 12)
    (h : isSocTelemetryCsr csr = false) :
    readSocCsr st1 e t csr = readCsrSecure st1 csr := by
  unfold isSocTelemetryCsr at h
  simp only [Bool.or_eq_false_iff] at h
  unfold readSocCsr
  simp [h.1, h.2]

private theorem rtlRun_4_fetch (s : SocState) (hPhase : s.phase = .fetch)
    (hH : (s.arch.halted || s.arch.trapped) = false) :
    let ok := pmpAllowRange s.arch s.arch.pc 4 PMP_X && inDramRange s.arch.pc 4
    let word := if ok then readU32 s.arch.mem s.arch.pc else 0#32
    let sExec : SocState :=
      { s with
          phase := .exec
          clkCount := s.clkCount + 1 + 1
          ir := word
          fetchFault := !ok
          decOp := decode word
          lastSignals := { phase := .decode, pc := s.arch.pc, privMode := s.arch.privMode,
                           pmpLockBits := pmpLockWireVec s.arch.pmpcfg0 } }
    (rtlRun 4 s).arch = (execDatapath sExec).nextArch ∧ (rtlRun 4 s).phase = .fetch := by
  have h1 : rtlStep s =
      { s with
          phase := .decode
          clkCount := s.clkCount + 1
          ir := if pmpAllowRange s.arch s.arch.pc 4 PMP_X && inDramRange s.arch.pc 4
                then readU32 s.arch.mem s.arch.pc else 0#32
          fetchFault := !(pmpAllowRange s.arch s.arch.pc 4 PMP_X && inDramRange s.arch.pc 4)
          lastSignals :=
            let ok := pmpAllowRange s.arch s.arch.pc 4 PMP_X && inDramRange s.arch.pc 4
            let vce := hwVaultCe s.arch.privMode s.arch.pc ok
            let word := if ok then readU32 s.arch.mem s.arch.pc else 0#32
            { phase := .fetch, pc := s.arch.pc, privMode := s.arch.privMode,
              pmpLockBits := pmpLockWireVec s.arch.pmpcfg0,
              vaultCe := vce, vaultWe := false, vaultRdataBus := hwVaultRdataBus vce (word.zeroExtend 64) } } := by
    unfold rtlStep; simp only [hH, Bool.false_eq_true, ↓reduceIte, hPhase]
  change (rtlStep (rtlStep (rtlStep (rtlStep s)))).arch = _ ∧ (rtlStep (rtlStep (rtlStep (rtlStep s)))).phase = .fetch
  rw [h1]
  have h2 : ∀ st : SocState, (st.arch.halted || st.arch.trapped) = false → st.phase = .decode →
      let se : SocState :=
        { st with
            phase := .exec
            clkCount := st.clkCount + 1
            decOp := decode st.ir
            lastSignals := { phase := .decode, pc := st.arch.pc, privMode := st.arch.privMode,
                             pmpLockBits := pmpLockWireVec st.arch.pmpcfg0 } }
      (rtlStep (rtlStep (rtlStep st))).arch = (execDatapath se).nextArch ∧
      (rtlStep (rtlStep (rtlStep st))).phase = .fetch := by
    intro st hHst hPst
    let se : SocState :=
      { st with
          phase := .exec
          clkCount := st.clkCount + 1
          decOp := decode st.ir
          lastSignals := { phase := .decode, pc := st.arch.pc, privMode := st.arch.privMode,
                           pmpLockBits := pmpLockWireVec st.arch.pmpcfg0 } }
    have hD : rtlStep st = se := by
      unfold rtlStep; simp only [se, hHst, Bool.false_eq_true, ↓reduceIte, hPst]
    have hE : rtlStep se =
        let o := execDatapath se
        { se with
            phase := .wb
            clkCount := se.clkCount + 1
            pendingArch := o.nextArch
            pendingMacK1 := o.nextMacK1
            pendingMacK2 := o.nextMacK2
            pendingMacMsg := o.nextMacMsg
            pendingMacExp := o.nextMacExp
            pendingErasures := o.erasureDelta
            pendingToggles := o.toggleDelta
            pendingUartV := o.uartTxValid
            pendingUartB := o.uartTxByte
            lastSignals :=
              { phase := .exec
                pc := se.arch.pc
                privMode := se.arch.privMode
                pmpLockBits := pmpLockWireVec se.arch.pmpcfg0
                vaultCe := o.vaultCe
                vaultWe := o.vaultWe
                vaultRdataBus := o.vaultRdata
                vaultZeroize := o.vaultZeroize
                mac61Active := o.mac61Active
                uartTxValid := o.uartTxValid
                uartTxByte := o.uartTxByte
                erasureDelta := o.erasureDelta
                toggleDelta := o.toggleDelta } } := by
      unfold rtlStep; simp only [se, hHst, Bool.false_eq_true, ↓reduceIte]
    change (rtlStep (rtlStep (rtlStep st))).arch = (execDatapath se).nextArch ∧
           (rtlStep (rtlStep (rtlStep st))).phase = .fetch
    rw [hD, hE]
    dsimp only
    unfold rtlStep
    simp only [se, hHst, Bool.false_eq_true, ↓reduceIte]
    exact ⟨trivial, trivial⟩
  exact h2 _ hH rfl

private theorem rtlRun_halted_noop (k : Nat) (s : SocState) (hH : (s.arch.halted || s.arch.trapped) = true) :
    (rtlRun k s).arch = s.arch ∧ (rtlRun k s).phase = s.phase := by
  induction k generalizing s with
  | zero => exact ⟨rfl, rfl⟩
  | succ j ih =>
    have hStep : rtlStep s =
        { s with
            clkCount := s.clkCount + 1
            lastSignals := { phase := s.phase, pc := s.arch.pc, privMode := s.arch.privMode,
                             pmpLockBits := pmpLockWireVec s.arch.pmpcfg0 } } := by
      unfold rtlStep; simp [hH]
    show (rtlRun j (rtlStep s)).arch = s.arch ∧ (rtlRun j (rtlStep s)).phase = s.phase
    rw [hStep]
    exact ih _ hH

/-- **Headline Theorem 2 (`rtl_inst_refines_stepSecure`)**:
    Starting in `.fetch` phase, executing 4 hardware clock cycles (`rtlRun 4 s`) retires
    exactly one instruction whose architectural projection `(rtlRun 4 s).arch` is bit-for-bit
    identical to `LeanOS.Rv64.stepSecure s.arch`, returning cleanly to `.fetch` phase. -/
theorem rtl_inst_refines_stepSecure (s : SocState)
    (hPhase : s.phase = .fetch) (hStd : isStandardRv64Step s) :
    (rtlRun 4 s).arch = stepSecure s.arch ∧ (rtlRun 4 s).phase = .fetch := by
  rcases hStd with ⟨hVaultGate, hNoMmio, hNoCsr⟩
  by_cases hH : (s.arch.halted || s.arch.trapped) = true
  · have hr := rtlRun_halted_noop 4 s hH
    rw [hr.1, hr.2, hPhase]; unfold stepSecure; simp [hH]
  · have hHf : (s.arch.halted || s.arch.trapped) = false := Bool.eq_false_iff.mpr hH
    have h4 := rtlRun_4_fetch s hPhase hHf
    dsimp only at h4
    refine ⟨h4.1.trans ?_, h4.2⟩
    by_cases hOk : (pmpAllowRange s.arch s.arch.pc 4 PMP_X && inDramRange s.arch.pc 4) = true
    · simp only [hOk, ↓reduceIte, Bool.not_true]
      unfold stepSecure execDatapath
      simp only [hHf, Bool.false_eq_true, ↓reduceIte, hOk, Bool.not_true]
      generalize hDec : decode (readU32 s.arch.mem s.arch.pc) = op
      rw [hDec] at hNoMmio hNoCsr
      cases op with
      | lb _ rs1 imm12 =>
        dsimp only
        cases loadByteSecure { s.arch with mcycle := s.arch.mcycle + 1 } (readRegSecure { s.arch with mcycle := s.arch.mcycle + 1 } rs1 + imm12.signExtend 64) <;> rfl
      | lbu _ rs1 imm12 =>
        dsimp only
        cases loadByteSecure { s.arch with mcycle := s.arch.mcycle + 1 } (readRegSecure { s.arch with mcycle := s.arch.mcycle + 1 } rs1 + imm12.signExtend 64) <;> rfl
      | lh _ _ _ => dsimp only; split <;> rfl
      | lhu _ _ _ => dsimp only; split <;> rfl
      | lw _ _ _ => dsimp only; split <;> rfl
      | lwu _ _ _ => dsimp only; split <;> rfl
      | ld rd rs1 imm12 =>
        dsimp only
        have hAddrEq : readRegSecure { s.arch with mcycle := s.arch.mcycle + 1 } rs1 = readRegSecure s.arch rs1 := rfl
        rw [hAddrEq]
        generalize hAddrDef : readRegSecure s.arch rs1 + imm12.signExtend 64 = addr
        unfold hwLoad64
        dsimp only
        have hPmpEq : pmpAllowRange { s.arch with mcycle := s.arch.mcycle + 1 } addr 8 PMP_R =
                      pmpAllowRange s.arch addr 8 PMP_R := rfl
        rw [hPmpEq]
        by_cases hAllow : pmpAllowRange s.arch addr 8 PMP_R = true
        · simp only [hAllow, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.true_and]
          have hMmioFalse : (s.arch.privMode == PRIV_M && inSocMmio addr) = false := by
            cases hM : (s.arch.privMode == PRIV_M)
            · rfl
            · cases hIn : inSocMmio addr
              · rfl
              · exfalso; exact hNoMmio addr hIn (beq_iff_eq.mp hM) hAddrDef
          simp only [hMmioFalse, Bool.false_eq_true, ↓reduceIte]
          by_cases hDram : inDramRange addr 8 = true
          · simp only [hDram, ↓reduceIte]
            by_cases hV : inVault addr = true
            · simp only [hV, ↓reduceIte]
              rcases hVaultGate with hPM | hDenyV
              · simp [hwVaultCe, hPM, hV, hwVaultRdataBus, mkOutcome]
              · exfalso; have hD := hDenyV addr hV; simp [pmpAllowRange, hD] at hAllow
            · simp [hV, mkOutcome]
          · simp [hDram, mkOutcome]
        · have hAllowF : pmpAllowRange s.arch addr 8 PMP_R = false := Bool.eq_false_iff.mpr hAllow
          simp [hAllowF, mkOutcome]
      | sb rs1 rs2 imm12 =>
        dsimp only
        cases storeByteSecure { s.arch with mcycle := s.arch.mcycle + 1 }
          (readRegSecure { s.arch with mcycle := s.arch.mcycle + 1 } rs1 + imm12.signExtend 64)
          ((readRegSecure { s.arch with mcycle := s.arch.mcycle + 1 } rs2).extractLsb' 0 8) <;> rfl
      | sh _ _ _ => dsimp only; split <;> rfl
      | sw _ _ _ => dsimp only; split <;> rfl
      | sd rs1 rs2 imm12 =>
        dsimp only
        have hAddrEq : readRegSecure { s.arch with mcycle := s.arch.mcycle + 1 } rs1 = readRegSecure s.arch rs1 := rfl
        rw [hAddrEq]
        generalize hAddrDef : readRegSecure s.arch rs1 + imm12.signExtend 64 = addr
        have hPmpEq : pmpAllowRange { s.arch with mcycle := s.arch.mcycle + 1 } addr 8 PMP_W =
                      pmpAllowRange s.arch addr 8 PMP_W := rfl
        rw [hPmpEq]
        by_cases hAllow : pmpAllowRange s.arch addr 8 PMP_W = true
        · simp only [hAllow, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.true_and]
          have hMmioFalse : (s.arch.privMode == PRIV_M && inSocMmio addr) = false := by
            cases hM : (s.arch.privMode == PRIV_M)
            · rfl
            · cases hIn : inSocMmio addr
              · rfl
              · exfalso; exact hNoMmio addr hIn (beq_iff_eq.mp hM) hAddrDef
          have hZeroFalse : (s.arch.privMode == PRIV_M && (addr == VAULT_ZEROIZE_ADDR)) = false := by
            cases hM : (s.arch.privMode == PRIV_M)
            · rfl
            · cases hZ : (addr == VAULT_ZEROIZE_ADDR)
              · rfl
              · exfalso
                have hEqZ : addr = VAULT_ZEROIZE_ADDR := beq_iff_eq.mp hZ
                have hInZ : inSocMmio addr = true := by rw [hEqZ]; decide
                exact hNoMmio addr hInZ (beq_iff_eq.mp hM) hAddrDef
          simp only [hZeroFalse, hMmioFalse, Bool.false_eq_true, ↓reduceIte]
          by_cases hDram : inDramRange addr 8 = true <;> simp [hDram, mkOutcome]
        · have hAllowF : pmpAllowRange s.arch addr 8 PMP_W = false := Bool.eq_false_iff.mpr hAllow
          simp [hAllowF, mkOutcome]
      | csrrw _ _ csr => dsimp only; split <;> simp [mkOutcome, readSocCsr_std _ _ _ csr hNoCsr]
      | csrrs _ _ csr => dsimp only; split <;> simp [mkOutcome, readSocCsr_std _ _ _ csr hNoCsr]
      | csrrc _ _ csr => dsimp only; split <;> simp [mkOutcome, readSocCsr_std _ _ _ csr hNoCsr]
      | csrrwi _ _ csr => dsimp only; split <;> simp [mkOutcome, readSocCsr_std _ _ _ csr hNoCsr]
      | csrrsi _ _ csr => dsimp only; split <;> simp [mkOutcome, readSocCsr_std _ _ _ csr hNoCsr]
      | csrrci _ _ csr => dsimp only; split <;> simp [mkOutcome, readSocCsr_std _ _ _ csr hNoCsr]
      | wfi => dsimp only; split <;> rfl
      | mret => dsimp only; split <;> rfl
      | _ => rfl
    · have hOkF : (pmpAllowRange s.arch s.arch.pc 4 PMP_X && inDramRange s.arch.pc 4) = false :=
        Bool.eq_false_iff.mpr hOk
      simp only [hOkF, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
      unfold execDatapath stepSecure
      simp [hHf, hOkF, mkOutcome]

/-- **Headline Theorem 3 (`rtl_umode_inst_refines_stepSecure`)**:
    Under Stage-1 hardware-locked PMP, ANY arbitrary untrusted U-mode instruction (zero
    side-conditions on opcodes, CSRs, or addresses!) retires over 4 hardware clock cycles
    identically to `LeanOS.Rv64.stepSecure`. -/
theorem rtl_umode_inst_refines_stepSecure (s : SocState)
    (hPhase : s.phase = .fetch) (hPmp : stage1PmpActive s.arch) (hU : s.arch.privMode = PRIV_U) :
    (rtlRun 4 s).arch = stepSecure s.arch ∧ (rtlRun 4 s).phase = .fetch := by
  by_cases hH : (s.arch.halted || s.arch.trapped) = true
  · have hr := rtlRun_halted_noop 4 s hH
    rw [hr.1, hr.2, hPhase]; unfold stepSecure; simp [hH]
  · have hHf : (s.arch.halted || s.arch.trapped) = false := Bool.eq_false_iff.mpr hH
    have h4 := rtlRun_4_fetch s hPhase hHf
    dsimp only at h4
    refine ⟨h4.1.trans ?_, h4.2⟩
    by_cases hOk : (pmpAllowRange s.arch s.arch.pc 4 PMP_X && inDramRange s.arch.pc 4) = true
    · simp only [hOk, ↓reduceIte, Bool.not_true]
      unfold stepSecure execDatapath
      simp only [hHf, Bool.false_eq_true, ↓reduceIte, hOk, Bool.not_true]
      have hCsrMin : ∀ csr, isSocTelemetryCsr csr = true → csrMinPriv csr = PRIV_M := by
        intro csr hT; unfold isSocTelemetryCsr at hT
        simp only [Bool.or_eq_true, beq_iff_eq] at hT
        rcases hT with rfl | rfl <;> decide
      have hLtU : (PRIV_U < PRIV_M) = true := by decide
      cases decode (readU32 s.arch.mem s.arch.pc) with
      | lb _ rs1 imm12 =>
        dsimp only
        cases loadByteSecure { s.arch with mcycle := s.arch.mcycle + 1 } (readRegSecure { s.arch with mcycle := s.arch.mcycle + 1 } rs1 + imm12.signExtend 64) <;> rfl
      | lbu _ rs1 imm12 =>
        dsimp only
        cases loadByteSecure { s.arch with mcycle := s.arch.mcycle + 1 } (readRegSecure { s.arch with mcycle := s.arch.mcycle + 1 } rs1 + imm12.signExtend 64) <;> rfl
      | lh _ _ _ => dsimp only; split <;> rfl
      | lhu _ _ _ => dsimp only; split <;> rfl
      | lw _ _ _ => dsimp only; split <;> rfl
      | lwu _ _ _ => dsimp only; split <;> rfl
      | ld rd rs1 imm12 =>
        dsimp only
        generalize readRegSecure { s.arch with mcycle := s.arch.mcycle + 1 } rs1 + imm12.signExtend 64 = addr
        unfold hwLoad64
        dsimp only
        have hPrivF : (s.arch.privMode == PRIV_M) = false := by rw [hU]; decide
        have hPmpEq : pmpAllowRange { s.arch with mcycle := s.arch.mcycle + 1 } addr 8 PMP_R =
                      pmpAllowRange s.arch addr 8 PMP_R := rfl
        rw [hPmpEq]
        by_cases hAllow : pmpAllowRange s.arch addr 8 PMP_R = true
        · simp only [hAllow, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.true_and,
                     hPrivF, Bool.false_and]
          by_cases hDram : inDramRange addr 8 = true
          · simp only [hDram, ↓reduceIte]
            have hPmp0 : pmpAllow s.arch addr PMP_R = true := by
              simp only [pmpAllowRange, Bool.and_eq_true] at hAllow
              exact hAllow.1.1.1.1.1.1.1
            rw [pmpAllow_stage1_umode_read s.arch addr hPmp hU] at hPmp0
            have hNotV : inVault addr = false := inUCode_or_inUData_not_inVault addr hPmp0
            simp [hNotV, mkOutcome]
          · simp [hDram, mkOutcome]
        · have hAllowF : pmpAllowRange s.arch addr 8 PMP_R = false := Bool.eq_false_iff.mpr hAllow
          simp [hAllowF, mkOutcome]
      | sb rs1 rs2 imm12 =>
        dsimp only
        cases storeByteSecure { s.arch with mcycle := s.arch.mcycle + 1 }
          (readRegSecure { s.arch with mcycle := s.arch.mcycle + 1 } rs1 + imm12.signExtend 64)
          ((readRegSecure { s.arch with mcycle := s.arch.mcycle + 1 } rs2).extractLsb' 0 8) <;> rfl
      | sh _ _ _ => dsimp only; split <;> rfl
      | sw _ _ _ => dsimp only; split <;> rfl
      | sd rs1 rs2 imm12 =>
        dsimp only
        have hPrivF : (s.arch.privMode == PRIV_M) = false := by rw [hU]; decide
        simp only [hPrivF, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        by_cases hAllow : pmpAllowRange { s.arch with mcycle := s.arch.mcycle + 1 }
            (readRegSecure { s.arch with mcycle := s.arch.mcycle + 1 } rs1 + imm12.signExtend 64) 8 PMP_W = true
        · simp only [hAllow, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.true_and]
          by_cases hD : inDramRange (readRegSecure { s.arch with mcycle := s.arch.mcycle + 1 } rs1 + imm12.signExtend 64) 8 = true <;>
            simp [hD, mkOutcome]
        · simp [hAllow, mkOutcome]
      | csrrw _ _ csr =>
        dsimp only
        by_cases hT : isSocTelemetryCsr csr = true
        · simp [hU, hCsrMin csr hT, hLtU, mkOutcome]
        · split <;> simp [mkOutcome, readSocCsr_std _ _ _ csr (Bool.eq_false_iff.mpr hT)]
      | csrrs _ _ csr =>
        dsimp only
        by_cases hT : isSocTelemetryCsr csr = true
        · simp [hU, hCsrMin csr hT, hLtU, mkOutcome]
        · split <;> simp [mkOutcome, readSocCsr_std _ _ _ csr (Bool.eq_false_iff.mpr hT)]
      | csrrc _ _ csr =>
        dsimp only
        by_cases hT : isSocTelemetryCsr csr = true
        · simp [hU, hCsrMin csr hT, hLtU, mkOutcome]
        · split <;> simp [mkOutcome, readSocCsr_std _ _ _ csr (Bool.eq_false_iff.mpr hT)]
      | csrrwi _ _ csr =>
        dsimp only
        by_cases hT : isSocTelemetryCsr csr = true
        · simp [hU, hCsrMin csr hT, hLtU, mkOutcome]
        · split <;> simp [mkOutcome, readSocCsr_std _ _ _ csr (Bool.eq_false_iff.mpr hT)]
      | csrrsi _ _ csr =>
        dsimp only
        by_cases hT : isSocTelemetryCsr csr = true
        · simp [hU, hCsrMin csr hT, hLtU, mkOutcome]
        · split <;> simp [mkOutcome, readSocCsr_std _ _ _ csr (Bool.eq_false_iff.mpr hT)]
      | csrrci _ _ csr =>
        dsimp only
        by_cases hT : isSocTelemetryCsr csr = true
        · simp [hU, hCsrMin csr hT, hLtU, mkOutcome]
        · split <;> simp [mkOutcome, readSocCsr_std _ _ _ csr (Bool.eq_false_iff.mpr hT)]
      | wfi => dsimp only; split <;> rfl
      | mret => dsimp only; split <;> rfl
      | _ => rfl
    · have hOkF : (pmpAllowRange s.arch s.arch.pc 4 PMP_X && inDramRange s.arch.pc 4) = false :=
        Bool.eq_false_iff.mpr hOk
      simp only [hOkF, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
      unfold execDatapath stepSecure
      simp [hHf, hOkF, mkOutcome]

private theorem rtlStep_non_wb_arch (st : SocState) (h : st.phase ≠ .wb) :
    (rtlStep st).arch = st.arch := by
  unfold rtlStep
  by_cases hH : (st.arch.halted || st.arch.trapped) = true
  · simp [hH]
  · simp only [hH, Bool.false_eq_true, ↓reduceIte]
    cases hp : st.phase
    · rfl
    · rfl
    · rfl
    · exact absurd hp h

private theorem rtlStep_phase_fetch (st : SocState) (hH : (st.arch.halted || st.arch.trapped) = false)
    (hp : st.phase = .fetch) : (rtlStep st).phase = .decode := by
  unfold rtlStep; simp [hH, hp]

private theorem rtlStep_phase_decode (st : SocState) (hH : (st.arch.halted || st.arch.trapped) = false)
    (hp : st.phase = .decode) : (rtlStep st).phase = .exec := by
  unfold rtlStep; simp [hH, hp]

/-- Helper: `rtlRunUmode 4 s` matches `stepWhileUmode s.arch` from `.fetch` under Stage-1 PMP. -/
theorem rtl_umode_4cycles_refines_stepWhileUmode (s : SocState)
    (hPhase : s.phase = .fetch) (hPmp : stage1PmpActive s.arch) :
    (rtlRunUmode 4 s).arch = stepWhileUmode s.arch ∧ (rtlRunUmode 4 s).phase = .fetch := by
  unfold stepWhileUmode
  by_cases hU : s.arch.privMode = PRIV_U
  · have hEqU : (s.arch.privMode == PRIV_U) = true := beq_iff_eq.mpr hU
    have hStepU : ∀ st : SocState, st.arch.privMode = PRIV_U → rtlStepWhileUmode st = rtlStep st := by
      intro st hs; unfold rtlStepWhileUmode; simp [hs]
    have h4 : rtlRunUmode 4 s = rtlRun 4 s := by
      change rtlStepWhileUmode (rtlStepWhileUmode (rtlStepWhileUmode (rtlStepWhileUmode s))) =
             rtlStep (rtlStep (rtlStep (rtlStep s)))
      rw [hStepU s hU]
      have hA1 : (rtlStep s).arch = s.arch := rtlStep_non_wb_arch s (by rw [hPhase]; intro h; cases h)
      rw [hStepU (rtlStep s) (by rw [hA1]; exact hU)]
      have hA2 : (rtlStep (rtlStep s)).arch = s.arch := by
        by_cases hH : (s.arch.halted || s.arch.trapped) = true
        · exact (rtlRun_halted_noop 2 s hH).1
        · have hP1 : (rtlStep s).phase = .decode := rtlStep_phase_fetch s (Bool.eq_false_iff.mpr hH) hPhase
          exact (rtlStep_non_wb_arch (rtlStep s) (by rw [hP1]; intro h; cases h)).trans hA1
      rw [hStepU (rtlStep (rtlStep s)) (by rw [hA2]; exact hU)]
      have hA3 : (rtlStep (rtlStep (rtlStep s))).arch = s.arch := by
        by_cases hH : (s.arch.halted || s.arch.trapped) = true
        · exact (rtlRun_halted_noop 3 s hH).1
        · have hHf : (s.arch.halted || s.arch.trapped) = false := Bool.eq_false_iff.mpr hH
          have hP1 : (rtlStep s).phase = .decode := rtlStep_phase_fetch s hHf hPhase
          have hH1 : ((rtlStep s).arch.halted || (rtlStep s).arch.trapped) = false := by rw [hA1]; exact hHf
          have hP2 : (rtlStep (rtlStep s)).phase = .exec := rtlStep_phase_decode (rtlStep s) hH1 hP1
          exact (rtlStep_non_wb_arch (rtlStep (rtlStep s)) (by rw [hP2]; intro h; cases h)).trans hA2
      rw [hStepU (rtlStep (rtlStep (rtlStep s))) (by rw [hA3]; exact hU)]
    rw [h4, hEqU]
    simp only [↓reduceIte]
    exact rtl_umode_inst_refines_stepSecure s hPhase hPmp hU
  · have hNeqU : (s.arch.privMode == PRIV_U) = false := beq_false_of_ne hU
    simp [rtlRunUmode, rtlStepWhileUmode, hNeqU, hPhase]

/-- **Headline Theorem 4 (`rtl_n_umode_insts_refines_runUmode`)**:
    Universal induction over ANY `n : Nat` instructions (`4 * n` clock cycles): arbitrary
    untrusted U-mode binaries execute on the 4-phase RTL machine identically to `runUmode n`. -/
theorem rtl_n_umode_insts_refines_runUmode (n : Nat) (s : SocState)
    (hPhase : s.phase = .fetch) (hPmp : stage1PmpActive s.arch) :
    (rtlRunUmode (4 * n) s).arch = runUmode n s.arch ∧ (rtlRunUmode (4 * n) s).phase = .fetch := by
  induction n generalizing s with
  | zero => simp [rtlRunUmode, runUmode, hPhase]
  | succ k ih =>
    have hSplit : 4 * (k + 1) = 4 + 4 * k := by omega
    have hAdd : ∀ a b st, rtlRunUmode (a + b) st = rtlRunUmode b (rtlRunUmode a st) := by
      intro a
      induction a with
      | zero => intro b st; simp [rtlRunUmode]
      | succ j ihj =>
        intro b st
        have : j + 1 + b = (j + b) + 1 := by omega
        rw [this]
        exact ihj b (rtlStepWhileUmode st)
    rw [hSplit, hAdd 4 (4 * k) s]
    have hStep := rtl_umode_4cycles_refines_stepWhileUmode s hPhase hPmp
    have hPmpNext : stage1PmpActive (rtlRunUmode 4 s).arch := by
      rw [hStep.1]
      exact stepWhileUmode_preserves_stage1Pmp s.arch hPmp
    have hRest := ih (rtlRunUmode 4 s) hStep.2 hPmpNext
    rw [hStep.1] at hRest
    exact hRest

/-! ### Section 3: Multi-Cycle Hardware PMP Lock Latch Immutability -/

def PmpLockInv (idx : Fin 4) (cfg : BitVec 8) (addr : BitVec 64) (s : SocState) : Prop :=
  pmpEntryLocked s.arch.pmpcfg0 idx = true ∧
  pmpCfgByte s.arch.pmpcfg0 idx = cfg ∧
  pmpAddrAt s.arch idx = addr ∧
  (s.phase = .wb →
    pmpEntryLocked s.pendingArch.pmpcfg0 idx = true ∧
    pmpCfgByte s.pendingArch.pmpcfg0 idx = cfg ∧
    pmpAddrAt s.pendingArch idx = addr)

private theorem trapSecure_preserves_pmp (st : SecureState) (c tv : BitVec 64) (idx : Fin 4) :
    pmpCfgByte (trapSecure st c tv).pmpcfg0 idx = pmpCfgByte st.pmpcfg0 idx ∧
    pmpAddrAt (trapSecure st c tv) idx = pmpAddrAt st idx := by
  unfold trapSecure; split <;> exact ⟨rfl, rfl⟩

private theorem storeByteSecure_preserves_pmp (st : SecureState) (pa : BitVec 64) (b : BitVec 8)
    (st2 : SecureState) (h : storeByteSecure st pa b = some st2) (idx : Fin 4) :
    pmpCfgByte st2.pmpcfg0 idx = pmpCfgByte st.pmpcfg0 idx ∧
    pmpAddrAt st2 idx = pmpAddrAt st idx := by
  unfold storeByteSecure at h
  split at h
  · cases h
  · split at h
    · cases h; exact ⟨rfl, rfl⟩
    · split at h
      · cases h; exact ⟨rfl, rfl⟩
      · split at h
        · cases h; exact ⟨rfl, rfl⟩
        · cases h

private theorem writeRegSecure_preserves_pmp (st : SecureState) (rd : BitVec 5) (v : BitVec 64) (idx : Fin 4) :
    pmpCfgByte (writeRegSecure st rd v).pmpcfg0 idx = pmpCfgByte st.pmpcfg0 idx ∧
    pmpAddrAt (writeRegSecure st rd v) idx = pmpAddrAt st idx := by
  unfold writeRegSecure; split <;> exact ⟨rfl, rfl⟩

private theorem writeRegSecure_preserves_stage1Pmp (st : SecureState) (rd : BitVec 5) (v : BitVec 64)
    (h : stage1PmpActive st) : stage1PmpActive (writeRegSecure st rd v) := by
  unfold writeRegSecure; split <;> exact h

private def OutcomePreservesLock (s : SocState) (idx : Fin 4) (o : ExecOutcome) : Prop :=
  pmpCfgByte o.nextArch.pmpcfg0 idx = pmpCfgByte s.arch.pmpcfg0 idx ∧
  pmpAddrAt o.nextArch idx = pmpAddrAt s.arch idx

private theorem writeCsrAfterReg_preserves_locked (st : SecureState) (rd : BitVec 5) (old : BitVec 64)
    (csr : BitVec 12) (v : BitVec 64) (idx : Fin 4) (hL : pmpEntryLocked st.pmpcfg0 idx = true) :
    pmpCfgByte (writeCsrSecure (writeRegSecure st rd old) csr v).pmpcfg0 idx = pmpCfgByte st.pmpcfg0 idx ∧
    pmpAddrAt (writeCsrSecure (writeRegSecure st rd old) csr v) idx = pmpAddrAt st idx := by
  have hR := writeRegSecure_preserves_pmp st rd old idx
  have hL2 : pmpEntryLocked (writeRegSecure st rd old).pmpcfg0 idx = true := by
    unfold pmpEntryLocked; rw [hR.1]; exact hL
  have hW := writeCsrSecure_preserves_locked (writeRegSecure st rd old) csr v idx hL2
  exact ⟨hW.1.trans hR.1, hW.2.trans hR.2⟩

private theorem execDatapath_preserves_locked (s : SocState) (idx : Fin 4)
    (hL : pmpEntryLocked s.arch.pmpcfg0 idx = true) :
    pmpCfgByte (execDatapath s).nextArch.pmpcfg0 idx = pmpCfgByte s.arch.pmpcfg0 idx ∧
    pmpAddrAt (execDatapath s).nextArch idx = pmpAddrAt s.arch idx := by
  change OutcomePreservesLock s idx (execDatapath s)
  unfold execDatapath
  dsimp only
  cases s.fetchFault
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases s.decOp with
    | beq _ _ _ => exact ⟨rfl, rfl⟩
    | bne _ _ _ => exact ⟨rfl, rfl⟩
    | blt _ _ _ => exact ⟨rfl, rfl⟩
    | bge _ _ _ => exact ⟨rfl, rfl⟩
    | bltu _ _ _ => exact ⟨rfl, rfl⟩
    | bgeu _ _ _ => exact ⟨rfl, rfl⟩
    | lb _ _ _ => dsimp only; split; exact writeRegSecure_preserves_pmp _ _ _ idx; exact trapSecure_preserves_pmp _ _ _ idx
    | lbu _ _ _ => dsimp only; split; exact writeRegSecure_preserves_pmp _ _ _ idx; exact trapSecure_preserves_pmp _ _ _ idx
    | lh _ _ _ => dsimp only; split; exact writeRegSecure_preserves_pmp _ _ _ idx; exact trapSecure_preserves_pmp _ _ _ idx
    | lhu _ _ _ => dsimp only; split; exact writeRegSecure_preserves_pmp _ _ _ idx; exact trapSecure_preserves_pmp _ _ _ idx
    | lw _ _ _ => dsimp only; split; exact writeRegSecure_preserves_pmp _ _ _ idx; exact trapSecure_preserves_pmp _ _ _ idx
    | lwu _ _ _ => dsimp only; split; exact writeRegSecure_preserves_pmp _ _ _ idx; exact trapSecure_preserves_pmp _ _ _ idx
    | ld _ _ _ => dsimp only; split; exact writeRegSecure_preserves_pmp _ _ _ idx; exact trapSecure_preserves_pmp _ _ _ idx
    | sb _ _ _ =>
      dsimp only; split
      · rename_i st2 hEq; exact storeByteSecure_preserves_pmp _ _ _ st2 hEq idx
      · exact trapSecure_preserves_pmp _ _ _ idx
    | sh _ _ _ => dsimp only; split; exact ⟨rfl, rfl⟩; exact trapSecure_preserves_pmp _ _ _ idx
    | sw _ _ _ => dsimp only; split; exact ⟨rfl, rfl⟩; exact trapSecure_preserves_pmp _ _ _ idx
    | sd _ _ _ =>
      dsimp only; split
      · exact trapSecure_preserves_pmp _ _ _ idx
      · split
        · exact ⟨rfl, rfl⟩
        · split
          · exact ⟨rfl, rfl⟩
          · split; exact ⟨rfl, rfl⟩; exact trapSecure_preserves_pmp _ _ _ idx
    | csrrw _ _ _ => dsimp only; split; exact trapSecure_preserves_pmp _ _ _ idx; exact writeCsrAfterReg_preserves_locked _ _ _ _ _ idx hL
    | csrrwi _ _ _ => dsimp only; split; exact trapSecure_preserves_pmp _ _ _ idx; exact writeCsrAfterReg_preserves_locked _ _ _ _ _ idx hL
    | csrrs _ _ _ => dsimp only; split; exact trapSecure_preserves_pmp _ _ _ idx; split; exact writeCsrAfterReg_preserves_locked _ _ _ _ _ idx hL; exact writeRegSecure_preserves_pmp _ _ _ idx
    | csrrc _ _ _ => dsimp only; split; exact trapSecure_preserves_pmp _ _ _ idx; split; exact writeCsrAfterReg_preserves_locked _ _ _ _ _ idx hL; exact writeRegSecure_preserves_pmp _ _ _ idx
    | csrrsi _ _ _ => dsimp only; split; exact trapSecure_preserves_pmp _ _ _ idx; split; exact writeCsrAfterReg_preserves_locked _ _ _ _ _ idx hL; exact writeRegSecure_preserves_pmp _ _ _ idx
    | csrrci _ _ _ => dsimp only; split; exact trapSecure_preserves_pmp _ _ _ idx; split; exact writeCsrAfterReg_preserves_locked _ _ _ _ _ idx hL; exact writeRegSecure_preserves_pmp _ _ _ idx
    | ecall => dsimp only; exact trapSecure_preserves_pmp _ _ _ idx
    | wfi => dsimp only; split; exact trapSecure_preserves_pmp _ _ _ idx; exact ⟨rfl, rfl⟩
    | mret => dsimp only; split; exact trapSecure_preserves_pmp _ _ _ idx; exact ⟨rfl, rfl⟩
    | illegal _ => dsimp only; exact trapSecure_preserves_pmp _ _ _ idx
    | _ => exact writeRegSecure_preserves_pmp _ _ _ idx
  · exact trapSecure_preserves_pmp _ _ _ idx

private theorem rtlStep_preserves_pmpLockInv (idx : Fin 4) (cfg : BitVec 8) (addr : BitVec 64)
    (s : SocState) (h : PmpLockInv idx cfg addr s) :
    PmpLockInv idx cfg addr (rtlStep s) := by
  rcases h with ⟨hL, hCfg, hAddr, hWb⟩
  unfold rtlStep
  by_cases hH : (s.arch.halted || s.arch.trapped) = true
  · simp only [hH, ↓reduceIte]
    exact ⟨hL, hCfg, hAddr, hWb⟩
  · simp only [hH, Bool.false_eq_true, ↓reduceIte]
    cases hp : s.phase
    · refine ⟨hL, hCfg, hAddr, ?_⟩; intro hC; cases hC
    · refine ⟨hL, hCfg, hAddr, ?_⟩; intro hC; cases hC
    · have hE := execDatapath_preserves_locked s idx hL
      have hL' : pmpEntryLocked (execDatapath s).nextArch.pmpcfg0 idx = true := by
        unfold pmpEntryLocked; rw [hE.1]; exact hL
      refine ⟨hL, hCfg, hAddr, ?_⟩
      intro _
      exact ⟨hL', hE.1.trans hCfg, hE.2.trans hAddr⟩
    · have hW := hWb hp
      refine ⟨hW.1, hW.2.1, hW.2.2, ?_⟩; intro hC; cases hC

/-- **Headline Theorem 5 (`rtl_pmp_lock_wire_immutable`)**:
    Once PMP entry `idx` has its hardware Lock bit (`L=1`) set in `.fetch` phase, across ANY
    `k : Nat` synchronous clock cycles (`rtlRun k s`) in ANY privilege mode (`M`/`S`/`U`),
    its hardware config byte and address register remain permanently immutable. -/
theorem rtl_pmp_lock_wire_immutable (k : Nat) (s : SocState) (idx : Fin 4)
    (hPhase : s.phase = .fetch) (hL : pmpEntryLocked s.arch.pmpcfg0 idx = true) :
    pmpCfgByte (rtlRun k s).arch.pmpcfg0 idx = pmpCfgByte s.arch.pmpcfg0 idx ∧
    pmpAddrAt (rtlRun k s).arch idx = pmpAddrAt s.arch idx := by
  have hInv0 : PmpLockInv idx (pmpCfgByte s.arch.pmpcfg0 idx) (pmpAddrAt s.arch idx) s := by
    refine ⟨hL, rfl, rfl, ?_⟩; rw [hPhase]; intro hC; cases hC
  have hRun : ∀ n st, PmpLockInv idx (pmpCfgByte s.arch.pmpcfg0 idx) (pmpAddrAt s.arch idx) st →
      PmpLockInv idx (pmpCfgByte s.arch.pmpcfg0 idx) (pmpAddrAt s.arch idx) (rtlRun n st) := by
    intro n
    induction n with
    | zero => intro st h; exact h
    | succ j ih => intro st h; exact ih (rtlStep st) (rtlStep_preserves_pmpLockInv _ _ _ st h)
  have hFinal := hRun k s hInv0
  exact ⟨hFinal.2.1, hFinal.2.2.1⟩

/-! ### Section 4: Hardware Vault Zeroizer & MAC61 MMIO Refinement -/

/-- **Headline Theorem 6 (`rtl_vault_zeroize_clears_slot`)**:
    The 1-cycle hardware Vault Zeroizer `hwZeroizeVaultSlot` clears every byte of the target
    8-byte Vault slot to `0#8`, preserves every byte outside that slot bit-for-bit, and accounts
    for exact Landauer erasure count `popcount64 oldWord`. -/
theorem rtl_vault_zeroize_clears_slot (mem : BitVec 64 → BitVec 8) (off : BitVec 64) :
    let slot := VAULT_BASE + (off &&& 0xFF8#64)
    let res := hwZeroizeVaultSlot mem off
    readU64 res.1 slot = 0#64 ∧
    (∀ a : BitVec 64,
      a ≠ slot → a ≠ slot + 1#64 → a ≠ slot + 2#64 → a ≠ slot + 3#64 →
      a ≠ slot + 4#64 → a ≠ slot + 5#64 → a ≠ slot + 6#64 → a ≠ slot + 7#64 →
      res.1 a = mem a) ∧
    res.2.1 = popcount64 (readU64 mem slot) := by
  dsimp only [hwZeroizeVaultSlot]
  let slot := VAULT_BASE + (off &&& 0xFF8#64)
  refine ⟨?_, ?_, bitErasures_zeroize_exact (readU64 mem slot)⟩
  · have hne : ∀ (i j : BitVec 64), i ≠ j → (slot + i == slot + j) = false := by
      intro i j hij
      apply beq_false_of_ne
      intro heq
      have h : (slot + i).toNat = (slot + j).toNat := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_add] at h
      have hi := i.isLt
      have hj := j.isLt
      apply hij
      apply BitVec.eq_of_toNat_eq
      omega
    have h0l : ∀ (j : BitVec 64), j ≠ 0#64 → (slot == slot + j) = false := by
      intro j hj
      have h := hne 0#64 j (Ne.symm hj)
      simpa using h
    have h0r : ∀ (j : BitVec 64), j ≠ 0#64 → (slot + j == slot) = false := by
      intro j hj
      have h := hne j 0#64 hj
      simpa using h
    have hByte0 : ∀ k : BitVec 64,
        k = 0#64 ∨ k = 1#64 ∨ k = 2#64 ∨ k = 3#64 ∨ k = 4#64 ∨ k = 5#64 ∨ k = 6#64 ∨ k = 7#64 →
        writeU64 mem slot 0#64 (slot + k) = 0#8 := by
      intro k hk
      unfold writeU64 writeByte
      rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [h0l, hne]
    unfold readU64
    have hb0 : writeU64 mem slot 0#64 slot = 0#8 := by
      simpa using hByte0 0#64 (Or.inl rfl)
    rw [hb0,
      hByte0 1#64 (by decide), hByte0 2#64 (by decide), hByte0 3#64 (by decide),
      hByte0 4#64 (by decide), hByte0 5#64 (by decide), hByte0 6#64 (by decide),
      hByte0 7#64 (by decide)]
    decide
  · intro a h0 h1 h2 h3 h4 h5 h6 h7
    unfold writeU64 writeByte
    simp [beq_false_of_ne h0, beq_false_of_ne h1, beq_false_of_ne h2, beq_false_of_ne h3,
          beq_false_of_ne h4, beq_false_of_ne h5, beq_false_of_ne h6, beq_false_of_ne h7]

/-- **Headline Theorem 7 (`rtl_mac61_mmio_refines_itscrypto`)**:
    Under Stage-1 PMP in M-mode, a 64-bit load from `MAC61_TAG_ADDR` (`0x1000_1018`) succeeds,
    asserts `mac61Active = true`, leaves `vaultCe = false`, and returns the exact
    `LeanOS.ItsCrypto.wcMac61` tag over $\mathbb{F}_{2^{61}-1}$ for ALL keys and messages. -/
theorem rtl_mac61_mmio_refines_itscrypto (s : SocState)
    (k1 k2 msg : Fin P61)
    (hPmp : stage1PmpActive s.arch)
    (hM : s.arch.privMode = PRIV_M)
    (hk1 : s.macK1 = BitVec.ofNat 64 k1.val)
    (hk2 : s.macK2 = BitVec.ofNat 64 k2.val)
    (hmsg : s.macMsg = BitVec.ofNat 64 msg.val) :
    let res := hwLoad64 s MAC61_TAG_ADDR
    (∃ tag, res.1 = some tag ∧ tag.toNat = (wcMac61 k1 k2 msg).val) ∧
    res.2.1 = false ∧ res.2.2.2 = true := by
  have hAllow : pmpAllowRange s.arch MAC61_TAG_ADDR 8 PMP_R = true := by
    rcases hPmp with ⟨hc, ha0, ha1, ha2, ha3⟩
    unfold pmpAllowRange pmpAllow pmpAllowRaw
    rw [hM, hc, ha0, ha1, ha2, ha3]
    decide
  unfold hwLoad64
  rw [hAllow, hM, hk1, hk2, hmsg]
  have hIn : inSocMmio MAC61_TAG_ADDR = true := by decide
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, hIn, Bool.and_self]
  have hNe0 : (MAC61_TAG_ADDR == MAC61_K1_ADDR) = false := by decide
  have hNe1 : (MAC61_TAG_ADDR == MAC61_K2_ADDR) = false := by decide
  have hNe2 : (MAC61_TAG_ADDR == MAC61_MSG_ADDR) = false := by decide
  simp only [hNe0, hNe1, hNe2, Bool.false_eq_true, ↓reduceIte]
  exact ⟨⟨_, rfl, hwMac61_eq_wcMac61 k1 k2 msg⟩, trivial, trivial⟩

/-! ### Section 5: Cycle-Accurate Wire-Level Noninterference (`rtl_cycle_vault_noninterference`) -/

structure SocLowEquiv (s1 s2 : SocState) : Prop where
  arch            : LowEquiv s1.arch s2.arch
  phase           : s1.phase = s2.phase
  clkCount        : s1.clkCount = s2.clkCount
  ir              : s1.ir = s2.ir
  fetchFault      : s1.fetchFault = s2.fetchFault
  decOp           : s1.decOp = s2.decOp
  pendingArch     : LowEquiv s1.pendingArch s2.pendingArch
  pendingMacK1    : s1.pendingMacK1 = s2.pendingMacK1
  pendingMacK2    : s1.pendingMacK2 = s2.pendingMacK2
  pendingMacMsg   : s1.pendingMacMsg = s2.pendingMacMsg
  pendingMacExp   : s1.pendingMacExp = s2.pendingMacExp
  pendingErasures : s1.pendingErasures = s2.pendingErasures
  pendingToggles  : s1.pendingToggles = s2.pendingToggles
  pendingUartV    : s1.pendingUartV = s2.pendingUartV
  pendingUartB    : s1.pendingUartB = s2.pendingUartB
  macK1           : s1.macK1 = s2.macK1
  macK2           : s1.macK2 = s2.macK2
  macMsg          : s1.macMsg = s2.macMsg
  macExp          : s1.macExp = s2.macExp
  merasure        : s1.merasure = s2.merasure
  mtoggle         : s1.mtoggle = s2.mtoggle
  lastSignals     : s1.lastSignals = s2.lastSignals

private theorem lowEquiv_pmpAllow {a b : SecureState} (h : LowEquiv a b) (p : BitVec 64) (m : BitVec 8) :
    pmpAllow a p m = pmpAllow b p m := by
  unfold pmpAllow; rw [h.privMode, h.pmpcfg0, h.pmpaddr0, h.pmpaddr1, h.pmpaddr2, h.pmpaddr3]

private theorem lowEquiv_pmpAllowRange {a b : SecureState} (h : LowEquiv a b)
    (p : BitVec 64) (w : Nat) (m : BitVec 8) :
    pmpAllowRange a p w m = pmpAllowRange b p w m := by
  cases w <;> simp [pmpAllowRange, lowEquiv_pmpAllow h]

private theorem lowEquiv_readU16 {a b : SecureState} (h : LowEquiv a b) (p : BitVec 64)
    (h0 : inVault p = false) (h1 : inVault (p + 1#64) = false) :
    readU16 a.mem p = readU16 b.mem p := by
  unfold readU16; rw [h.memNonVault _ h0, h.memNonVault _ h1]

private theorem lowEquiv_readU32 {a b : SecureState} (h : LowEquiv a b) (p : BitVec 64)
    (h0 : inVault p = false) (h1 : inVault (p + 1#64) = false)
    (h2 : inVault (p + 2#64) = false) (h3 : inVault (p + 3#64) = false) :
    readU32 a.mem p = readU32 b.mem p := by
  unfold readU32
  rw [h.memNonVault _ h0, h.memNonVault _ h1, h.memNonVault _ h2, h.memNonVault _ h3]

private theorem lowEquiv_readU64 {a b : SecureState} (h : LowEquiv a b) (p : BitVec 64)
    (h0 : inVault p = false) (h1 : inVault (p + 1#64) = false)
    (h2 : inVault (p + 2#64) = false) (h3 : inVault (p + 3#64) = false)
    (h4 : inVault (p + 4#64) = false) (h5 : inVault (p + 5#64) = false)
    (h6 : inVault (p + 6#64) = false) (h7 : inVault (p + 7#64) = false) :
    readU64 a.mem p = readU64 b.mem p := by
  unfold readU64
  rw [h.memNonVault _ h0, h.memNonVault _ h1, h.memNonVault _ h2, h.memNonVault _ h3,
      h.memNonVault _ h4, h.memNonVault _ h5, h.memNonVault _ h6, h.memNonVault _ h7]

private theorem lowEquiv_writeByte {a b : SecureState} (h : LowEquiv a b) (p : BitVec 64) (v : BitVec 8) :
    ∀ x, inVault x = false → writeByte a.mem p v x = writeByte b.mem p v x := by
  intro x hx; unfold writeByte; by_cases he : (x == p) = true <;> simp [he, h.memNonVault x hx]

private theorem lowEquiv_writeU16 {a b : SecureState} (h : LowEquiv a b) (p : BitVec 64) (v : BitVec 16) :
    ∀ x, inVault x = false → writeU16 a.mem p v x = writeU16 b.mem p v x := by
  intro x hx; unfold writeU16 writeByte
  by_cases h1 : (x == p + 1#64) = true
  · simp [h1]
  · by_cases h0 : (x == p) = true <;> simp [h1, h0, h.memNonVault x hx]

private theorem lowEquiv_writeU32 {a b : SecureState} (h : LowEquiv a b) (p : BitVec 64) (v : BitVec 32) :
    ∀ x, inVault x = false → writeU32 a.mem p v x = writeU32 b.mem p v x := by
  intro x hx
  have hStep : ∀ (m1 m2 : BitVec 64 → BitVec 8) (q : BitVec 64) (byte : BitVec 8),
      (∀ y, inVault y = false → m1 y = m2 y) →
      ∀ y, inVault y = false → writeByte m1 q byte y = writeByte m2 q byte y := by
    intro m1 m2 q byte hm y hy; unfold writeByte; by_cases he : (y == q) = true <;> simp [he, hm y hy]
  have h0 := hStep _ _ p (v.extractLsb' 0 8) h.memNonVault
  have h1 := hStep _ _ (p + 1#64) (v.extractLsb' 8 8) h0
  have h2 := hStep _ _ (p + 2#64) (v.extractLsb' 16 8) h1
  exact hStep _ _ (p + 3#64) (v.extractLsb' 24 8) h2 x hx

private theorem lowEquiv_writeU64 {a b : SecureState} (h : LowEquiv a b) (p : BitVec 64) (v : BitVec 64) :
    ∀ x, inVault x = false → writeU64 a.mem p v x = writeU64 b.mem p v x := by
  intro x hx
  have hStep : ∀ (m1 m2 : BitVec 64 → BitVec 8) (q : BitVec 64) (byte : BitVec 8),
      (∀ y, inVault y = false → m1 y = m2 y) →
      ∀ y, inVault y = false → writeByte m1 q byte y = writeByte m2 q byte y := by
    intro m1 m2 q byte hm y hy; unfold writeByte; by_cases he : (y == q) = true <;> simp [he, hm y hy]
  have h0 := hStep _ _ p (v.extractLsb' 0 8) h.memNonVault
  have h1 := hStep _ _ (p + 1#64) (v.extractLsb' 8 8) h0
  have h2 := hStep _ _ (p + 2#64) (v.extractLsb' 16 8) h1
  have h3 := hStep _ _ (p + 3#64) (v.extractLsb' 24 8) h2
  have h4 := hStep _ _ (p + 4#64) (v.extractLsb' 32 8) h3
  have h5 := hStep _ _ (p + 5#64) (v.extractLsb' 40 8) h4
  have h6 := hStep _ _ (p + 6#64) (v.extractLsb' 48 8) h5
  exact hStep _ _ (p + 7#64) (v.extractLsb' 56 8) h6 x hx

private theorem lowEquiv_withMem (s : SecureState) (m2 : BitVec 64 → BitVec 8)
    (hm : ∀ a, inVault a = false → s.mem a = m2 a) :
    LowEquiv s { s with mem := m2 } :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hm⟩

private theorem lowEquiv_stage1Pmp {a b : SecureState} (h : LowEquiv a b)
    (hPmp : stage1PmpActive a) : stage1PmpActive b := by
  rcases hPmp with ⟨h0, h1, h2, h3, h4⟩
  exact ⟨h.pmpcfg0.symm.trans h0, h.pmpaddr0.symm.trans h1, h.pmpaddr1.symm.trans h2,
         h.pmpaddr2.symm.trans h3, h.pmpaddr3.symm.trans h4⟩

private def OutcomesLowEquiv (o1 o2 : ExecOutcome) : Prop :=
  LowEquiv o1.nextArch o2.nextArch ∧
  o1.nextMacK1 = o2.nextMacK1 ∧ o1.nextMacK2 = o2.nextMacK2 ∧
  o1.nextMacMsg = o2.nextMacMsg ∧ o1.nextMacExp = o2.nextMacExp ∧
  o1.vaultCe = o2.vaultCe ∧ o1.vaultWe = o2.vaultWe ∧ o1.vaultRdata = o2.vaultRdata ∧
  o1.vaultZeroize = o2.vaultZeroize ∧ o1.mac61Active = o2.mac61Active ∧
  o1.uartTxValid = o2.uartTxValid ∧ o1.uartTxByte = o2.uartTxByte ∧
  o1.erasureDelta = o2.erasureDelta ∧ o1.toggleDelta = o2.toggleDelta

private theorem mkOutcome_lowEquiv {s1 s2 : SocState} {n1 n2 : SecureState} {rd : BitVec 5}
    {vce vwe : Bool} {vr : BitVec 64} {vz ma uv : Bool} {ub : BitVec 8}
    {k1 k2 msg exp : BitVec 64} {eE eT : Nat}
    (hArch : LowEquiv s1.arch s2.arch) (hNext : LowEquiv n1 n2) :
    OutcomesLowEquiv
      (mkOutcome s1 n1 rd vce vwe vr vz ma uv ub k1 k2 msg exp eE eT)
      (mkOutcome s2 n2 rd vce vwe vr vz ma uv ub k1 k2 msg exp eE eT) := by
  have hDeltas : computeCommitDeltas s1.arch n1 rd = computeCommitDeltas s2.arch n2 rd := by
    unfold computeCommitDeltas readRegSecure
    rw [hArch.pc, hArch.regs, hNext.pc, hNext.regs]
  unfold OutcomesLowEquiv mkOutcome
  rw [hDeltas]
  exact ⟨hNext, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem lowEquiv_trapSecure {st1 st2 : SecureState} (h : LowEquiv st1 st2) (c tv : BitVec 64) :
    LowEquiv (trapSecure st1 c tv) (trapSecure st2 c tv) := by
  have h2 : st2 = { st1 with mem := st2.mem } := h.eq_with_mem
  rw [h2]; unfold trapSecure; split <;> exact lowEquiv_withMem _ _ h.memNonVault

private theorem lowEquiv_writeCsrSecure {st1 st2 : SecureState} (h : LowEquiv st1 st2)
    (csr : BitVec 12) (v : BitVec 64) :
    LowEquiv (writeCsrSecure st1 csr v) (writeCsrSecure st2 csr v) := by
  have h2 : st2 = { st1 with mem := st2.mem } := h.eq_with_mem
  rw [h2]; unfold writeCsrSecure
  by_cases c0 : csr == CSR_MSTATUS
  · simp [c0]; exact lowEquiv_withMem _ _ h.memNonVault
  · by_cases c1 : csr == CSR_MTVEC
    · simp [c0, c1]; exact lowEquiv_withMem _ _ h.memNonVault
    · by_cases c2 : csr == CSR_MEPC
      · simp [c0, c1, c2]; exact lowEquiv_withMem _ _ h.memNonVault
      · by_cases c3 : csr == CSR_MCAUSE
        · simp [c0, c1, c2, c3]; exact lowEquiv_withMem _ _ h.memNonVault
        · by_cases c4 : csr == CSR_MTVAL
          · simp [c0, c1, c2, c3, c4]; exact lowEquiv_withMem _ _ h.memNonVault
          · by_cases c5 : csr == CSR_PMPCFG0
            · simp [c0, c1, c2, c3, c4, c5]; exact lowEquiv_withMem _ _ h.memNonVault
            · by_cases c6 : csr == CSR_PMPADDR0
              · simp only [c0, c1, c2, c3, c4, c5, c6, Bool.false_eq_true, ↓reduceIte]
                split <;> exact lowEquiv_withMem _ _ h.memNonVault
              · by_cases c7 : csr == CSR_PMPADDR1
                · simp only [c0, c1, c2, c3, c4, c5, c6, c7, Bool.false_eq_true, ↓reduceIte]
                  split <;> exact lowEquiv_withMem _ _ h.memNonVault
                · by_cases c8 : csr == CSR_PMPADDR2
                  · simp only [c0, c1, c2, c3, c4, c5, c6, c7, c8, Bool.false_eq_true, ↓reduceIte]
                    split <;> exact lowEquiv_withMem _ _ h.memNonVault
                  · by_cases c9 : csr == CSR_PMPADDR3
                    · simp only [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, Bool.false_eq_true, ↓reduceIte]
                      split <;> exact lowEquiv_withMem _ _ h.memNonVault
                    · by_cases c10 : csr == CSR_SATP
                      · simp [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10]; exact lowEquiv_withMem _ _ h.memNonVault
                      · simp [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10]; exact lowEquiv_withMem _ _ h.memNonVault

private theorem lowEquiv_writeRegSecure {st1 st2 : SecureState} (h : LowEquiv st1 st2)
    (rd : BitVec 5) (v : BitVec 64) :
    LowEquiv (writeRegSecure st1 rd v) (writeRegSecure st2 rd v) := by
  have h2 : st2 = { st1 with mem := st2.mem } := h.eq_with_mem
  rw [h2]; unfold writeRegSecure; split <;> exact lowEquiv_withMem _ _ h.memNonVault

private theorem execDatapath_umode_preserves_stage1Pmp (s : SocState)
    (hPmp : stage1PmpActive s.arch) (hU : s.arch.privMode = PRIV_U) :
    stage1PmpActive (execDatapath s).nextArch := by
  rcases hPmp with ⟨hc, ha0, ha1, ha2, ha3⟩
  have hCsrOk : ∀ (st : SecureState) (csr : BitVec 12) (v : BitVec 64),
      ¬ (PRIV_U < csrMinPriv csr) →
      (writeCsrSecure st csr v).pmpcfg0 = st.pmpcfg0 ∧
      (writeCsrSecure st csr v).pmpaddr0 = st.pmpaddr0 ∧
      (writeCsrSecure st csr v).pmpaddr1 = st.pmpaddr1 ∧
      (writeCsrSecure st csr v).pmpaddr2 = st.pmpaddr2 ∧
      (writeCsrSecure st csr v).pmpaddr3 = st.pmpaddr3 := by
    intro st csr v hNotLt
    have hZero : csrMinPriv csr = PRIV_U := by
      have hle : (csrMinPriv csr).toNat ≤ 0 := by
        have : ¬ ((0#2 : BitVec 2) < csrMinPriv csr) := hNotLt
        rw [BitVec.lt_def] at this; simp at this; omega
      exact BitVec.eq_of_toNat_eq (by simp [PRIV_U]; omega)
    have hne : ∀ c : BitVec 12, csrMinPriv c = PRIV_M → (csr == c) = false := by
      intro c hcM
      apply beq_false_of_ne
      intro heq; subst heq; rw [hZero] at hcM; cases hcM
    unfold writeCsrSecure
    simp only [hne CSR_PMPCFG0 (by decide), hne CSR_PMPADDR0 (by decide),
               hne CSR_PMPADDR1 (by decide), hne CSR_PMPADDR2 (by decide),
               hne CSR_PMPADDR3 (by decide), Bool.false_eq_true, ↓reduceIte]
    by_cases c0 : (csr == CSR_MSTATUS) = true
    · simp [c0]
    · simp only [c0, Bool.false_eq_true, ↓reduceIte]
      by_cases c1 : (csr == CSR_MTVEC) = true
      · simp [c1]
      · simp only [c1, Bool.false_eq_true, ↓reduceIte]
        by_cases c2 : (csr == CSR_MEPC) = true
        · simp [c2]
        · simp only [c2, Bool.false_eq_true, ↓reduceIte]
          by_cases c3 : (csr == CSR_MCAUSE) = true
          · simp [c3]
          · simp only [c3, Bool.false_eq_true, ↓reduceIte]
            by_cases c4 : (csr == CSR_MTVAL) = true
            · simp [c4]
            · simp only [c4, Bool.false_eq_true, ↓reduceIte]
              by_cases c5 : (csr == CSR_SATP) = true <;> simp [c5]
  have hTrapPmp : ∀ (st : SecureState) (c tv : BitVec 64),
      stage1PmpActive st → stage1PmpActive (trapSecure st c tv) := by
    intro st c tv hp; unfold trapSecure; split <;> exact hp
  have hBasePmp : stage1PmpActive { s.arch with mcycle := s.arch.mcycle + 1 } := ⟨hc, ha0, ha1, ha2, ha3⟩
  have hCsrAfterReg : ∀ (rd : BitVec 5) (old : BitVec 64) (csr : BitVec 12) (v : BitVec 64),
      ¬ (PRIV_U < csrMinPriv csr) →
      stage1PmpActive (writeCsrSecure (writeRegSecure { s.arch with mcycle := s.arch.mcycle + 1 } rd old) csr v) := by
    intro rd old csr v hNotLt
    have hR := writeRegSecure_preserves_stage1Pmp { s.arch with mcycle := s.arch.mcycle + 1 } rd old hBasePmp
    have hW := hCsrOk (writeRegSecure { s.arch with mcycle := s.arch.mcycle + 1 } rd old) csr v hNotLt
    exact ⟨hW.1.trans hR.1, hW.2.1.trans hR.2.1, hW.2.2.1.trans hR.2.2.1, hW.2.2.2.1.trans hR.2.2.2.1, hW.2.2.2.2.trans hR.2.2.2.2⟩
  unfold execDatapath
  dsimp only
  cases s.fetchFault
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases s.decOp with
    | beq _ _ _ => exact ⟨hc, ha0, ha1, ha2, ha3⟩
    | bne _ _ _ => exact ⟨hc, ha0, ha1, ha2, ha3⟩
    | blt _ _ _ => exact ⟨hc, ha0, ha1, ha2, ha3⟩
    | bge _ _ _ => exact ⟨hc, ha0, ha1, ha2, ha3⟩
    | bltu _ _ _ => exact ⟨hc, ha0, ha1, ha2, ha3⟩
    | bgeu _ _ _ => exact ⟨hc, ha0, ha1, ha2, ha3⟩
    | lb _ _ _ => dsimp only; split; exact writeRegSecure_preserves_stage1Pmp _ _ _ hBasePmp; exact hTrapPmp _ _ _ hBasePmp
    | lbu _ _ _ => dsimp only; split; exact writeRegSecure_preserves_stage1Pmp _ _ _ hBasePmp; exact hTrapPmp _ _ _ hBasePmp
    | lh _ _ _ => dsimp only; split; exact writeRegSecure_preserves_stage1Pmp _ _ _ hBasePmp; exact hTrapPmp _ _ _ hBasePmp
    | lhu _ _ _ => dsimp only; split; exact writeRegSecure_preserves_stage1Pmp _ _ _ hBasePmp; exact hTrapPmp _ _ _ hBasePmp
    | lw _ _ _ => dsimp only; split; exact writeRegSecure_preserves_stage1Pmp _ _ _ hBasePmp; exact hTrapPmp _ _ _ hBasePmp
    | lwu _ _ _ => dsimp only; split; exact writeRegSecure_preserves_stage1Pmp _ _ _ hBasePmp; exact hTrapPmp _ _ _ hBasePmp
    | ld _ _ _ => dsimp only; split; exact writeRegSecure_preserves_stage1Pmp _ _ _ hBasePmp; exact hTrapPmp _ _ _ hBasePmp
    | sb _ _ _ =>
      dsimp only; split
      · rename_i st2 hEq
        unfold storeByteSecure at hEq
        split at hEq
        · cases hEq
        · split at hEq
          · cases hEq; exact ⟨hc, ha0, ha1, ha2, ha3⟩
          · split at hEq
            · cases hEq; exact ⟨hc, ha0, ha1, ha2, ha3⟩
            · split at hEq
              · cases hEq; exact ⟨hc, ha0, ha1, ha2, ha3⟩
              · cases hEq
      · exact hTrapPmp _ _ _ hBasePmp
    | sh _ _ _ => dsimp only; split; exact ⟨hc, ha0, ha1, ha2, ha3⟩; exact hTrapPmp _ _ _ hBasePmp
    | sw _ _ _ => dsimp only; split; exact ⟨hc, ha0, ha1, ha2, ha3⟩; exact hTrapPmp _ _ _ hBasePmp
    | sd _ _ _ =>
      dsimp only
      have hPF : (s.arch.privMode == PRIV_M) = false := by rw [hU]; decide
      simp only [hPF, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      split
      · exact hTrapPmp _ _ _ hBasePmp
      · split; exact ⟨hc, ha0, ha1, ha2, ha3⟩; exact hTrapPmp _ _ _ hBasePmp
    | csrrw rd _ csr =>
      dsimp only
      by_cases hTr : (s.arch.privMode < csrMinPriv csr || csrReadOnly csr) = true
      · simp only [hTr, ↓reduceIte]; exact hTrapPmp _ _ _ hBasePmp
      · simp only [hTr, Bool.false_eq_true, ↓reduceIte]
        have hNotLt : ¬ (PRIV_U < csrMinPriv csr) := by intro hLt; rw [← hU] at hLt; simp [hLt] at hTr
        exact hCsrAfterReg rd _ csr _ hNotLt
    | csrrwi rd _ csr =>
      dsimp only
      by_cases hTr : (s.arch.privMode < csrMinPriv csr || csrReadOnly csr) = true
      · simp only [hTr, ↓reduceIte]; exact hTrapPmp _ _ _ hBasePmp
      · simp only [hTr, Bool.false_eq_true, ↓reduceIte]
        have hNotLt : ¬ (PRIV_U < csrMinPriv csr) := by intro hLt; rw [← hU] at hLt; simp [hLt] at hTr
        exact hCsrAfterReg rd _ csr _ hNotLt
    | csrrs rd rs1 csr =>
      dsimp only
      by_cases hTr : (s.arch.privMode < csrMinPriv csr || (rs1 != 0#5 && csrReadOnly csr)) = true
      · simp only [hTr, ↓reduceIte]; exact hTrapPmp _ _ _ hBasePmp
      · simp only [hTr, Bool.false_eq_true, ↓reduceIte]
        have hNotLt : ¬ (PRIV_U < csrMinPriv csr) := by intro hLt; rw [← hU] at hLt; simp [hLt] at hTr
        split
        · exact hCsrAfterReg rd _ csr _ hNotLt
        · exact writeRegSecure_preserves_stage1Pmp _ _ _ hBasePmp
    | csrrc rd rs1 csr =>
      dsimp only
      by_cases hTr : (s.arch.privMode < csrMinPriv csr || (rs1 != 0#5 && csrReadOnly csr)) = true
      · simp only [hTr, ↓reduceIte]; exact hTrapPmp _ _ _ hBasePmp
      · simp only [hTr, Bool.false_eq_true, ↓reduceIte]
        have hNotLt : ¬ (PRIV_U < csrMinPriv csr) := by intro hLt; rw [← hU] at hLt; simp [hLt] at hTr
        split
        · exact hCsrAfterReg rd _ csr _ hNotLt
        · exact writeRegSecure_preserves_stage1Pmp _ _ _ hBasePmp
    | csrrsi rd zimm csr =>
      dsimp only
      by_cases hTr : (s.arch.privMode < csrMinPriv csr || (zimm != 0#5 && csrReadOnly csr)) = true
      · simp only [hTr, ↓reduceIte]; exact hTrapPmp _ _ _ hBasePmp
      · simp only [hTr, Bool.false_eq_true, ↓reduceIte]
        have hNotLt : ¬ (PRIV_U < csrMinPriv csr) := by intro hLt; rw [← hU] at hLt; simp [hLt] at hTr
        split
        · exact hCsrAfterReg rd _ csr _ hNotLt
        · exact writeRegSecure_preserves_stage1Pmp _ _ _ hBasePmp
    | csrrci rd zimm csr =>
      dsimp only
      by_cases hTr : (s.arch.privMode < csrMinPriv csr || (zimm != 0#5 && csrReadOnly csr)) = true
      · simp only [hTr, ↓reduceIte]; exact hTrapPmp _ _ _ hBasePmp
      · simp only [hTr, Bool.false_eq_true, ↓reduceIte]
        have hNotLt : ¬ (PRIV_U < csrMinPriv csr) := by intro hLt; rw [← hU] at hLt; simp [hLt] at hTr
        split
        · exact hCsrAfterReg rd _ csr _ hNotLt
        · exact writeRegSecure_preserves_stage1Pmp _ _ _ hBasePmp
    | ecall => dsimp only; exact hTrapPmp _ _ _ hBasePmp
    | wfi => dsimp only; split; exact hTrapPmp _ _ _ hBasePmp; exact ⟨hc, ha0, ha1, ha2, ha3⟩
    | mret => dsimp only; split; exact hTrapPmp _ _ _ hBasePmp; exact ⟨hc, ha0, ha1, ha2, ha3⟩
    | illegal _ => dsimp only; exact hTrapPmp _ _ _ hBasePmp
    | _ => exact writeRegSecure_preserves_stage1Pmp _ _ _ hBasePmp
  · exact hTrapPmp _ _ _ ⟨hc, ha0, ha1, ha2, ha3⟩

private theorem execDatapath_preserves_lowEquiv_umode (s1 s2 : SocState)
    (hPmp : stage1PmpActive s1.arch) (hU : s1.arch.privMode = PRIV_U) (hEq : SocLowEquiv s1 s2) :
    OutcomesLowEquiv (execDatapath s1) (execDatapath s2) := by
  have hArch2 : s2.arch = { s1.arch with mem := s2.arch.mem } := hEq.arch.eq_with_mem
  have hU2 : s2.arch.privMode = PRIV_U := hEq.arch.privMode.symm.trans hU
  have hPmp2 : stage1PmpActive s2.arch := lowEquiv_stage1Pmp hEq.arch hPmp
  have hSt1Low : LowEquiv { s1.arch with mcycle := s1.arch.mcycle + 1 }
                          { s2.arch with mcycle := s2.arch.mcycle + 1 } := by
    rw [hArch2]; exact lowEquiv_withMem _ _ hEq.arch.memNonVault
  have hPure : ∀ (rd : BitVec 5) (v : BitVec 64) (pc' : BitVec 64),
      LowEquiv { writeRegSecure { s1.arch with mcycle := s1.arch.mcycle + 1 } rd v with pc := pc' }
               { writeRegSecure { s1.arch with mem := s2.arch.mem, mcycle := s1.arch.mcycle + 1 } rd v with pc := pc' } := by
    intro rd v pc'
    have hW := lowEquiv_writeRegSecure (lowEquiv_withMem { s1.arch with mcycle := s1.arch.mcycle + 1 } s2.arch.mem hEq.arch.memNonVault) rd v
    exact ⟨rfl, hW.regs, hW.pmpcfg0, hW.pmpaddr0, hW.pmpaddr1, hW.pmpaddr2, hW.pmpaddr3,
           hW.mstatus, hW.mtvec, hW.mepc, hW.mcause, hW.mtval, hW.satp, hW.mcycle,
           hW.privMode, hW.uartTx, hW.halted, hW.trapped, hW.memNonVault⟩
  have hPcOnly : ∀ (pc' : BitVec 64),
      LowEquiv { s1.arch with mcycle := s1.arch.mcycle + 1, pc := pc' }
               { s1.arch with mem := s2.arch.mem, mcycle := s1.arch.mcycle + 1, pc := pc' } := by
    intro pc'; exact lowEquiv_withMem _ _ hEq.arch.memNonVault
  have hLoadByteEq : ∀ addr : BitVec 64,
      loadByteSecure { s1.arch with mcycle := s1.arch.mcycle + 1 } addr =
      loadByteSecure { s2.arch with mcycle := s2.arch.mcycle + 1 } addr := by
    intro addr; unfold loadByteSecure
    have hPE : pmpAllowRange { s1.arch with mcycle := s1.arch.mcycle + 1 } addr 1 PMP_R =
               pmpAllowRange { s2.arch with mcycle := s2.arch.mcycle + 1 } addr 1 PMP_R := by rw [hArch2]; rfl
    rw [hPE]
    by_cases hA : pmpAllowRange { s2.arch with mcycle := s2.arch.mcycle + 1 } addr 1 PMP_R = true
    · simp only [hA, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      split
      · rfl
      · split
        · have hR : pmpAllow s2.arch addr PMP_R = true := hA
          rw [pmpAllow_stage1_umode_read s2.arch addr hPmp2 hU2] at hR
          rw [hEq.arch.memNonVault addr (inUCode_or_inUData_not_inVault addr hR)]
        · rfl
    · simp [hA]
  dsimp only at hLoadByteEq
  unfold execDatapath
  rw [← hEq.fetchFault, ← hEq.decOp, ← hEq.ir, ← hEq.macK1, ← hEq.macK2, ← hEq.macMsg,
      ← hEq.macExp, ← hEq.merasure, ← hEq.mtoggle]
  dsimp only
  cases s1.fetchFault
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hPrivF1 : (s1.arch.privMode == PRIV_M) = false := by rw [hU]; decide
    have hPrivF2 : (s2.arch.privMode == PRIV_M) = false := by rw [hU2]; decide
    have hVce1 : ∀ a ok, hwVaultCe s1.arch.privMode a ok = false := fun a ok => by rw [hU]; exact hwVaultCe_umode a ok
    have hVce2 : ∀ a ok, hwVaultCe s2.arch.privMode a ok = false := fun a ok => by rw [hU2]; exact hwVaultCe_umode a ok
    have hReg2 : ∀ r, readRegSecure { s2.arch with mcycle := s2.arch.mcycle + 1 } r =
                      readRegSecure { s1.arch with mcycle := s1.arch.mcycle + 1 } r := fun r => by rw [hArch2]; rfl
    dsimp only at hReg2
    have hCsrWrite : ∀ (rd : BitVec 5) (old : BitVec 64) (csr : BitVec 12) (nw : BitVec 64),
        LowEquiv { writeCsrSecure (writeRegSecure { s1.arch with mcycle := s1.arch.mcycle + 1 } rd old) csr nw with pc := s1.arch.pc + 4#64 }
                 { writeCsrSecure (writeRegSecure { s2.arch with mcycle := s2.arch.mcycle + 1 } rd old) csr nw with pc := s2.arch.pc + 4#64 } := by
      intro rd old csr nw
      have hW := lowEquiv_writeCsrSecure (lowEquiv_writeRegSecure hSt1Low rd old) csr nw
      exact ⟨hEq.arch.pc ▸ rfl, hW.regs, hW.pmpcfg0, hW.pmpaddr0, hW.pmpaddr1,
        hW.pmpaddr2, hW.pmpaddr3, hW.mstatus, hW.mtvec, hW.mepc, hW.mcause, hW.mtval, hW.satp, hW.mcycle,
        hW.privMode, hW.uartTx, hW.halted, hW.trapped, hW.memNonVault⟩
    dsimp only at hCsrWrite
    cases s1.decOp with
    | beq _ _ _ => dsimp only; simp only [← hEq.arch.pc]; apply mkOutcome_lowEquiv hEq.arch; rw [hArch2]; exact hPcOnly _
    | bne _ _ _ => dsimp only; simp only [← hEq.arch.pc]; apply mkOutcome_lowEquiv hEq.arch; rw [hArch2]; exact hPcOnly _
    | blt _ _ _ => dsimp only; simp only [← hEq.arch.pc]; apply mkOutcome_lowEquiv hEq.arch; rw [hArch2]; exact hPcOnly _
    | bge _ _ _ => dsimp only; simp only [← hEq.arch.pc]; apply mkOutcome_lowEquiv hEq.arch; rw [hArch2]; exact hPcOnly _
    | bltu _ _ _ => dsimp only; simp only [← hEq.arch.pc]; apply mkOutcome_lowEquiv hEq.arch; rw [hArch2]; exact hPcOnly _
    | bgeu _ _ _ => dsimp only; simp only [← hEq.arch.pc]; apply mkOutcome_lowEquiv hEq.arch; rw [hArch2]; exact hPcOnly _
    | lb rd rs1 imm12 =>
      dsimp only
      simp only [hReg2]
      generalize readRegSecure { s1.arch with mcycle := s1.arch.mcycle + 1 } rs1 + imm12.signExtend 64 = addr
      rw [← hLoadByteEq addr]
      cases loadByteSecure { s1.arch with mcycle := s1.arch.mcycle + 1 } addr
      · exact mkOutcome_lowEquiv hEq.arch (lowEquiv_trapSecure hSt1Low _ _)
      · simp only [hVce1, hVce2, hwVaultRdataBus]
        apply mkOutcome_lowEquiv hEq.arch; rw [hArch2]; exact hPure _ _ _
    | lbu rd rs1 imm12 =>
      dsimp only
      simp only [hReg2]
      generalize readRegSecure { s1.arch with mcycle := s1.arch.mcycle + 1 } rs1 + imm12.signExtend 64 = addr
      rw [← hLoadByteEq addr]
      cases loadByteSecure { s1.arch with mcycle := s1.arch.mcycle + 1 } addr
      · exact mkOutcome_lowEquiv hEq.arch (lowEquiv_trapSecure hSt1Low _ _)
      · simp only [hVce1, hVce2, hwVaultRdataBus]
        apply mkOutcome_lowEquiv hEq.arch; rw [hArch2]; exact hPure _ _ _
    | lh rd rs1 imm12 =>
      dsimp only
      simp only [hReg2]
      generalize readRegSecure { s1.arch with mcycle := s1.arch.mcycle + 1 } rs1 + imm12.signExtend 64 = addr
      have hCEq : (pmpAllowRange { s2.arch with mcycle := s2.arch.mcycle + 1 } addr 2 PMP_R && inDramRange addr 2) =
                  (pmpAllowRange { s1.arch with mcycle := s1.arch.mcycle + 1 } addr 2 PMP_R && inDramRange addr 2) := by rw [hArch2]; rfl
      dsimp only at hCEq
      rw [hCEq]
      by_cases hC : (pmpAllowRange { s1.arch with mcycle := s1.arch.mcycle + 1 } addr 2 PMP_R && inDramRange addr 2) = true
      · dsimp only at hC
        simp only [hC, ↓reduceIte, hVce1, hVce2, hwVaultRdataBus]
        have hA : pmpAllowRange s1.arch addr 2 PMP_R = true := (Bool.and_eq_true _ _ |>.mp hC).1
        simp only [pmpAllowRange, Bool.and_eq_true] at hA
        have hR16 := lowEquiv_readU16 hEq.arch addr
          (inUCode_or_inUData_not_inVault _ (pmpAllow_stage1_umode_read s1.arch _ hPmp hU ▸ hA.1))
          (inUCode_or_inUData_not_inVault _ (pmpAllow_stage1_umode_read s1.arch _ hPmp hU ▸ hA.2))
        rw [← hR16]; apply mkOutcome_lowEquiv hEq.arch; rw [hArch2]; exact hPure _ _ _
      · dsimp only at hC
        simp only [hC, Bool.false_eq_true, ↓reduceIte]; exact mkOutcome_lowEquiv hEq.arch (lowEquiv_trapSecure hSt1Low _ _)
    | lhu rd rs1 imm12 =>
      dsimp only
      simp only [hReg2]
      generalize readRegSecure { s1.arch with mcycle := s1.arch.mcycle + 1 } rs1 + imm12.signExtend 64 = addr
      have hCEq : (pmpAllowRange { s2.arch with mcycle := s2.arch.mcycle + 1 } addr 2 PMP_R && inDramRange addr 2) =
                  (pmpAllowRange { s1.arch with mcycle := s1.arch.mcycle + 1 } addr 2 PMP_R && inDramRange addr 2) := by rw [hArch2]; rfl
      dsimp only at hCEq
      rw [hCEq]
      by_cases hC : (pmpAllowRange { s1.arch with mcycle := s1.arch.mcycle + 1 } addr 2 PMP_R && inDramRange addr 2) = true
      · dsimp only at hC
        simp only [hC, ↓reduceIte, hVce1, hVce2, hwVaultRdataBus]
        have hA : pmpAllowRange s1.arch addr 2 PMP_R = true := (Bool.and_eq_true _ _ |>.mp hC).1
        simp only [pmpAllowRange, Bool.and_eq_true] at hA
        have hR16 := lowEquiv_readU16 hEq.arch addr
          (inUCode_or_inUData_not_inVault _ (pmpAllow_stage1_umode_read s1.arch _ hPmp hU ▸ hA.1))
          (inUCode_or_inUData_not_inVault _ (pmpAllow_stage1_umode_read s1.arch _ hPmp hU ▸ hA.2))
        rw [← hR16]; apply mkOutcome_lowEquiv hEq.arch; rw [hArch2]; exact hPure _ _ _
      · dsimp only at hC
        simp only [hC, Bool.false_eq_true, ↓reduceIte]; exact mkOutcome_lowEquiv hEq.arch (lowEquiv_trapSecure hSt1Low _ _)
    | lw rd rs1 imm12 =>
      dsimp only
      simp only [hReg2]
      generalize readRegSecure { s1.arch with mcycle := s1.arch.mcycle + 1 } rs1 + imm12.signExtend 64 = addr
      have hCEq : (pmpAllowRange { s2.arch with mcycle := s2.arch.mcycle + 1 } addr 4 PMP_R && inDramRange addr 4) =
                  (pmpAllowRange { s1.arch with mcycle := s1.arch.mcycle + 1 } addr 4 PMP_R && inDramRange addr 4) := by rw [hArch2]; rfl
      dsimp only at hCEq
      rw [hCEq]
      by_cases hC : (pmpAllowRange { s1.arch with mcycle := s1.arch.mcycle + 1 } addr 4 PMP_R && inDramRange addr 4) = true
      · dsimp only at hC
        simp only [hC, ↓reduceIte, hVce1, hVce2, hwVaultRdataBus]
        have hA : pmpAllowRange s1.arch addr 4 PMP_R = true := (Bool.and_eq_true _ _ |>.mp hC).1
        simp only [pmpAllowRange, Bool.and_eq_true] at hA
        have hR32 := lowEquiv_readU32 hEq.arch addr
          (inUCode_or_inUData_not_inVault _ (pmpAllow_stage1_umode_read s1.arch _ hPmp hU ▸ hA.1.1.1))
          (inUCode_or_inUData_not_inVault _ (pmpAllow_stage1_umode_read s1.arch _ hPmp hU ▸ hA.1.1.2))
          (inUCode_or_inUData_not_inVault _ (pmpAllow_stage1_umode_read s1.arch _ hPmp hU ▸ hA.1.2))
          (inUCode_or_inUData_not_inVault _ (pmpAllow_stage1_umode_read s1.arch _ hPmp hU ▸ hA.2))
        rw [← hR32]; apply mkOutcome_lowEquiv hEq.arch; rw [hArch2]; exact hPure _ _ _
      · dsimp only at hC
        simp only [hC, Bool.false_eq_true, ↓reduceIte]; exact mkOutcome_lowEquiv hEq.arch (lowEquiv_trapSecure hSt1Low _ _)
    | lwu rd rs1 imm12 =>
      dsimp only
      simp only [hReg2]
      generalize readRegSecure { s1.arch with mcycle := s1.arch.mcycle + 1 } rs1 + imm12.signExtend 64 = addr
      have hCEq : (pmpAllowRange { s2.arch with mcycle := s2.arch.mcycle + 1 } addr 4 PMP_R && inDramRange addr 4) =
                  (pmpAllowRange { s1.arch with mcycle := s1.arch.mcycle + 1 } addr 4 PMP_R && inDramRange addr 4) := by rw [hArch2]; rfl
      dsimp only at hCEq
      rw [hCEq]
      by_cases hC : (pmpAllowRange { s1.arch with mcycle := s1.arch.mcycle + 1 } addr 4 PMP_R && inDramRange addr 4) = true
      · dsimp only at hC
        simp only [hC, ↓reduceIte, hVce1, hVce2, hwVaultRdataBus]
        have hA : pmpAllowRange s1.arch addr 4 PMP_R = true := (Bool.and_eq_true _ _ |>.mp hC).1
        simp only [pmpAllowRange, Bool.and_eq_true] at hA
        have hR32 := lowEquiv_readU32 hEq.arch addr
          (inUCode_or_inUData_not_inVault _ (pmpAllow_stage1_umode_read s1.arch _ hPmp hU ▸ hA.1.1.1))
          (inUCode_or_inUData_not_inVault _ (pmpAllow_stage1_umode_read s1.arch _ hPmp hU ▸ hA.1.1.2))
          (inUCode_or_inUData_not_inVault _ (pmpAllow_stage1_umode_read s1.arch _ hPmp hU ▸ hA.1.2))
          (inUCode_or_inUData_not_inVault _ (pmpAllow_stage1_umode_read s1.arch _ hPmp hU ▸ hA.2))
        rw [← hR32]; apply mkOutcome_lowEquiv hEq.arch; rw [hArch2]; exact hPure _ _ _
      · dsimp only at hC
        simp only [hC, Bool.false_eq_true, ↓reduceIte]; exact mkOutcome_lowEquiv hEq.arch (lowEquiv_trapSecure hSt1Low _ _)
    | ld rd rs1 imm12 =>
      dsimp only
      simp only [hReg2]
      generalize readRegSecure { s1.arch with mcycle := s1.arch.mcycle + 1 } rs1 + imm12.signExtend 64 = addr
      have hLdEq : hwLoad64 s1 addr = hwLoad64 s2 addr := by
        unfold hwLoad64
        rw [lowEquiv_pmpAllowRange hEq.arch addr 8 PMP_R, hPrivF1, hPrivF2]
        simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        by_cases hA : pmpAllowRange s2.arch addr 8 PMP_R = true
        · simp only [hA, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          by_cases hD : inDramRange addr 8 = true
          · simp only [hD, ↓reduceIte]
            simp only [pmpAllowRange, Bool.and_eq_true] at hA
            have hNV0 := inUCode_or_inUData_not_inVault _ (pmpAllow_stage1_umode_read s2.arch _ hPmp2 hU2 ▸ hA.1.1.1.1.1.1.1)
            have hNV1 := inUCode_or_inUData_not_inVault _ (pmpAllow_stage1_umode_read s2.arch _ hPmp2 hU2 ▸ hA.1.1.1.1.1.1.2)
            have hNV2 := inUCode_or_inUData_not_inVault _ (pmpAllow_stage1_umode_read s2.arch _ hPmp2 hU2 ▸ hA.1.1.1.1.1.2)
            have hNV3 := inUCode_or_inUData_not_inVault _ (pmpAllow_stage1_umode_read s2.arch _ hPmp2 hU2 ▸ hA.1.1.1.1.2)
            have hNV4 := inUCode_or_inUData_not_inVault _ (pmpAllow_stage1_umode_read s2.arch _ hPmp2 hU2 ▸ hA.1.1.1.2)
            have hNV5 := inUCode_or_inUData_not_inVault _ (pmpAllow_stage1_umode_read s2.arch _ hPmp2 hU2 ▸ hA.1.1.2)
            have hNV6 := inUCode_or_inUData_not_inVault _ (pmpAllow_stage1_umode_read s2.arch _ hPmp2 hU2 ▸ hA.1.2)
            have hNV7 := inUCode_or_inUData_not_inVault _ (pmpAllow_stage1_umode_read s2.arch _ hPmp2 hU2 ▸ hA.2)
            rw [lowEquiv_readU64 hEq.arch addr hNV0 hNV1 hNV2 hNV3 hNV4 hNV5 hNV6 hNV7, hNV0]
            simp
          · simp [hD]
        · simp [hA]
      rw [← hLdEq]
      cases hwLoad64 s1 addr with
      | mk optVal rest =>
        cases rest with
        | mk vce rest2 =>
          cases rest2 with
          | mk vrdata macAct =>
            cases optVal
            · exact mkOutcome_lowEquiv hEq.arch (lowEquiv_trapSecure hSt1Low _ _)
            · apply mkOutcome_lowEquiv hEq.arch; rw [hArch2]; exact hPure _ _ _
    | sb rs1 rs2 imm12 =>
      dsimp only
      simp only [hReg2]
      generalize readRegSecure { s1.arch with mcycle := s1.arch.mcycle + 1 } rs1 + imm12.signExtend 64 = addr
      generalize (readRegSecure { s1.arch with mcycle := s1.arch.mcycle + 1 } rs2).extractLsb' 0 8 = b
      unfold storeByteSecure
      have hPE : pmpAllowRange { s2.arch with mcycle := s2.arch.mcycle + 1 } addr 1 PMP_W =
                 pmpAllowRange { s1.arch with mcycle := s1.arch.mcycle + 1 } addr 1 PMP_W := by rw [hArch2]; rfl
      dsimp only at hPE
      rw [hPE]
      by_cases hA : pmpAllowRange { s1.arch with mcycle := s1.arch.mcycle + 1 } addr 1 PMP_W = true
      · dsimp only at hA
        simp only [hA, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        by_cases hU0 : (addr == UART0_BASE) = true
        · simp only [hU0, ↓reduceIte, hVce1, hVce2]
          apply mkOutcome_lowEquiv hEq.arch; rw [hArch2]; exact lowEquiv_withMem _ _ hEq.arch.memNonVault
        · simp only [hU0, Bool.false_eq_true, ↓reduceIte]
          by_cases hUr : (UART0_BASE < addr && addr < UART0_BASE + 8#64) = true
          · simp only [hUr, ↓reduceIte, hVce1, hVce2]
            apply mkOutcome_lowEquiv hEq.arch; rw [hArch2]; exact lowEquiv_withMem _ _ hEq.arch.memNonVault
          · simp only [hUr, Bool.false_eq_true, ↓reduceIte]
            by_cases hD : inDram addr = true
            · simp only [hD, ↓reduceIte, hVce1, hVce2]
              apply mkOutcome_lowEquiv hEq.arch; rw [hArch2]; exact lowEquiv_withMem _ _ (lowEquiv_writeByte hEq.arch addr b)
            · simp only [hD, Bool.false_eq_true, ↓reduceIte]
              exact mkOutcome_lowEquiv hEq.arch (lowEquiv_trapSecure hSt1Low _ _)
      · dsimp only at hA
        simp only [hA, Bool.not_false, ↓reduceIte]
        exact mkOutcome_lowEquiv hEq.arch (lowEquiv_trapSecure hSt1Low _ _)
    | sh rs1 rs2 imm12 =>
      dsimp only
      simp only [hReg2]
      generalize readRegSecure { s1.arch with mcycle := s1.arch.mcycle + 1 } rs1 + imm12.signExtend 64 = addr
      generalize (readRegSecure { s1.arch with mcycle := s1.arch.mcycle + 1 } rs2).extractLsb' 0 16 = v
      have hC : (pmpAllowRange { s2.arch with mcycle := s2.arch.mcycle + 1 } addr 2 PMP_W && inDramRange addr 2) =
                (pmpAllowRange { s1.arch with mcycle := s1.arch.mcycle + 1 } addr 2 PMP_W && inDramRange addr 2) := by rw [hArch2]; rfl
      dsimp only at hC
      rw [hC]
      by_cases hc : (pmpAllowRange { s1.arch with mcycle := s1.arch.mcycle + 1 } addr 2 PMP_W && inDramRange addr 2) = true
      · dsimp only at hc
        simp only [hc, ↓reduceIte, hVce1, hVce2]
        apply mkOutcome_lowEquiv hEq.arch; rw [hArch2]; exact lowEquiv_withMem _ _ (lowEquiv_writeU16 hEq.arch addr v)
      · dsimp only at hc
        simp only [hc, Bool.false_eq_true, ↓reduceIte]
        exact mkOutcome_lowEquiv hEq.arch (lowEquiv_trapSecure hSt1Low _ _)
    | sw rs1 rs2 imm12 =>
      dsimp only
      simp only [hReg2]
      generalize readRegSecure { s1.arch with mcycle := s1.arch.mcycle + 1 } rs1 + imm12.signExtend 64 = addr
      generalize (readRegSecure { s1.arch with mcycle := s1.arch.mcycle + 1 } rs2).extractLsb' 0 32 = v
      have hC : (pmpAllowRange { s2.arch with mcycle := s2.arch.mcycle + 1 } addr 4 PMP_W && inDramRange addr 4) =
                (pmpAllowRange { s1.arch with mcycle := s1.arch.mcycle + 1 } addr 4 PMP_W && inDramRange addr 4) := by rw [hArch2]; rfl
      dsimp only at hC
      rw [hC]
      by_cases hc : (pmpAllowRange { s1.arch with mcycle := s1.arch.mcycle + 1 } addr 4 PMP_W && inDramRange addr 4) = true
      · dsimp only at hc
        simp only [hc, ↓reduceIte, hVce1, hVce2]
        apply mkOutcome_lowEquiv hEq.arch; rw [hArch2]; exact lowEquiv_withMem _ _ (lowEquiv_writeU32 hEq.arch addr v)
      · dsimp only at hc
        simp only [hc, Bool.false_eq_true, ↓reduceIte]
        exact mkOutcome_lowEquiv hEq.arch (lowEquiv_trapSecure hSt1Low _ _)
    | sd rs1 rs2 imm12 =>
      dsimp only
      simp only [hReg2]
      generalize readRegSecure { s1.arch with mcycle := s1.arch.mcycle + 1 } rs1 + imm12.signExtend 64 = addr
      generalize readRegSecure { s1.arch with mcycle := s1.arch.mcycle + 1 } rs2 = v
      have hPE : pmpAllowRange { s2.arch with mcycle := s2.arch.mcycle + 1 } addr 8 PMP_W =
                 pmpAllowRange { s1.arch with mcycle := s1.arch.mcycle + 1 } addr 8 PMP_W := by rw [hArch2]; rfl
      dsimp only at hPE
      rw [hPE]
      simp only [hPrivF1, hPrivF2, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      by_cases hA : pmpAllowRange { s1.arch with mcycle := s1.arch.mcycle + 1 } addr 8 PMP_W = true
      · dsimp only at hA
        simp only [hA, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        by_cases hD : inDramRange addr 8 = true
        · simp only [hD, ↓reduceIte, hVce1, hVce2]
          apply mkOutcome_lowEquiv hEq.arch; rw [hArch2]; exact lowEquiv_withMem _ _ (lowEquiv_writeU64 hEq.arch addr v)
        · simp only [hD, Bool.false_eq_true, ↓reduceIte]
          exact mkOutcome_lowEquiv hEq.arch (lowEquiv_trapSecure hSt1Low _ _)
      · dsimp only at hA
        simp only [hA, Bool.not_false, ↓reduceIte]
        exact mkOutcome_lowEquiv hEq.arch (lowEquiv_trapSecure hSt1Low _ _)
    | csrrw rd rs1 csr =>
      dsimp only
      have hTrEq : (s2.arch.privMode < csrMinPriv csr || csrReadOnly csr) =
                   (s1.arch.privMode < csrMinPriv csr || csrReadOnly csr) := by rw [hArch2]
      rw [hTrEq]
      by_cases hTr : (s1.arch.privMode < csrMinPriv csr || csrReadOnly csr) = true
      · simp only [hTr, ↓reduceIte]; exact mkOutcome_lowEquiv hEq.arch (lowEquiv_trapSecure hSt1Low _ _)
      · simp only [hTr, Bool.false_eq_true, ↓reduceIte]
        have hCsrEq : readSocCsr { s2.arch with mcycle := s2.arch.mcycle + 1 } s1.merasure s1.mtoggle csr =
                      readSocCsr { s1.arch with mcycle := s1.arch.mcycle + 1 } s1.merasure s1.mtoggle csr := by rw [hArch2]; rfl
        dsimp only at hCsrEq
        rw [hCsrEq, hReg2]
        exact mkOutcome_lowEquiv hEq.arch (hCsrWrite rd _ csr _)
    | csrrs rd rs1 csr =>
      dsimp only
      have hTrEq : (s2.arch.privMode < csrMinPriv csr || (rs1 != 0#5 && csrReadOnly csr)) =
                   (s1.arch.privMode < csrMinPriv csr || (rs1 != 0#5 && csrReadOnly csr)) := by rw [hArch2]
      rw [hTrEq]
      by_cases hTr : (s1.arch.privMode < csrMinPriv csr || (rs1 != 0#5 && csrReadOnly csr)) = true
      · simp only [hTr, ↓reduceIte]; exact mkOutcome_lowEquiv hEq.arch (lowEquiv_trapSecure hSt1Low _ _)
      · simp only [hTr, Bool.false_eq_true, ↓reduceIte]
        have hCsrEq : readSocCsr { s2.arch with mcycle := s2.arch.mcycle + 1 } s1.merasure s1.mtoggle csr =
                      readSocCsr { s1.arch with mcycle := s1.arch.mcycle + 1 } s1.merasure s1.mtoggle csr := by rw [hArch2]; rfl
        dsimp only at hCsrEq
        rw [hCsrEq, hReg2]
        by_cases hNz : (rs1 != 0#5) = true
        · simp only [hNz, ↓reduceIte]
          exact mkOutcome_lowEquiv hEq.arch (hCsrWrite rd _ csr _)
        · simp only [hNz, Bool.false_eq_true, ↓reduceIte]
          apply mkOutcome_lowEquiv hEq.arch; rw [hArch2]; exact hPure _ _ _
    | csrrc rd rs1 csr =>
      dsimp only
      have hTrEq : (s2.arch.privMode < csrMinPriv csr || (rs1 != 0#5 && csrReadOnly csr)) =
                   (s1.arch.privMode < csrMinPriv csr || (rs1 != 0#5 && csrReadOnly csr)) := by rw [hArch2]
      rw [hTrEq]
      by_cases hTr : (s1.arch.privMode < csrMinPriv csr || (rs1 != 0#5 && csrReadOnly csr)) = true
      · simp only [hTr, ↓reduceIte]; exact mkOutcome_lowEquiv hEq.arch (lowEquiv_trapSecure hSt1Low _ _)
      · simp only [hTr, Bool.false_eq_true, ↓reduceIte]
        have hCsrEq : readSocCsr { s2.arch with mcycle := s2.arch.mcycle + 1 } s1.merasure s1.mtoggle csr =
                      readSocCsr { s1.arch with mcycle := s1.arch.mcycle + 1 } s1.merasure s1.mtoggle csr := by rw [hArch2]; rfl
        dsimp only at hCsrEq
        rw [hCsrEq, hReg2]
        by_cases hNz : (rs1 != 0#5) = true
        · simp only [hNz, ↓reduceIte]
          exact mkOutcome_lowEquiv hEq.arch (hCsrWrite rd _ csr _)
        · simp only [hNz, Bool.false_eq_true, ↓reduceIte]
          apply mkOutcome_lowEquiv hEq.arch; rw [hArch2]; exact hPure _ _ _
    | csrrwi rd zimm csr =>
      dsimp only
      have hTrEq : (s2.arch.privMode < csrMinPriv csr || csrReadOnly csr) =
                   (s1.arch.privMode < csrMinPriv csr || csrReadOnly csr) := by rw [hArch2]
      rw [hTrEq]
      by_cases hTr : (s1.arch.privMode < csrMinPriv csr || csrReadOnly csr) = true
      · simp only [hTr, ↓reduceIte]; exact mkOutcome_lowEquiv hEq.arch (lowEquiv_trapSecure hSt1Low _ _)
      · simp only [hTr, Bool.false_eq_true, ↓reduceIte]
        have hCsrEq : readSocCsr { s2.arch with mcycle := s2.arch.mcycle + 1 } s1.merasure s1.mtoggle csr =
                      readSocCsr { s1.arch with mcycle := s1.arch.mcycle + 1 } s1.merasure s1.mtoggle csr := by rw [hArch2]; rfl
        dsimp only at hCsrEq
        rw [hCsrEq]
        exact mkOutcome_lowEquiv hEq.arch (hCsrWrite rd _ csr _)
    | csrrsi rd zimm csr =>
      dsimp only
      have hTrEq : (s2.arch.privMode < csrMinPriv csr || (zimm != 0#5 && csrReadOnly csr)) =
                   (s1.arch.privMode < csrMinPriv csr || (zimm != 0#5 && csrReadOnly csr)) := by rw [hArch2]
      rw [hTrEq]
      by_cases hTr : (s1.arch.privMode < csrMinPriv csr || (zimm != 0#5 && csrReadOnly csr)) = true
      · simp only [hTr, ↓reduceIte]; exact mkOutcome_lowEquiv hEq.arch (lowEquiv_trapSecure hSt1Low _ _)
      · simp only [hTr, Bool.false_eq_true, ↓reduceIte]
        have hCsrEq : readSocCsr { s2.arch with mcycle := s2.arch.mcycle + 1 } s1.merasure s1.mtoggle csr =
                      readSocCsr { s1.arch with mcycle := s1.arch.mcycle + 1 } s1.merasure s1.mtoggle csr := by rw [hArch2]; rfl
        dsimp only at hCsrEq
        rw [hCsrEq]
        by_cases hNz : (zimm != 0#5) = true
        · simp only [hNz, ↓reduceIte]
          exact mkOutcome_lowEquiv hEq.arch (hCsrWrite rd _ csr _)
        · simp only [hNz, Bool.false_eq_true, ↓reduceIte]
          apply mkOutcome_lowEquiv hEq.arch; rw [hArch2]; exact hPure _ _ _
    | csrrci rd zimm csr =>
      dsimp only
      have hTrEq : (s2.arch.privMode < csrMinPriv csr || (zimm != 0#5 && csrReadOnly csr)) =
                   (s1.arch.privMode < csrMinPriv csr || (zimm != 0#5 && csrReadOnly csr)) := by rw [hArch2]
      rw [hTrEq]
      by_cases hTr : (s1.arch.privMode < csrMinPriv csr || (zimm != 0#5 && csrReadOnly csr)) = true
      · simp only [hTr, ↓reduceIte]; exact mkOutcome_lowEquiv hEq.arch (lowEquiv_trapSecure hSt1Low _ _)
      · simp only [hTr, Bool.false_eq_true, ↓reduceIte]
        have hCsrEq : readSocCsr { s2.arch with mcycle := s2.arch.mcycle + 1 } s1.merasure s1.mtoggle csr =
                      readSocCsr { s1.arch with mcycle := s1.arch.mcycle + 1 } s1.merasure s1.mtoggle csr := by rw [hArch2]; rfl
        dsimp only at hCsrEq
        rw [hCsrEq]
        by_cases hNz : (zimm != 0#5) = true
        · simp only [hNz, ↓reduceIte]
          exact mkOutcome_lowEquiv hEq.arch (hCsrWrite rd _ csr _)
        · simp only [hNz, Bool.false_eq_true, ↓reduceIte]
          apply mkOutcome_lowEquiv hEq.arch; rw [hArch2]; exact hPure _ _ _
    | ecall =>
      dsimp only
      have hCeq : (if s2.arch.privMode == PRIV_U then CAUSE_ECALL_U
                   else if s2.arch.privMode == PRIV_S then CAUSE_ECALL_S else CAUSE_ECALL_M) =
                  (if s1.arch.privMode == PRIV_U then CAUSE_ECALL_U
                   else if s1.arch.privMode == PRIV_S then CAUSE_ECALL_S else CAUSE_ECALL_M) := by
        rw [hEq.arch.privMode]
      rw [hCeq]
      exact mkOutcome_lowEquiv hEq.arch (lowEquiv_trapSecure hSt1Low _ _)
    | wfi =>
      dsimp only
      have hW1 : (s1.arch.privMode == PRIV_U) = true := by rw [hU]; decide
      have hW2 : (s2.arch.privMode == PRIV_U) = true := by rw [hU2]; decide
      simp only [hW1, hW2, ↓reduceIte]
      exact mkOutcome_lowEquiv hEq.arch (lowEquiv_trapSecure hSt1Low _ _)
    | mret =>
      dsimp only
      have hM1 : (s1.arch.privMode != PRIV_M) = true := by rw [hU]; decide
      have hM2 : (s2.arch.privMode != PRIV_M) = true := by rw [hU2]; decide
      simp only [hM1, hM2, ↓reduceIte]
      exact mkOutcome_lowEquiv hEq.arch (lowEquiv_trapSecure hSt1Low _ _)
    | illegal _ =>
      dsimp only
      exact mkOutcome_lowEquiv hEq.arch (lowEquiv_trapSecure hSt1Low _ _)
    | _ =>
      dsimp only
      simp only [← hEq.arch.pc]
      apply mkOutcome_lowEquiv hEq.arch
      rw [hArch2]
      exact hPure _ _ _
  · simp only [↓reduceIte]
    have hPc : s2.arch.pc = s1.arch.pc := hEq.arch.pc.symm
    rw [hPc]
    exact mkOutcome_lowEquiv hEq.arch (lowEquiv_trapSecure hEq.arch _ _)

def Stage1PmpSocInv (s : SocState) : Prop :=
  stage1PmpActive s.arch ∧ (s.phase = .wb → stage1PmpActive s.pendingArch)

private theorem rtlStepWhileUmode_preserves_inv (s1 s2 : SocState)
    (hInv : Stage1PmpSocInv s1) (hEq : SocLowEquiv s1 s2) :
    SocLowEquiv (rtlStepWhileUmode s1) (rtlStepWhileUmode s2) ∧
    Stage1PmpSocInv (rtlStepWhileUmode s1) := by
  rcases hInv with ⟨hPmp, hPend⟩
  unfold rtlStepWhileUmode
  rw [← hEq.arch.privMode]
  by_cases hU : s1.arch.privMode = PRIV_U
  · have hEqU : (s1.arch.privMode == PRIV_U) = true := beq_iff_eq.mpr hU
    simp only [hEqU, ↓reduceIte]
    unfold rtlStep
    rw [← hEq.arch.halted, ← hEq.arch.trapped, ← hEq.phase]
    by_cases hH : (s1.arch.halted || s1.arch.trapped) = true
    · simp only [hH, ↓reduceIte]
      refine ⟨⟨hEq.arch, rfl, congrArg (· + 1) hEq.clkCount, hEq.ir, hEq.fetchFault, hEq.decOp,
               hEq.pendingArch, hEq.pendingMacK1, hEq.pendingMacK2, hEq.pendingMacMsg, hEq.pendingMacExp,
               hEq.pendingErasures, hEq.pendingToggles, hEq.pendingUartV, hEq.pendingUartB,
               hEq.macK1, hEq.macK2, hEq.macMsg, hEq.macExp, hEq.merasure, hEq.mtoggle, ?_⟩,
              ⟨hPmp, hPend⟩⟩
      simp [hEq.arch.pc, hEq.arch.privMode, hEq.arch.pmpcfg0]
    · simp only [hH, Bool.false_eq_true, ↓reduceIte]
      cases hp : s1.phase
      · -- fetch
        have hOkEq : (pmpAllowRange s1.arch s1.arch.pc 4 PMP_X && inDramRange s1.arch.pc 4) =
                     (pmpAllowRange s2.arch s2.arch.pc 4 PMP_X && inDramRange s2.arch.pc 4) := by
          rw [← hEq.arch.pc, lowEquiv_pmpAllowRange hEq.arch]
        have hIrEq : (if (pmpAllowRange s1.arch s1.arch.pc 4 PMP_X && inDramRange s1.arch.pc 4) = true
                      then readU32 s1.arch.mem s1.arch.pc else 0#32) =
                     (if (pmpAllowRange s2.arch s2.arch.pc 4 PMP_X && inDramRange s2.arch.pc 4) = true
                      then readU32 s2.arch.mem s2.arch.pc else 0#32) := by
          rw [← hOkEq, ← hEq.arch.pc]
          by_cases hOk : (pmpAllowRange s1.arch s1.arch.pc 4 PMP_X && inDramRange s1.arch.pc 4) = true
          · simp only [hOk, ↓reduceIte]
            have hA : pmpAllowRange s1.arch s1.arch.pc 4 PMP_X = true := (Bool.and_eq_true _ _ |>.mp hOk).1
            simp only [pmpAllowRange, Bool.and_eq_true] at hA
            have hNV0 := inUCode_not_inVault _ (pmpAllow_stage1_umode_exec s1.arch _ hPmp hU ▸ hA.1.1.1)
            have hNV1 := inUCode_not_inVault _ (pmpAllow_stage1_umode_exec s1.arch _ hPmp hU ▸ hA.1.1.2)
            have hNV2 := inUCode_not_inVault _ (pmpAllow_stage1_umode_exec s1.arch _ hPmp hU ▸ hA.1.2)
            have hNV3 := inUCode_not_inVault _ (pmpAllow_stage1_umode_exec s1.arch _ hPmp hU ▸ hA.2)
            exact lowEquiv_readU32 hEq.arch s1.arch.pc hNV0 hNV1 hNV2 hNV3
          · simp [hOk]
        have hU2 : s2.arch.privMode = PRIV_U := hEq.arch.privMode.symm.trans hU
        refine ⟨⟨hEq.arch, rfl, congrArg (· + 1) hEq.clkCount, hIrEq, congrArg (!·) hOkEq, hEq.decOp,
                 hEq.pendingArch, hEq.pendingMacK1, hEq.pendingMacK2, hEq.pendingMacMsg, hEq.pendingMacExp,
                 hEq.pendingErasures, hEq.pendingToggles, hEq.pendingUartV, hEq.pendingUartB,
                 hEq.macK1, hEq.macK2, hEq.macMsg, hEq.macExp, hEq.merasure, hEq.mtoggle, ?_⟩,
                ⟨hPmp, fun hC => by cases hC⟩⟩
        simp [hEq.arch.pc, hU, hU2, hEq.arch.pmpcfg0, hwVaultCe_umode, hwVaultRdataBus]
      · -- decode
        refine ⟨⟨hEq.arch, rfl, congrArg (· + 1) hEq.clkCount, hEq.ir, hEq.fetchFault, congrArg decode hEq.ir,
                 hEq.pendingArch, hEq.pendingMacK1, hEq.pendingMacK2, hEq.pendingMacMsg, hEq.pendingMacExp,
                 hEq.pendingErasures, hEq.pendingToggles, hEq.pendingUartV, hEq.pendingUartB,
                 hEq.macK1, hEq.macK2, hEq.macMsg, hEq.macExp, hEq.merasure, hEq.mtoggle, ?_⟩,
                ⟨hPmp, fun hC => by cases hC⟩⟩
        simp [hEq.arch.pc, hEq.arch.privMode, hEq.arch.pmpcfg0]
      · -- exec
        have hE := execDatapath_preserves_lowEquiv_umode s1 s2 hPmp hU hEq
        rcases hE with ⟨hPA, hK1, hK2, hM, hEx, hVce, hVwe, hVr, hVz, hMac, hUv, hUb, hEd, hTd⟩
        have hPmpNext := execDatapath_umode_preserves_stage1Pmp s1 hPmp hU
        refine ⟨⟨hEq.arch, rfl, congrArg (· + 1) hEq.clkCount, hEq.ir, hEq.fetchFault, hEq.decOp,
                 hPA, hK1, hK2, hM, hEx, hEd, hTd, hUv, hUb,
                 hEq.macK1, hEq.macK2, hEq.macMsg, hEq.macExp, hEq.merasure, hEq.mtoggle, ?_⟩,
                ⟨hPmp, fun _ => hPmpNext⟩⟩
        simp [hEq.arch.pc, hEq.arch.privMode, hEq.arch.pmpcfg0, hVce, hVwe, hVr, hVz, hMac, hUv, hUb, hEd, hTd]
      · -- wb
        refine ⟨⟨hEq.pendingArch, rfl, congrArg (· + 1) hEq.clkCount, hEq.ir, hEq.fetchFault, hEq.decOp,
                 hEq.pendingArch, hEq.pendingMacK1, hEq.pendingMacK2, hEq.pendingMacMsg, hEq.pendingMacExp,
                 hEq.pendingErasures, hEq.pendingToggles, hEq.pendingUartV, hEq.pendingUartB,
                 hEq.pendingMacK1, hEq.pendingMacK2, hEq.pendingMacMsg, hEq.pendingMacExp,
                 by rw [hEq.merasure, hEq.pendingErasures], by rw [hEq.mtoggle, hEq.pendingToggles], ?_⟩,
                ⟨hPend hp, fun hC => by cases hC⟩⟩
        simp [hEq.pendingArch.pc, hEq.pendingArch.privMode, hEq.pendingArch.pmpcfg0,
              hEq.pendingUartV, hEq.pendingUartB, hEq.pendingErasures, hEq.pendingToggles]
  · have hNeqU : (s1.arch.privMode == PRIV_U) = false := beq_false_of_ne hU
    simp only [hNeqU, Bool.false_eq_true, ↓reduceIte]
    exact ⟨hEq, ⟨hPmp, hPend⟩⟩

/-- **Headline Theorem 8 (`rtl_cycle_vault_noninterference`)**:
    **Unconditional Cycle-Accurate Wire-Level Noninterference** — across ANY `k : Nat` individual
    hardware clock cycles of ANY arbitrary untrusted U-mode binary under Stage-1 PMP, two `SocState`s
    with arbitrary distinct secrets inside the 4 KB Secret Vault (`0x8000_1000..0x8000_1FFF`) produce
    bit-for-bit identical observable hardware wires (`lastSignals`), Landauer erasure/toggle
    counters (`merasure`, `mtoggle`), registers, CSRs, UART output, and non-Vault memory. -/
theorem rtl_cycle_vault_noninterference (k : Nat) (s1 s2 : SocState)
    (hPhase : s1.phase = .fetch) (hPmp : stage1PmpActive s1.arch) (hEq : SocLowEquiv s1 s2) :
    let r1 := rtlRunUmode k s1
    let r2 := rtlRunUmode k s2
    SocLowEquiv r1 r2 ∧
    r1.lastSignals = r2.lastSignals ∧
    r1.merasure = r2.merasure ∧
    r1.mtoggle = r2.mtoggle := by
  have hInv0 : Stage1PmpSocInv s1 := ⟨hPmp, by rw [hPhase]; intro hC; cases hC⟩
  have hInd : ∀ n a b, Stage1PmpSocInv a → SocLowEquiv a b →
      SocLowEquiv (rtlRunUmode n a) (rtlRunUmode n b) := by
    intro n
    induction n with
    | zero => intro a b _ h; exact h
    | succ j ih =>
      intro a b hi h
      have hStep := rtlStepWhileUmode_preserves_inv a b hi h
      exact ih _ _ hStep.2 hStep.1
  have hFin := hInd k s1 s2 hInv0 hEq
  exact ⟨hFin, hFin.lastSignals, hFin.merasure, hFin.mtoggle⟩

end PhysProofSoC.RefinementProof
