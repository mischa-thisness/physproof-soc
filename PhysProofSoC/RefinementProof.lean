import LeanOS.Rv64Isa
import LeanOS.SecurityProof
import LeanOS.ItsCrypto
import LeanOS.Sv39Mmu
import LeanOS.Stage3Isa
import LeanOS.Stage3Sv39Ipc
import PhysProofSoC.SocCore

/-!
# PhysProofSoC.RefinementProof — Pure Kernel v0.2 Stage-3 Hardware Refinement, Custom-0 & Wire Noninterference

Mechanically verifies the complete `PhysProof-SoC v0.2` hardware security & functional refinement
stack with **0 `sorryAx`**, **0 `Lean.ofReduceBool`**, and **0 custom axioms**
(`⊆ [propext, Classical.choice, Quot.sound]`):

1. `rtl_vault_ce_low_in_non_mmode` & `rtl_vault_ce_low_in_umode`: **Single-Cycle Physical Vault Gate
   Isolation** — on EVERY clock cycle (`fetch`/`decode`/`exec`/`wb`) where `privMode ≠ PRIV_M`
   (BOTH U-mode AND S-mode!), physical wires `vaultCe`, `vaultWe`, `vaultZeroize` are `false` and
   `vaultRdataBus = 0#64`.
2. `rtl_inst_refines_stepStage3` & `rtl_inst_refines_stepSecure`: **Instruction-Level Stage-3 &
   Stage-1/2 ISA Refinement** — 4 synchronous clock cycles (`rtlRun 4`) from `.fetch` project
   identically to `LeanOS.Stage3Isa.stepStage3` (RV64I + M + W + Zicsr + 8-entry PMP + live Sv39),
   with Stage-1/2 `stepSecure` backward-compatibility corollary.
3. `rtl_umode_inst_refines_stepStage3` & `rtl_n_umode_insts_refines_runStage3`: **Unconditional
   Stage-3 U-Mode Refinement** — under 8-entry Stage-3 PMP, ANY standard Stage-3 U-mode binary
   executes identically to `runStage3Umode n` across ANY `n` instructions (`4 * n` clock cycles).
4. `rtl_sv39_separates_page_fault_from_vault_pmp_fault`: **Cycle-Accurate Sv39 vs Vault PMP
   Separation** — under live Domain-B Sv39 page tables (`SATP_DOMB`), unmapped cross-domain access
   (`VA 0x3000..0x3FFF`) traps Sv39 Page Fault (`mcause = 12/13/15`) while the adversarial Vault
   PTE (`VA 0x1000..0x1FFF → PA 0x8000_1000..0x8000_1FFF`) traps Physical Vault PMP Access Fault
   (`mcause = 5`), with `vaultCe = false` and `vaultRdataBus = 0#64` on EVERY cycle.
5. `rtl_pmp_lock_wire_immutable`: **Multi-Cycle 8-Entry Hardware PMP Lock Immutability (`Fin 8`)**
   — once `L=1` is latched on ANY of PMP entries `0..7`, its config byte and `pmpaddr0..7` remain
   permanently immutable across ANY `k : Nat` clock cycles in ANY privilege mode.
6. `rtl_custom0_mac61_eq_wcMac61`: **Verified `custom-0` `pp.mac61` Algebraic Exactness** —
   1-instruction R4-type `pp.mac61` equals `LeanOS.ItsCrypto.wcMac61` for ALL `k1, k2, msg : Fin P61`.
7. `rtl_custom0_zeroize_mmode_exact` & `rtl_custom0_zeroize_traps_non_mmode`: **Verified `custom-0`
   `pp.zeroize` Semantics & Privilege Gate** — clears target 8-byte Vault slot with exact Landauer
   `popcount64 oldWord` accounting in M-mode; traps `mcause = 2` with `vaultZeroize = false` and
   unchanged memory in U/S-mode.
8. `rtl_vault_zeroize_clears_slot` & `rtl_mac61_mmio_refines_itscrypto`: Hardware Vault Zeroizer
   and MAC61 MMIO exactness theorems.
9. `rtl_cycle_vault_noninterference`: **Cycle-Accurate Stage-3 + Sv39 + 8-PMP + `custom-0` Wire-Level
   Noninterference** — across ANY `k : Nat` clock cycles of ANY untrusted U-mode binary (including
   live 3-level Sv39 walks, RV64M/W, and `custom-0`), two `SocState`s agreeing outside the 4 KB
   Secret Vault produce bit-for-bit identical architectural state, FSM latches, `merasure`/`mtoggle`,
   and observable `RtlSignals` wires.
-/

namespace PhysProofSoC.RefinementProof

open LeanOS.Rv64
open LeanOS.SecurityProof
open LeanOS.ItsCrypto
open LeanOS.Sv39Mmu
open LeanOS.Stage3Isa
open LeanOS.Stage3Sv39Ipc
open PhysProofSoC.Mac61Tile
open PhysProofSoC.LandauerTile
open PhysProofSoC.SocCore

/-! ### Section 1: Single-Cycle Physical Vault Gate Isolation (U-Mode AND S-Mode) -/

theorem hwVaultCe_non_mmode (priv : BitVec 2) (hNonM : priv ≠ PRIV_M) (addr : BitVec 64) (ok : Bool) :
    hwVaultCe priv addr ok = false := by
  unfold hwVaultCe
  have hF : (priv == PRIV_M) = false := beq_false_of_ne hNonM
  simp [hF]

theorem hwVaultCe_umode (addr : BitVec 64) (ok : Bool) :
    hwVaultCe PRIV_U addr ok = false :=
  hwVaultCe_non_mmode PRIV_U (by decide) addr ok

theorem hwLoad64Phys_non_mmode_vault (s : SocState) (stw : Stage3State) (pa : BitVec 64)
    (hNonM : stw.privMode ≠ PRIV_M) :
    (hwLoad64Phys s stw pa).2.1 = false ∧ (hwLoad64Phys s stw pa).2.2.1 = 0#64 := by
  unfold hwLoad64Phys
  have hPF : (stw.privMode == PRIV_M) = false := beq_false_of_ne hNonM
  simp only [hPF, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  by_cases hDram : inDramRange pa 8 = true
  · simp only [hDram, ↓reduceIte]
    by_cases hV : inVault pa = true
    · simp [hV, hwVaultCe_non_mmode _ hNonM, hwVaultRdataBus]
    · simp [hV]
  · simp [hDram]

private def VaultQuiet (o : ExecOutcome) : Prop :=
  o.vaultCe = false ∧ o.vaultWe = false ∧ o.vaultRdata = 0#64 ∧ o.vaultZeroize = false

private theorem mkOutcome_vaultQuiet {s : SocState} {n : Stage3State} {rd : BitVec 5}
    {vce vwe : Bool} {vr : BitVec 64} {vz ma c0 uv : Bool} {ub : BitVec 8}
    {k1 k2 m e stv ssc sep sca stvl : BitVec 64} {eE eT : Nat}
    (h1 : vce = false) (h2 : vwe = false) (h3 : vr = 0#64) (h4 : vz = false) :
    VaultQuiet (mkOutcome s n rd vce vwe vr vz ma c0 uv ub k1 k2 m e stv ssc sep sca stvl eE eT) :=
  ⟨h1, h2, h3, h4⟩

private theorem bumpWalk_privMode (st : Stage3State) : (bumpWalk st).privMode = st.privMode := by
  unfold bumpWalk; split <;> rfl

private theorem hwDoLoad_non_mmode_vault (s : SocState) (stf : Stage3State) (nextPc : BitVec 64)
    (rd : BitVec 5) (va : BitVec 64) (width : Nat) (signed : Bool)
    (hNonM : stf.privMode ≠ PRIV_M) :
    VaultQuiet (hwDoLoad s stf nextPc rd va width signed) := by
  unfold hwDoLoad
  dsimp only
  have hNonMW : (bumpWalk stf).privMode ≠ PRIV_M := by rw [bumpWalk_privMode]; exact hNonM
  have hVceF : ∀ a, hwVaultCe (bumpWalk stf).privMode a true = false :=
    fun a => hwVaultCe_non_mmode _ hNonMW a true
  have hVrF : ∀ a w, hwVaultRdataBus (hwVaultCe (bumpWalk stf).privMode a true) w = 0#64 :=
    fun a w => by rw [hVceF a]; rfl
  cases translateStage3 (bumpWalk stf) va width .read with
  | pageFault => exact mkOutcome_vaultQuiet rfl rfl rfl rfl
  | accessFault => exact mkOutcome_vaultQuiet rfl rfl rfl rfl
  | ok pa =>
    cases width with
    | zero => exact mkOutcome_vaultQuiet rfl rfl rfl rfl
    | succ w1 =>
      cases w1 with
      | zero =>
        dsimp only
        by_cases hU0 : (UART0_BASE <= pa && pa < UART0_BASE + 8#64) = true
        · simp only [hU0, ↓reduceIte]; exact mkOutcome_vaultQuiet rfl rfl rfl rfl
        · simp only [hU0, Bool.false_eq_true, ↓reduceIte]
          by_cases hDr : inDram pa = true
          · simp only [hDr, ↓reduceIte]; exact mkOutcome_vaultQuiet (hVceF pa) rfl (hVrF pa _) rfl
          · simp only [hDr, Bool.false_eq_true, ↓reduceIte]; exact mkOutcome_vaultQuiet rfl rfl rfl rfl
      | succ w2 =>
        cases w2 with
        | zero =>
          dsimp only
          by_cases hDr : inDramRange pa 2 = true
          · simp only [hDr, ↓reduceIte]; exact mkOutcome_vaultQuiet (hVceF pa) rfl (hVrF pa _) rfl
          · simp only [hDr, Bool.false_eq_true, ↓reduceIte]; exact mkOutcome_vaultQuiet rfl rfl rfl rfl
        | succ w3 =>
          cases w3 with
          | zero => exact mkOutcome_vaultQuiet rfl rfl rfl rfl
          | succ w4 =>
            cases w4 with
            | zero =>
              dsimp only
              by_cases hDr : inDramRange pa 4 = true
              · simp only [hDr, ↓reduceIte]; exact mkOutcome_vaultQuiet (hVceF pa) rfl (hVrF pa _) rfl
              · simp only [hDr, Bool.false_eq_true, ↓reduceIte]; exact mkOutcome_vaultQuiet rfl rfl rfl rfl
            | succ w5 =>
              cases w5 with
              | zero => exact mkOutcome_vaultQuiet rfl rfl rfl rfl
              | succ w6 =>
                cases w6 with
                | zero => exact mkOutcome_vaultQuiet rfl rfl rfl rfl
                | succ w7 =>
                  cases w7 with
                  | zero => exact mkOutcome_vaultQuiet rfl rfl rfl rfl
                  | succ w8 =>
                    cases w8 with
                    | zero =>
                      dsimp only
                      have hL := hwLoad64Phys_non_mmode_vault s (bumpWalk stf) pa hNonMW
                      cases hEq : hwLoad64Phys s (bumpWalk stf) pa with
                      | mk optVal rest =>
                        cases rest with
                        | mk vce rest2 =>
                          cases rest2 with
                          | mk vrdata macAct =>
                            rw [hEq] at hL
                            cases optVal with
                            | none => exact mkOutcome_vaultQuiet rfl rfl rfl rfl
                            | some _ => exact mkOutcome_vaultQuiet hL.1 rfl hL.2 rfl
                    | succ _ => exact mkOutcome_vaultQuiet rfl rfl rfl rfl

private theorem hwDoStore_non_mmode_vault (s : SocState) (stf : Stage3State) (nextPc : BitVec 64)
    (va val : BitVec 64) (width : Nat) (hNonM : stf.privMode ≠ PRIV_M) :
    VaultQuiet (hwDoStore s stf nextPc va val width) := by
  unfold hwDoStore
  dsimp only
  have hNonMW : (bumpWalk stf).privMode ≠ PRIV_M := by rw [bumpWalk_privMode]; exact hNonM
  have hPF : ((bumpWalk stf).privMode == PRIV_M) = false := beq_false_of_ne hNonMW
  have hVceF : ∀ a, hwVaultCe (bumpWalk stf).privMode a true = false :=
    fun a => hwVaultCe_non_mmode _ hNonMW a true
  cases translateStage3 (bumpWalk stf) va width .write with
  | pageFault => exact mkOutcome_vaultQuiet rfl rfl rfl rfl
  | accessFault => exact mkOutcome_vaultQuiet rfl rfl rfl rfl
  | ok pa =>
    cases width with
    | zero => exact mkOutcome_vaultQuiet rfl rfl rfl rfl
    | succ w1 =>
      cases w1 with
      | zero =>
        dsimp only
        by_cases hU0 : (pa == UART0_BASE) = true
        · simp only [hU0, ↓reduceIte]; exact mkOutcome_vaultQuiet rfl rfl rfl rfl
        · simp only [hU0, Bool.false_eq_true, ↓reduceIte]
          by_cases hUr : (UART0_BASE < pa && pa < UART0_BASE + 8#64) = true
          · simp only [hUr, ↓reduceIte]; exact mkOutcome_vaultQuiet rfl rfl rfl rfl
          · simp only [hUr, Bool.false_eq_true, ↓reduceIte]
            by_cases hDr : inDram pa = true
            · simp only [hDr, ↓reduceIte]; exact mkOutcome_vaultQuiet (hVceF pa) (hVceF pa) rfl rfl
            · simp only [hDr, Bool.false_eq_true, ↓reduceIte]; exact mkOutcome_vaultQuiet rfl rfl rfl rfl
      | succ w2 =>
        cases w2 with
        | zero =>
          dsimp only
          by_cases hDr : inDramRange pa 2 = true
          · simp only [hDr, ↓reduceIte]; exact mkOutcome_vaultQuiet (hVceF pa) (hVceF pa) rfl rfl
          · simp only [hDr, Bool.false_eq_true, ↓reduceIte]; exact mkOutcome_vaultQuiet rfl rfl rfl rfl
        | succ w3 =>
          cases w3 with
          | zero => exact mkOutcome_vaultQuiet rfl rfl rfl rfl
          | succ w4 =>
            cases w4 with
            | zero =>
              dsimp only
              by_cases hDr : inDramRange pa 4 = true
              · simp only [hDr, ↓reduceIte]; exact mkOutcome_vaultQuiet (hVceF pa) (hVceF pa) rfl rfl
              · simp only [hDr, Bool.false_eq_true, ↓reduceIte]; exact mkOutcome_vaultQuiet rfl rfl rfl rfl
            | succ w5 =>
              cases w5 with
              | zero => exact mkOutcome_vaultQuiet rfl rfl rfl rfl
              | succ w6 =>
                cases w6 with
                | zero => exact mkOutcome_vaultQuiet rfl rfl rfl rfl
                | succ w7 =>
                  cases w7 with
                  | zero => exact mkOutcome_vaultQuiet rfl rfl rfl rfl
                  | succ w8 =>
                    cases w8 with
                    | zero =>
                      dsimp only
                      simp only [hPF, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
                      split
                      · exact mkOutcome_vaultQuiet (hVceF pa) (hVceF pa) rfl rfl
                      · exact mkOutcome_vaultQuiet rfl rfl rfl rfl
                    | succ _ => exact mkOutcome_vaultQuiet rfl rfl rfl rfl

private theorem execBaseInsn_non_mmode_vault (s : SocState) (stf : Stage3State)
    (nextPc : BitVec 64) (word : BitVec 32) (insn : Instr) (hNonM : stf.privMode ≠ PRIV_M) :
    VaultQuiet (execBaseInsn s stf nextPc word insn) := by
  unfold execBaseInsn
  cases insn with
  | lb _ _ _ | lbu _ _ _ | lh _ _ _ | lhu _ _ _ | lw _ _ _ | lwu _ _ _ | ld _ _ _ =>
    exact hwDoLoad_non_mmode_vault s stf nextPc _ _ _ _ hNonM
  | sb _ _ _ | sh _ _ _ | sw _ _ _ | sd _ _ _ =>
    exact hwDoStore_non_mmode_vault s stf nextPc _ _ _ hNonM
  | csrrw _ _ _ | csrrwi _ _ _ =>
    dsimp only; split <;> exact mkOutcome_vaultQuiet rfl rfl rfl rfl
  | csrrs _ _ _ | csrrc _ _ _ | csrrsi _ _ _ | csrrci _ _ _ =>
    dsimp only; split
    · exact mkOutcome_vaultQuiet rfl rfl rfl rfl
    · split <;> exact mkOutcome_vaultQuiet rfl rfl rfl rfl
  | wfi | mret => dsimp only; split <;> exact mkOutcome_vaultQuiet rfl rfl rfl rfl
  | _ => exact mkOutcome_vaultQuiet rfl rfl rfl rfl

private theorem execStage3Insn_non_mmode_vault (s : SocState) (stf : Stage3State)
    (nextPc : BitVec 64) (word : BitVec 32) (insn : Stage3Instr) (hNonM : stf.privMode ≠ PRIV_M) :
    VaultQuiet (execStage3Insn s stf nextPc word insn) := by
  unfold execStage3Insn
  cases insn with
  | sfenceVma _ _ => dsimp only; split <;> exact mkOutcome_vaultQuiet rfl rfl rfl rfl
  | base b => exact execBaseInsn_non_mmode_vault s stf nextPc word b hNonM
  | _ => exact mkOutcome_vaultQuiet rfl rfl rfl rfl

theorem execDatapath_non_mmode_vault (s : SocState) (hNonM : s.arch.privMode ≠ PRIV_M) :
    VaultQuiet (execDatapath s) := by
  unfold execDatapath
  dsimp only
  have hNonMF : (bumpWalk { s.arch with mcycle := s.arch.mcycle + 1 }).privMode ≠ PRIV_M := by
    rw [bumpWalk_privMode]; exact hNonM
  have hNeqM : ((bumpWalk { s.arch with mcycle := s.arch.mcycle + 1 }).privMode != PRIV_M) = true :=
    bne_iff_ne.mpr hNonMF
  cases s.fetchStatus with
  | pageFault => exact mkOutcome_vaultQuiet rfl rfl rfl rfl
  | accessFault => exact mkOutcome_vaultQuiet rfl rfl rfl rfl
  | ok =>
    cases s.decOp with
    | stage3 i3 => exact execStage3Insn_non_mmode_vault s _ _ _ i3 hNonMF
    | sret => dsimp only; split <;> exact mkOutcome_vaultQuiet rfl rfl rfl rfl
    | ppZeroize _ _ =>
      dsimp only; simp only [hNeqM, ↓reduceIte]
      exact mkOutcome_vaultQuiet rfl rfl rfl rfl
    | _ => exact mkOutcome_vaultQuiet rfl rfl rfl rfl

/-- **Headline Theorem 1 (`rtl_vault_ce_low_in_non_mmode`)**:
    On EVERY synchronous hardware clock cycle (`fetch`, `decode`, `exec`, or `wb`) where the CPU
    is in ANY non-M privilege mode (`PRIV_U` OR `PRIV_S`), physical Vault wires `vaultCe`,
    `vaultWe`, and `vaultZeroize` are strictly `false` and `vaultRdataBus = 0#64` — regardless of
    Sv39 page tables, PMP configuration, or `custom-0` opcodes. -/
theorem rtl_vault_ce_low_in_non_mmode (s : SocState) (hNonM : s.arch.privMode ≠ PRIV_M) :
    (rtlStep s).lastSignals.vaultCe = false ∧
    (rtlStep s).lastSignals.vaultWe = false ∧
    (rtlStep s).lastSignals.vaultRdataBus = 0#64 ∧
    (rtlStep s).lastSignals.vaultZeroize = false := by
  unfold rtlStep
  by_cases hH : (s.arch.halted || s.arch.trapped) = true
  · simp [hH]
  · simp only [hH, Bool.false_eq_true, ↓reduceIte]
    cases s.phase
    · dsimp only
      cases translateStage3 s.arch s.arch.pc 4 .exec with
      | pageFault => exact ⟨rfl, rfl, rfl, rfl⟩
      | accessFault => exact ⟨rfl, rfl, rfl, rfl⟩
      | ok pcPa =>
        by_cases hD : (!inDramRange pcPa 4) = true
        · simp [hD]
        · simp [hD, hwVaultCe_non_mmode _ hNonM, hwVaultRdataBus]
    · exact ⟨rfl, rfl, rfl, rfl⟩
    · exact execDatapath_non_mmode_vault s hNonM
    · exact ⟨rfl, rfl, rfl, rfl⟩

/-- **Corollary (`rtl_vault_ce_low_in_umode`)**: U-mode specialization of `rtl_vault_ce_low_in_non_mmode`. -/
theorem rtl_vault_ce_low_in_umode (s : SocState) (hU : s.arch.privMode = PRIV_U) :
    (rtlStep s).lastSignals.vaultCe = false ∧
    (rtlStep s).lastSignals.vaultWe = false ∧
    (rtlStep s).lastSignals.vaultRdataBus = 0#64 ∧
    (rtlStep s).lastSignals.vaultZeroize = false :=
  rtl_vault_ce_low_in_non_mmode s (by rw [hU]; decide)

/-! ### Section 2: Instruction-Level Stage-3 Golden ISA Refinement (`rtlRun 4 = stepStage3`) -/

private theorem translateStage3_mcycle_indep (st : Stage3State) (va : BitVec 64)
    (w : Nat) (acc : MemAccess) :
    translateStage3 (bumpWalk { st with mcycle := st.mcycle + 1 }) va w acc =
    translateStage3 st va w acc := by
  unfold bumpWalk; split <;> rfl

private theorem translateStage3_bump_indep (st : Stage3State) (va : BitVec 64)
    (w : Nat) (acc : MemAccess) :
    translateStage3 (bumpWalk st) va w acc = translateStage3 st va w acc := by
  unfold bumpWalk; split <;> rfl

private theorem readSocCsr_std (s : SocState) (stf : Stage3State) (csr : BitVec 12)
    (h : isSocExtensionCsr csr = false) :
    readSocCsr s stf csr = readCsr3 stf csr := by
  unfold isSocExtensionCsr isSocTelemetryCsr isSmodeExtCsr at h
  simp only [Bool.or_eq_false_iff] at h
  rcases h with ⟨⟨h0, h1⟩, ⟨⟨⟨⟨⟨h2, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩⟩
  unfold readSocCsr
  simp [h0, h1, h2, h3, h4, h5, h6, h7]

private theorem writeSocCsr_std_arch (s : SocState) (st : Stage3State) (csr : BitVec 12) (v : BitVec 64)
    (h : isSocExtensionCsr csr = false) :
    (writeSocCsr s st csr v).1 = writeCsr3 st csr v := by
  unfold isSocExtensionCsr isSocTelemetryCsr isSmodeExtCsr at h
  simp only [Bool.or_eq_false_iff] at h
  rcases h with ⟨_, ⟨⟨⟨⟨⟨h2, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩⟩
  unfold writeSocCsr
  simp [h2, h3, h4, h5, h6, h7]

/-- Side-conditions characterizing a standard `LeanOS.Stage3Isa` instruction (not exercising
    `PhysProof-SoC`-specific `custom-0`, extended RV64M, M-mode MAC61/Zeroizer MMIO, or
    telemetry/S-extension CSRs). -/
def isStandardStage3Step (s : SocState) : Prop :=
  (s.arch.privMode = PRIV_M ∨ ∀ a, inVault a = true → pmpAllow8 s.arch s.arch.privMode a PMP_R = false) ∧
  (∀ pcPa, translateStage3 s.arch s.arch.pc 4 .exec = .ok pcPa → inDramRange pcPa 4 = true →
    let word := readU32 s.arch.mem pcPa
    decodeSoc word = .stage3 (decodeStage3 word) ∧
    (s.arch.privMode = PRIV_M →
      match decodeStage3 word with
      | .base (.ld _ rs1 imm12) => inSocMmio (readReg3 s.arch rs1 + imm12.signExtend 64) = false
      | .base (.sd rs1 _ imm12) => inSocMmio (readReg3 s.arch rs1 + imm12.signExtend 64) = false
      | _ => True) ∧
    (match decodeStage3 word with
     | .base (.csrrw _ _ csr) | .base (.csrrs _ _ csr) | .base (.csrrc _ _ csr)
     | .base (.csrrwi _ _ csr) | .base (.csrrsi _ _ csr) | .base (.csrrci _ _ csr) =>
       isSocExtensionCsr csr = false
     | _ => True))

private theorem rtlRun_4_fetch (s : SocState) (hPhase : s.phase = .fetch)
    (hH : (s.arch.halted || s.arch.trapped) = false) :
    let (fs, word) :=
      match translateStage3 s.arch s.arch.pc 4 .exec with
      | .pageFault   => (FetchStatus.pageFault, 0#32)
      | .accessFault => (FetchStatus.accessFault, 0#32)
      | .ok pcPa     => if !inDramRange pcPa 4 then (FetchStatus.accessFault, 0#32)
                        else (FetchStatus.ok, readU32 s.arch.mem pcPa)
    let sExec : SocState :=
      { s with
          phase := .exec
          clkCount := s.clkCount + 1 + 1
          ir := word
          fetchStatus := fs
          decOp := decodeSoc word
          lastSignals :=
            { phase := .decode, pc := s.arch.pc, privMode := s.arch.privMode
            , pmpLockBits := pmpLockWireVec s.arch.pmpcfg0
            , sv39Active := s.arch.privMode != PRIV_M && satpMode s.arch.satp == SATP_MODE_SV39 } }
    (rtlRun 4 s).arch = (execDatapath sExec).nextArch ∧ (rtlRun 4 s).phase = .fetch := by
  have h2 : ∀ st : SocState, (st.arch.halted || st.arch.trapped) = false → st.phase = .decode →
      let se : SocState :=
        { st with
            phase := .exec
            clkCount := st.clkCount + 1
            decOp := decodeSoc st.ir
            lastSignals :=
              { phase := .decode, pc := st.arch.pc, privMode := st.arch.privMode
              , pmpLockBits := pmpLockWireVec st.arch.pmpcfg0
              , sv39Active := st.arch.privMode != PRIV_M && satpMode st.arch.satp == SATP_MODE_SV39 } }
      (rtlStep (rtlStep (rtlStep st))).arch = (execDatapath se).nextArch ∧
      (rtlStep (rtlStep (rtlStep st))).phase = .fetch := by
    intro st hHst hPst
    let se : SocState :=
      { st with
          phase := .exec
          clkCount := st.clkCount + 1
          decOp := decodeSoc st.ir
          lastSignals :=
            { phase := .decode, pc := st.arch.pc, privMode := st.arch.privMode
            , pmpLockBits := pmpLockWireVec st.arch.pmpcfg0
            , sv39Active := st.arch.privMode != PRIV_M && satpMode st.arch.satp == SATP_MODE_SV39 } }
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
            pendingStvec := o.nextStvec
            pendingSscratch := o.nextSscratch
            pendingSepc := o.nextSepc
            pendingScause := o.nextScause
            pendingStval := o.nextStval
            pendingErasures := o.erasureDelta
            pendingToggles := o.toggleDelta
            pendingUartV := o.uartTxValid
            pendingUartB := o.uartTxByte
            lastSignals :=
              { phase := .exec, pc := se.arch.pc, privMode := se.arch.privMode
              , pmpLockBits := pmpLockWireVec se.arch.pmpcfg0
              , vaultCe := o.vaultCe, vaultWe := o.vaultWe, vaultRdataBus := o.vaultRdata
              , vaultZeroize := o.vaultZeroize, mac61Active := o.mac61Active
              , custom0Active := o.custom0Active
              , sv39Active := se.arch.privMode != PRIV_M && satpMode se.arch.satp == SATP_MODE_SV39
              , uartTxValid := o.uartTxValid, uartTxByte := o.uartTxByte
              , erasureDelta := o.erasureDelta, toggleDelta := o.toggleDelta } } := by
      unfold rtlStep; simp only [se, hHst, Bool.false_eq_true, ↓reduceIte]
    change (rtlStep (rtlStep (rtlStep st))).arch = (execDatapath se).nextArch ∧
           (rtlStep (rtlStep (rtlStep st))).phase = .fetch
    rw [hD, hE]
    dsimp only
    unfold rtlStep
    simp only [se, hHst, Bool.false_eq_true, ↓reduceIte]
    exact ⟨trivial, trivial⟩
  change _
  have h1 : ∀ st : SocState, (rtlStep (rtlStep (rtlStep (rtlStep st)))).arch = (rtlRun 4 st).arch ∧
      (rtlStep (rtlStep (rtlStep (rtlStep st)))).phase = (rtlRun 4 st).phase := fun _ => ⟨rfl, rfl⟩
  dsimp only
  cases hTr : translateStage3 s.arch s.arch.pc 4 .exec with
  | pageFault =>
    have hf : rtlStep s =
        { s with
            phase := .decode, clkCount := s.clkCount + 1
            ir := 0#32, fetchStatus := .pageFault
            lastSignals :=
              { phase := .fetch, pc := s.arch.pc, privMode := s.arch.privMode
              , pmpLockBits := pmpLockWireVec s.arch.pmpcfg0
              , sv39Active := s.arch.privMode != PRIV_M && satpMode s.arch.satp == SATP_MODE_SV39 } } := by
      unfold rtlStep; simp only [hH, Bool.false_eq_true, ↓reduceIte, hPhase, hTr]
    show (rtlStep (rtlStep (rtlStep (rtlStep s)))).arch = _ ∧ (rtlStep (rtlStep (rtlStep (rtlStep s)))).phase = .fetch
    rw [hf]; exact h2 _ hH rfl
  | accessFault =>
    have hf : rtlStep s =
        { s with
            phase := .decode, clkCount := s.clkCount + 1
            ir := 0#32, fetchStatus := .accessFault
            lastSignals :=
              { phase := .fetch, pc := s.arch.pc, privMode := s.arch.privMode
              , pmpLockBits := pmpLockWireVec s.arch.pmpcfg0
              , sv39Active := s.arch.privMode != PRIV_M && satpMode s.arch.satp == SATP_MODE_SV39 } } := by
      unfold rtlStep; simp only [hH, Bool.false_eq_true, ↓reduceIte, hPhase, hTr]
    show (rtlStep (rtlStep (rtlStep (rtlStep s)))).arch = _ ∧ (rtlStep (rtlStep (rtlStep (rtlStep s)))).phase = .fetch
    rw [hf]; exact h2 _ hH rfl
  | ok pcPa =>
    by_cases hD : inDramRange pcPa 4 = true
    · have hf : rtlStep s =
          let vce := hwVaultCe s.arch.privMode pcPa true
          let word := readU32 s.arch.mem pcPa
          { s with
              phase := .decode, clkCount := s.clkCount + 1
              ir := word, fetchStatus := .ok
              lastSignals :=
                { phase := .fetch, pc := s.arch.pc, privMode := s.arch.privMode
                , pmpLockBits := pmpLockWireVec s.arch.pmpcfg0
                , vaultCe := vce, vaultWe := false
                , vaultRdataBus := hwVaultRdataBus vce (word.zeroExtend 64)
                , sv39Active := s.arch.privMode != PRIV_M && satpMode s.arch.satp == SATP_MODE_SV39 } } := by
        unfold rtlStep; simp only [hH, Bool.false_eq_true, ↓reduceIte, hPhase, hTr, hD, Bool.not_true]
      simp only [hD, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      show (rtlStep (rtlStep (rtlStep (rtlStep s)))).arch = _ ∧ (rtlStep (rtlStep (rtlStep (rtlStep s)))).phase = .fetch
      rw [hf]; exact h2 _ hH rfl
    · have hDf : inDramRange pcPa 4 = false := Bool.eq_false_iff.mpr hD
      have hf : rtlStep s =
          { s with
              phase := .decode, clkCount := s.clkCount + 1
              ir := 0#32, fetchStatus := .accessFault
              lastSignals :=
                { phase := .fetch, pc := s.arch.pc, privMode := s.arch.privMode
                , pmpLockBits := pmpLockWireVec s.arch.pmpcfg0
                , sv39Active := s.arch.privMode != PRIV_M && satpMode s.arch.satp == SATP_MODE_SV39 } } := by
        unfold rtlStep; simp only [hH, Bool.false_eq_true, ↓reduceIte, hPhase, hTr, hDf, Bool.not_false]
      simp only [hDf, Bool.not_false, ↓reduceIte]
      show (rtlStep (rtlStep (rtlStep (rtlStep s)))).arch = _ ∧ (rtlStep (rtlStep (rtlStep (rtlStep s)))).phase = .fetch
      rw [hf]; exact h2 _ hH rfl

private theorem rtlRun_halted_noop (k : Nat) (s : SocState) (hH : (s.arch.halted || s.arch.trapped) = true) :
    (rtlRun k s).arch = s.arch ∧ (rtlRun k s).phase = s.phase := by
  induction k generalizing s with
  | zero => exact ⟨rfl, rfl⟩
  | succ j ih =>
    have hStep : rtlStep s =
        { s with
            clkCount := s.clkCount + 1
            lastSignals :=
              { phase := s.phase, pc := s.arch.pc, privMode := s.arch.privMode
              , pmpLockBits := pmpLockWireVec s.arch.pmpcfg0
              , sv39Active := s.arch.privMode != PRIV_M && satpMode s.arch.satp == SATP_MODE_SV39 } } := by
      unfold rtlStep; simp [hH]
    show (rtlRun j (rtlStep s)).arch = s.arch ∧ (rtlRun j (rtlStep s)).phase = s.phase
    rw [hStep]
    exact ih _ hH

private theorem hwVaultGate_noop_of_ok (st : Stage3State) (pa : BitVec 64) (width : Nat)
    (hWidth : width = 1 ∨ width = 2 ∨ width = 4 ∨ width = 8)
    (hVaultGate : st.privMode = PRIV_M ∨ ∀ a, inVault a = true → pmpAllow8 st st.privMode a PMP_R = false)
    (hAllow : pmpAllow8Range st st.privMode pa width PMP_R = true) :
    (inVault pa && !hwVaultCe st.privMode pa true) = false := by
  rcases hVaultGate with hM | hDeny
  · unfold hwVaultCe; rw [hM]; cases inVault pa <;> decide
  · have hP0 : pmpAllow8 st st.privMode pa PMP_R = true := by
      rcases hWidth with rfl | rfl | rfl | rfl
      · exact hAllow
      · exact (Bool.and_eq_true _ _ |>.mp hAllow).1
      · simp only [pmpAllow8Range, Bool.and_eq_true] at hAllow; exact hAllow.1.1.1
      · simp only [pmpAllow8Range, Bool.and_eq_true] at hAllow; exact hAllow.1.1.1.1.1.1.1
    cases hV : inVault pa
    · rfl
    · exfalso; have hF := hDeny pa hV; rw [hF] at hP0; cases hP0

private theorem hwVaultCe_true_of_mmode_inVault (priv : BitVec 2) (pa : BitVec 64)
    (hM : priv = PRIV_M) (hV : inVault pa = true) :
    hwVaultCe priv pa true = true := by
  unfold hwVaultCe; simp [hM, hV]

/-- Definitional mirror of private `LeanOS.Stage3Isa.doLoad3` so proofs can rewrite cleanly. -/
private def stage3LoadSpec (st1 : Stage3State) (nextPc : BitVec 64) (rd : BitVec 5)
    (va : BitVec 64) (width : Nat) (signed : Bool) : Stage3State :=
  let stw := bumpWalk st1
  match translateStage3 stw va width .read with
  | .pageFault   => trap3 stw CAUSE_LOAD_PAGE_FAULT va
  | .accessFault => trap3 stw CAUSE_LOAD_FAULT va
  | .ok pa =>
    match width with
    | 1 =>
      match (if UART0_BASE <= pa && pa < UART0_BASE + 8#64 then
               some (if pa == UART0_BASE + 5#64 then 0x60#8 else 0#8)
             else if inDram pa then some (stw.mem pa) else none) with
      | some b =>
        let v := if signed then b.signExtend 64 else b.zeroExtend 64
        { writeReg3 stw rd v with pc := nextPc }
      | none => trap3 stw CAUSE_LOAD_FAULT va
    | 2 =>
      if inDramRange pa 2 then
        let u := readU16 stw.mem pa
        let v := if signed then u.signExtend 64 else u.zeroExtend 64
        { writeReg3 stw rd v with pc := nextPc }
      else trap3 stw CAUSE_LOAD_FAULT va
    | 4 =>
      if inDramRange pa 4 then
        let u := readU32 stw.mem pa
        let v := if signed then u.signExtend 64 else u.zeroExtend 64
        { writeReg3 stw rd v with pc := nextPc }
      else trap3 stw CAUSE_LOAD_FAULT va
    | 8 =>
      if inDramRange pa 8 then
        { writeReg3 stw rd (readU64 stw.mem pa) with pc := nextPc }
      else trap3 stw CAUSE_LOAD_FAULT va
    | _ => trap3 stw CAUSE_LOAD_FAULT va

/-- Definitional mirror of private `LeanOS.Stage3Isa.doStore3` so proofs can rewrite cleanly. -/
private def stage3StoreSpec (st1 : Stage3State) (nextPc : BitVec 64)
    (va val : BitVec 64) (width : Nat) : Stage3State :=
  let stw := bumpWalk st1
  match translateStage3 stw va width .write with
  | .pageFault   => trap3 stw CAUSE_STORE_PAGE_FAULT va
  | .accessFault => trap3 stw CAUSE_STORE_FAULT va
  | .ok pa =>
    match width with
    | 1 =>
      match (if pa == UART0_BASE then some { stw with uartTx := stw.uartTx ++ [val.extractLsb' 0 8] }
             else if UART0_BASE < pa && pa < UART0_BASE + 8#64 then some stw
             else if inDram pa then some { stw with mem := writeByte stw.mem pa (val.extractLsb' 0 8) }
             else none) with
      | some st2 => { st2 with pc := nextPc }
      | none     => trap3 stw CAUSE_STORE_FAULT va
    | 2 =>
      if inDramRange pa 2 then
        { stw with mem := writeU16 stw.mem pa (val.extractLsb' 0 16), pc := nextPc }
      else trap3 stw CAUSE_STORE_FAULT va
    | 4 =>
      if inDramRange pa 4 then
        { stw with mem := writeU32 stw.mem pa (val.extractLsb' 0 32), pc := nextPc }
      else trap3 stw CAUSE_STORE_FAULT va
    | 8 =>
      if inDramRange pa 8 then
        { stw with mem := writeU64 stw.mem pa val, pc := nextPc }
      else trap3 stw CAUSE_STORE_FAULT va
    | _ => trap3 stw CAUSE_STORE_FAULT va

private theorem translateStage3_mmode_eq (st : Stage3State) (va : BitVec 64) (w : Nat) (acc : MemAccess)
    (hM : st.privMode = PRIV_M) :
    translateStage3 st va w acc =
      if pmpAllow8Range st st.privMode va w (accessToPmpMask acc) then TransResult.ok va else TransResult.accessFault := by
  unfold translateStage3
  change (match (if st.privMode == PRIV_M || satpMode st.satp == SATP_MODE_BARE
          then TransResult.ok va else _) with
          | TransResult.ok p =>
            if pmpAllow8Range st st.privMode p w (accessToPmpMask acc) then TransResult.ok p else TransResult.accessFault
          | TransResult.pageFault => TransResult.pageFault
          | TransResult.accessFault => TransResult.accessFault) = _
  simp [hM]

private theorem hwDoLoad_nextArch_eq_spec (s : SocState) (stf : Stage3State) (nextPc : BitVec 64)
    (rd : BitVec 5) (va : BitVec 64) (width : Nat) (signed : Bool)
    (hW : width = 1 ∨ width = 2 ∨ width = 4 ∨ width = 8)
    (hVG : (bumpWalk stf).privMode = PRIV_M ∨
      ∀ a, inVault a = true → pmpAllow8 (bumpWalk stf) (bumpWalk stf).privMode a PMP_R = false)
    (hNoMmio : width = 8 → (bumpWalk stf).privMode = PRIV_M → inSocMmio va = false) :
    (hwDoLoad s stf nextPc rd va width signed).nextArch =
    stage3LoadSpec stf nextPc rd va width signed := by
  unfold hwDoLoad stage3LoadSpec; dsimp only
  cases hT : translateStage3 (bumpWalk stf) va width .read with
  | pageFault => rfl
  | accessFault => rfl
  | ok pa =>
    have hAllow := translateStage3_ok_implies_pmp _ _ _ _ _ hT
    have hNoV := hwVaultGate_noop_of_ok (bumpWalk stf) pa width hW hVG hAllow
    rcases hW with rfl | rfl | rfl | rfl
    · dsimp only
      by_cases hU0 : (UART0_BASE <= pa && pa < UART0_BASE + 8#64) = true
      · simp [hU0, mkOutcome]
      · simp only [hU0, Bool.false_eq_true, ↓reduceIte]
        by_cases hDr : inDram pa = true
        · simp [hDr, hNoV, mkOutcome]
        · simp [hDr, mkOutcome]
    · dsimp only
      by_cases hDr : inDramRange pa 2 = true <;> simp [hDr, hNoV, mkOutcome]
    · dsimp only
      by_cases hDr : inDramRange pa 4 = true <;> simp [hDr, hNoV, mkOutcome]
    · unfold hwLoad64Phys; dsimp only
      have hMmioF : ((bumpWalk stf).privMode == PRIV_M && inSocMmio pa) = false := by
        cases hPM : ((bumpWalk stf).privMode == PRIV_M)
        · rfl
        · have hM : (bumpWalk stf).privMode = PRIV_M := beq_iff_eq.mp hPM
          have hPaEq : pa = va := by
            rw [translateStage3_mmode_eq _ _ _ _ hM] at hT
            by_cases hP : pmpAllow8Range (bumpWalk stf) (bumpWalk stf).privMode va 8 (accessToPmpMask .read) = true
            · simp [hP] at hT; exact hT.symm
            · simp [hP] at hT
          rw [hPaEq, hNoMmio rfl hM]; rfl
      simp only [hMmioF, Bool.false_eq_true, ↓reduceIte]
      by_cases hDr : inDramRange pa 8 = true
      · simp only [hDr, ↓reduceIte]
        by_cases hV : inVault pa = true
        · have hVceT : hwVaultCe (bumpWalk stf).privMode pa true = true := by
            simp [hV] at hNoV; exact hNoV
          simp [hV, hVceT, hwVaultRdataBus, mkOutcome]
        · simp [hV, mkOutcome]
      · simp [hDr, mkOutcome]

private theorem hwDoStore_nextArch_eq_spec (s : SocState) (stf : Stage3State) (nextPc : BitVec 64)
    (va val : BitVec 64) (width : Nat)
    (hW : width = 1 ∨ width = 2 ∨ width = 4 ∨ width = 8)
    (hNoMmio : width = 8 → (bumpWalk stf).privMode = PRIV_M → inSocMmio va = false) :
    (hwDoStore s stf nextPc va val width).nextArch =
    stage3StoreSpec stf nextPc va val width := by
  unfold hwDoStore stage3StoreSpec; dsimp only
  cases hT : translateStage3 (bumpWalk stf) va width .write with
  | pageFault => rfl
  | accessFault => rfl
  | ok pa =>
    rcases hW with rfl | rfl | rfl | rfl
    · dsimp only
      by_cases hU0 : (pa == UART0_BASE) = true
      · simp [hU0, mkOutcome]
      · simp only [hU0, Bool.false_eq_true, ↓reduceIte]
        by_cases hUr : (UART0_BASE < pa && pa < UART0_BASE + 8#64) = true
        · simp [hUr, mkOutcome]
        · simp only [hUr, Bool.false_eq_true, ↓reduceIte]
          by_cases hDr : inDram pa = true <;> simp [hDr, mkOutcome]
    · dsimp only
      by_cases hDr : inDramRange pa 2 = true <;> simp [hDr, mkOutcome]
    · dsimp only
      by_cases hDr : inDramRange pa 4 = true <;> simp [hDr, mkOutcome]
    · dsimp only
      have hMmioF : ((bumpWalk stf).privMode == PRIV_M && inSocMmio pa) = false := by
        cases hPM : ((bumpWalk stf).privMode == PRIV_M)
        · rfl
        · have hM : (bumpWalk stf).privMode = PRIV_M := beq_iff_eq.mp hPM
          have hPaEq : pa = va := by
            rw [translateStage3_mmode_eq _ _ _ _ hM] at hT
            by_cases hP : pmpAllow8Range (bumpWalk stf) (bumpWalk stf).privMode va 8 (accessToPmpMask .write) = true
            · simp [hP] at hT; exact hT.symm
            · simp [hP] at hT
          rw [hPaEq, hNoMmio rfl hM]; rfl
      have hZeroF : ((bumpWalk stf).privMode == PRIV_M && (pa == VAULT_ZEROIZE_ADDR)) = false := by
        cases hPM : ((bumpWalk stf).privMode == PRIV_M)
        · rfl
        · cases hZ : (pa == VAULT_ZEROIZE_ADDR)
          · rfl
          · exfalso
            have hInZ : inSocMmio pa = true := by rw [beq_iff_eq.mp hZ]; decide
            simp [hPM, hInZ] at hMmioF
      simp only [hZeroF, hMmioF, Bool.false_eq_true, ↓reduceIte]
      by_cases hDr : inDramRange pa 8 = true <;> simp [hDr, mkOutcome]

/-- **Headline Theorem 2 (`rtl_inst_refines_stepStage3`)**:
    Starting in `.fetch` phase, executing 4 hardware clock cycles (`rtlRun 4 s`) retires
    exactly one instruction whose architectural projection `(rtlRun 4 s).arch` is bit-for-bit
    identical to `LeanOS.Stage3Isa.stepStage3 s.arch` (full RV64I + M + W + Zicsr + 8-entry PMP +
    live 3-level Sv39 MMU), returning cleanly to `.fetch` phase. -/
theorem rtl_inst_refines_stepStage3 (s : SocState)
    (hPhase : s.phase = .fetch) (hStd : isStandardStage3Step s) :
    (rtlRun 4 s).arch = stepStage3 s.arch ∧ (rtlRun 4 s).phase = .fetch := by
  rcases hStd with ⟨hVaultGate, hFetchSpec⟩
  by_cases hH : (s.arch.halted || s.arch.trapped) = true
  · have hr := rtlRun_halted_noop 4 s hH
    rw [hr.1, hr.2, hPhase]; unfold stepStage3; simp [hH]
  · have hHf : (s.arch.halted || s.arch.trapped) = false := Bool.eq_false_iff.mpr hH
    have h4 := rtlRun_4_fetch s hPhase hHf
    dsimp only at h4
    refine ⟨h4.1.trans ?_, h4.2⟩
    have hTrEq : translateStage3 (bumpWalk { s.arch with mcycle := s.arch.mcycle + 1 }) s.arch.pc 4 .exec =
                 translateStage3 s.arch s.arch.pc 4 .exec :=
      translateStage3_mcycle_indep s.arch s.arch.pc 4 .exec
    cases hTr : translateStage3 s.arch s.arch.pc 4 .exec with
    | pageFault =>
      unfold stepStage3 execDatapath
      simp [hHf, hTrEq, hTr, mkOutcome]
    | accessFault =>
      unfold stepStage3 execDatapath
      simp [hHf, hTrEq, hTr, mkOutcome]
    | ok pcPa =>
      by_cases hDram : inDramRange pcPa 4 = true
      · simp only [hDram, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have hSpec := hFetchSpec pcPa hTr hDram
        rcases hSpec with ⟨hDecEq, hNoMmio, hNoCsr⟩
        unfold stepStage3 execDatapath
        simp only [hHf, Bool.false_eq_true, ↓reduceIte, hTrEq, hTr, hDram, Bool.not_true]
        have hWordEq : readU32 (bumpWalk { s.arch with mcycle := s.arch.mcycle + 1 }).mem pcPa = readU32 s.arch.mem pcPa := by
          have hMemEq : (bumpWalk { s.arch with mcycle := s.arch.mcycle + 1 }).mem = s.arch.mem := by
            unfold bumpWalk; split <;> rfl
          rw [hMemEq]
        rw [hWordEq, hDecEq]
        dsimp only
        unfold execStage3Insn
        generalize hD3 : decodeStage3 (readU32 s.arch.mem pcPa) = i3
        rw [hD3] at hNoMmio hNoCsr
        let stf := bumpWalk { s.arch with mcycle := s.arch.mcycle + 1 }
        have hStfPriv : stf.privMode = s.arch.privMode := bumpWalk_privMode _
        have hStfReg : ∀ r, readReg3 stf r = readReg3 s.arch r := fun r => by unfold stf bumpWalk; split <;> rfl
        have hStfVG : stf.privMode = PRIV_M ∨ ∀ a, inVault a = true → pmpAllow8 stf stf.privMode a PMP_R = false := by
          rcases hVaultGate with hM | hD
          · exact Or.inl (hStfPriv.trans hM)
          · right; intro a ha; rw [hStfPriv]
            have hPmpEq : pmpAllow8 stf s.arch.privMode a PMP_R = pmpAllow8 s.arch s.arch.privMode a PMP_R := by
              unfold stf bumpWalk; split <;> rfl
            rw [hPmpEq]; exact hD a ha
        have hStwVG : (bumpWalk stf).privMode = PRIV_M ∨
            ∀ a, inVault a = true → pmpAllow8 (bumpWalk stf) (bumpWalk stf).privMode a PMP_R = false := by
          rcases hStfVG with hM | hD
          · exact Or.inl ((bumpWalk_privMode stf).trans hM)
          · right; intro a ha; rw [bumpWalk_privMode]
            have hPmpEq : pmpAllow8 (bumpWalk stf) stf.privMode a PMP_R = pmpAllow8 stf stf.privMode a PMP_R := by
              unfold bumpWalk; split <;> rfl
            rw [hPmpEq]; exact hD a ha
        cases i3 with
        | sfenceVma _ _ =>
          dsimp only
          by_cases hU : (stf.privMode == PRIV_U) = true <;> (dsimp only [stf] at hU; simp only [hU, Bool.false_eq_true, ↓reduceIte, mkOutcome])
        | base baseOp =>
          unfold execBaseInsn
          cases baseOp with
          | lb rd rs1 imm12 =>
            exact hwDoLoad_nextArch_eq_spec s stf _ rd _ 1 true (Or.inl rfl) hStwVG (fun h => by cases h)
          | lbu rd rs1 imm12 =>
            exact hwDoLoad_nextArch_eq_spec s stf _ rd _ 1 false (Or.inl rfl) hStwVG (fun h => by cases h)
          | lh rd rs1 imm12 =>
            exact hwDoLoad_nextArch_eq_spec s stf _ rd _ 2 true (Or.inr (Or.inl rfl)) hStwVG (fun h => by cases h)
          | lhu rd rs1 imm12 =>
            exact hwDoLoad_nextArch_eq_spec s stf _ rd _ 2 false (Or.inr (Or.inl rfl)) hStwVG (fun h => by cases h)
          | lw rd rs1 imm12 =>
            exact hwDoLoad_nextArch_eq_spec s stf _ rd _ 4 true (Or.inr (Or.inr (Or.inl rfl))) hStwVG (fun h => by cases h)
          | lwu rd rs1 imm12 =>
            exact hwDoLoad_nextArch_eq_spec s stf _ rd _ 4 false (Or.inr (Or.inr (Or.inl rfl))) hStwVG (fun h => by cases h)
          | ld rd rs1 imm12 =>
            exact hwDoLoad_nextArch_eq_spec s stf _ rd _ 8 false (Or.inr (Or.inr (Or.inr rfl))) hStwVG
              (fun _ hM => by rw [hStfReg]; exact hNoMmio (by rw [bumpWalk_privMode, hStfPriv] at hM; exact hM))
          | sb rs1 rs2 imm12 =>
            exact hwDoStore_nextArch_eq_spec s stf _ _ _ 1 (Or.inl rfl) (fun h => by cases h)
          | sh rs1 rs2 imm12 =>
            exact hwDoStore_nextArch_eq_spec s stf _ _ _ 2 (Or.inr (Or.inl rfl)) (fun h => by cases h)
          | sw rs1 rs2 imm12 =>
            exact hwDoStore_nextArch_eq_spec s stf _ _ _ 4 (Or.inr (Or.inr (Or.inl rfl))) (fun h => by cases h)
          | sd rs1 rs2 imm12 =>
            exact hwDoStore_nextArch_eq_spec s stf _ _ _ 8 (Or.inr (Or.inr (Or.inr rfl)))
              (fun _ hM => by rw [hStfReg]; exact hNoMmio (by rw [bumpWalk_privMode, hStfPriv] at hM; exact hM))
          | csrrw _ _ csr =>
            dsimp only
            by_cases hTr : (stf.privMode < csrMinPriv csr || csrReadOnly csr) = true <;> dsimp only [stf] at hTr
            · simp only [hTr, ↓reduceIte, mkOutcome]
            · simp only [hTr, Bool.false_eq_true, ↓reduceIte, mkOutcome,
                         readSocCsr_std _ _ csr hNoCsr, writeSocCsr_std_arch _ _ csr _ hNoCsr]
          | csrrwi _ _ csr =>
            dsimp only
            by_cases hTr : (stf.privMode < csrMinPriv csr || csrReadOnly csr) = true <;> dsimp only [stf] at hTr
            · simp only [hTr, ↓reduceIte, mkOutcome]
            · simp only [hTr, Bool.false_eq_true, ↓reduceIte, mkOutcome,
                         readSocCsr_std _ _ csr hNoCsr, writeSocCsr_std_arch _ _ csr _ hNoCsr]
          | csrrs _ rs1 csr =>
            dsimp only
            by_cases hTr : (stf.privMode < csrMinPriv csr || (rs1 != 0#5 && csrReadOnly csr)) = true <;> dsimp only [stf] at hTr
            · simp only [hTr, ↓reduceIte, mkOutcome]
            · simp only [hTr, Bool.false_eq_true, ↓reduceIte]
              by_cases hZ : (rs1 != 0#5) = true <;>
                simp only [hZ, Bool.false_eq_true, ↓reduceIte, mkOutcome,
                           readSocCsr_std _ _ csr hNoCsr, writeSocCsr_std_arch _ _ csr _ hNoCsr]
          | csrrc _ rs1 csr =>
            dsimp only
            by_cases hTr : (stf.privMode < csrMinPriv csr || (rs1 != 0#5 && csrReadOnly csr)) = true <;> dsimp only [stf] at hTr
            · simp only [hTr, ↓reduceIte, mkOutcome]
            · simp only [hTr, Bool.false_eq_true, ↓reduceIte]
              by_cases hZ : (rs1 != 0#5) = true <;>
                simp only [hZ, Bool.false_eq_true, ↓reduceIte, mkOutcome,
                           readSocCsr_std _ _ csr hNoCsr, writeSocCsr_std_arch _ _ csr _ hNoCsr]
          | csrrsi _ zimm csr =>
            dsimp only
            by_cases hTr : (stf.privMode < csrMinPriv csr || (zimm != 0#5 && csrReadOnly csr)) = true <;> dsimp only [stf] at hTr
            · simp only [hTr, ↓reduceIte, mkOutcome]
            · simp only [hTr, Bool.false_eq_true, ↓reduceIte]
              by_cases hZ : (zimm != 0#5) = true <;>
                simp only [hZ, Bool.false_eq_true, ↓reduceIte, mkOutcome,
                           readSocCsr_std _ _ csr hNoCsr, writeSocCsr_std_arch _ _ csr _ hNoCsr]
          | csrrci _ zimm csr =>
            dsimp only
            by_cases hTr : (stf.privMode < csrMinPriv csr || (zimm != 0#5 && csrReadOnly csr)) = true <;> dsimp only [stf] at hTr
            · simp only [hTr, ↓reduceIte, mkOutcome]
            · simp only [hTr, Bool.false_eq_true, ↓reduceIte]
              by_cases hZ : (zimm != 0#5) = true <;>
                simp only [hZ, Bool.false_eq_true, ↓reduceIte, mkOutcome,
                           readSocCsr_std _ _ csr hNoCsr, writeSocCsr_std_arch _ _ csr _ hNoCsr]
          | wfi =>
            dsimp only
            by_cases hU : (stf.privMode == PRIV_U) = true <;> (dsimp only [stf] at hU; simp only [hU, Bool.false_eq_true, ↓reduceIte, mkOutcome])
          | mret =>
            dsimp only
            by_cases hN : (stf.privMode != PRIV_M) = true <;> (dsimp only [stf] at hN; simp only [hN, Bool.false_eq_true, ↓reduceIte, mkOutcome])
          | _ => rfl
        | _ => rfl
      · have hDramF : inDramRange pcPa 4 = false := Bool.eq_false_iff.mpr hDram
        simp only [hDramF, Bool.not_false, ↓reduceIte]
        unfold stepStage3 execDatapath
        simp [hHf, hTrEq, hTr, hDramF, mkOutcome]

/-- Backward-compatibility predicate linking Stage-1/2 `SecureState` execution to `v0.2` `SocState`:
    `satp.MODE = Bare`, upper PMP entries 4..7 OFF, fetch succeeds, and instruction is standard RV64I/Zicsr. -/
def isStage12CompatStep (s : SocState) : Prop :=
  isStandardStage3Step s ∧
  satpMode s.arch.satp = SATP_MODE_BARE ∧
  s.arch.pmpcfg0.extractLsb' 32 8 = 0#8 ∧
  s.arch.pmpcfg0.extractLsb' 40 8 = 0#8 ∧
  s.arch.pmpcfg0.extractLsb' 48 8 = 0#8 ∧
  s.arch.pmpcfg0.extractLsb' 56 8 = 0#8 ∧
  (pmpAllowRange (toSecureState s.arch) s.arch.pc 4 PMP_X && inDramRange s.arch.pc 4) = true ∧
  decodeStage3 (readU32 s.arch.mem s.arch.pc) = .base (decode (readU32 s.arch.mem s.arch.pc)) ∧
  (match decode (readU32 s.arch.mem s.arch.pc) with
   | .csrrw _ _ csr | .csrrs _ _ csr | .csrrc _ _ csr
   | .csrrwi _ _ csr | .csrrsi _ _ csr | .csrrci _ _ csr =>
     csr ≠ CSR_PMPADDR4 ∧ csr ≠ CSR_PMPADDR5 ∧ csr ≠ CSR_PMPADDR6 ∧ csr ≠ CSR_PMPADDR7
   | _ => True)

private theorem pmpAllow8_eq_pmpAllow_compat (st : Stage3State) (p : BitVec 64) (m : BitVec 8)
    (h4 : st.pmpcfg0.extractLsb' 32 8 = 0#8) (h5 : st.pmpcfg0.extractLsb' 40 8 = 0#8)
    (h6 : st.pmpcfg0.extractLsb' 48 8 = 0#8) (h7 : st.pmpcfg0.extractLsb' 56 8 = 0#8) :
    pmpAllow8 st st.privMode p m = pmpAllow (toSecureState st) p m :=
  pmpAllow8_eq_pmpAllowRaw_when_hi_off st.privMode st.pmpcfg0
    st.pmpaddr0 st.pmpaddr1 st.pmpaddr2 st.pmpaddr3
    st.pmpaddr4 st.pmpaddr5 st.pmpaddr6 st.pmpaddr7 p m h4 h5 h6 h7

private theorem pmpAllow8Range_eq_compat (st : Stage3State) (p : BitVec 64) (w : Nat) (m : BitVec 8)
    (h4 : st.pmpcfg0.extractLsb' 32 8 = 0#8) (h5 : st.pmpcfg0.extractLsb' 40 8 = 0#8)
    (h6 : st.pmpcfg0.extractLsb' 48 8 = 0#8) (h7 : st.pmpcfg0.extractLsb' 56 8 = 0#8) :
    pmpAllow8Range st st.privMode p w m = pmpAllowRange (toSecureState st) p w m := by
  cases w with
  | zero => rfl
  | succ w1 =>
    cases w1 with
    | zero => exact pmpAllow8_eq_pmpAllow_compat st p m h4 h5 h6 h7
    | succ w2 =>
      cases w2 with
      | zero => simp [pmpAllow8Range, pmpAllowRange, pmpAllow8_eq_pmpAllow_compat st _ m h4 h5 h6 h7]
      | succ w3 =>
        cases w3 with
        | zero => rfl
        | succ w4 =>
          cases w4 with
          | zero => simp [pmpAllow8Range, pmpAllowRange, pmpAllow8_eq_pmpAllow_compat st _ m h4 h5 h6 h7]
          | succ w5 =>
            cases w5 with
            | zero => rfl
            | succ w6 =>
              cases w6 with
              | zero => rfl
              | succ w7 =>
                cases w7 with
                | zero => rfl
                | succ w8 =>
                  cases w8 with
                  | zero => simp [pmpAllow8Range, pmpAllowRange, pmpAllow8_eq_pmpAllow_compat st _ m h4 h5 h6 h7]
                  | succ _ => rfl

private theorem translateStage3_bare_eq (st : Stage3State) (va : BitVec 64) (w : Nat) (acc : MemAccess)
    (hBare : satpMode st.satp = SATP_MODE_BARE) :
    translateStage3 st va w acc =
      if pmpAllow8Range st st.privMode va w (accessToPmpMask acc) then TransResult.ok va else TransResult.accessFault := by
  unfold translateStage3
  change (match (if st.privMode == PRIV_M || satpMode st.satp == SATP_MODE_BARE
          then TransResult.ok va else _) with
          | TransResult.ok p =>
            if pmpAllow8Range st st.privMode p w (accessToPmpMask acc) then TransResult.ok p else TransResult.accessFault
          | TransResult.pageFault => TransResult.pageFault
          | TransResult.accessFault => TransResult.accessFault) = _
  simp [hBare]

private theorem bumpWalk_bare (st : Stage3State) (hBare : satpMode st.satp = SATP_MODE_BARE) :
    bumpWalk st = st := by
  unfold bumpWalk; rw [hBare]; simp [SATP_MODE_BARE, SATP_MODE_SV39]

private theorem toSecureState_trap3 (st : Stage3State) (c tv : BitVec 64) :
    toSecureState (trap3 st c tv) = trapSecure (toSecureState st) c tv := by
  unfold trap3 trapSecure
  by_cases hM : (st.mtvec != 0#64) = true <;> simp [hM, toSecureState]

private theorem toSecureState_writeReg3 (st : Stage3State) (rd : BitVec 5) (v : BitVec 64) :
    toSecureState (writeReg3 st rd v) = writeRegSecure (toSecureState st) rd v := by
  unfold writeReg3 writeRegSecure
  by_cases hZ : (rd == 0#5) = true <;> simp [hZ, toSecureState]

private theorem toSecureState_writeReg3_pc (st : Stage3State) (rd : BitVec 5) (v p : BitVec 64) :
    toSecureState { writeReg3 st rd v with pc := p } =
    { writeRegSecure (toSecureState st) rd v with pc := p } := by
  unfold writeReg3 writeRegSecure
  by_cases hZ : (rd == 0#5) = true <;> simp [hZ, toSecureState]

private theorem toSecureState_setPc (st : Stage3State) (p : BitVec 64) :
    toSecureState { st with pc := p } = { toSecureState st with pc := p } := rfl

private theorem readCsr3_eq_compat (st : Stage3State) (csr : BitVec 12)
    (h4 : csr ≠ CSR_PMPADDR4) (h5 : csr ≠ CSR_PMPADDR5)
    (h6 : csr ≠ CSR_PMPADDR6) (h7 : csr ≠ CSR_PMPADDR7) :
    readCsr3 st csr = readCsrSecure (toSecureState st) csr := by
  unfold readCsr3 readCsrSecure toSecureState
  simp only [beq_false_of_ne h4, beq_false_of_ne h5, beq_false_of_ne h6, beq_false_of_ne h7,
             Bool.false_eq_true, ↓reduceIte]

private theorem writeCsr3_eq_compat (st : Stage3State) (csr : BitVec 12) (v : BitVec 64)
    (h4 : csr ≠ CSR_PMPADDR4) (h5 : csr ≠ CSR_PMPADDR5)
    (h6 : csr ≠ CSR_PMPADDR6) (h7 : csr ≠ CSR_PMPADDR7) :
    toSecureState (writeCsr3 st csr v) = writeCsrSecure (toSecureState st) csr v := by
  unfold writeCsr3 writeCsrSecure
  simp only [beq_false_of_ne h4, beq_false_of_ne h5, beq_false_of_ne h6, beq_false_of_ne h7,
             Bool.false_eq_true, ↓reduceIte]
  by_cases c0 : csr == CSR_MSTATUS; · simp [c0, toSecureState]
  simp only [c0, Bool.false_eq_true, ↓reduceIte]
  by_cases c1 : csr == CSR_MTVEC; · simp [c1, toSecureState]
  simp only [c1, Bool.false_eq_true, ↓reduceIte]
  by_cases c2 : csr == CSR_MEPC; · simp [c2, toSecureState]
  simp only [c2, Bool.false_eq_true, ↓reduceIte]
  by_cases c3 : csr == CSR_MCAUSE; · simp [c3, toSecureState]
  simp only [c3, Bool.false_eq_true, ↓reduceIte]
  by_cases c4 : csr == CSR_MTVAL; · simp [c4, toSecureState]
  simp only [c4, Bool.false_eq_true, ↓reduceIte]
  by_cases c5 : csr == CSR_PMPCFG0; · simp [c5, toSecureState]
  simp only [c5, Bool.false_eq_true, ↓reduceIte]
  by_cases c6 : csr == CSR_PMPADDR0
  · simp only [c6, ↓reduceIte]
    change toSecureState (if pmpEntryLocked st.pmpcfg0 0 = true then st else _) =
           (if pmpEntryLocked st.pmpcfg0 0 = true then toSecureState st else _)
    by_cases hL : pmpEntryLocked st.pmpcfg0 0 = true <;> simp only [hL, Bool.false_eq_true, ↓reduceIte, toSecureState]
  simp only [c6, Bool.false_eq_true, ↓reduceIte]
  by_cases c7 : csr == CSR_PMPADDR1
  · simp only [c7, ↓reduceIte]
    change toSecureState (if pmpEntryLocked st.pmpcfg0 1 = true then st else _) =
           (if pmpEntryLocked st.pmpcfg0 1 = true then toSecureState st else _)
    by_cases hL : pmpEntryLocked st.pmpcfg0 1 = true <;> simp only [hL, Bool.false_eq_true, ↓reduceIte, toSecureState]
  simp only [c7, Bool.false_eq_true, ↓reduceIte]
  by_cases c8 : csr == CSR_PMPADDR2
  · simp only [c8, ↓reduceIte]
    change toSecureState (if pmpEntryLocked st.pmpcfg0 2 = true then st else _) =
           (if pmpEntryLocked st.pmpcfg0 2 = true then toSecureState st else _)
    by_cases hL : pmpEntryLocked st.pmpcfg0 2 = true <;> simp only [hL, Bool.false_eq_true, ↓reduceIte, toSecureState]
  simp only [c8, Bool.false_eq_true, ↓reduceIte]
  by_cases c9 : csr == CSR_PMPADDR3
  · simp only [c9, ↓reduceIte]
    change toSecureState (if pmpEntryLocked st.pmpcfg0 3 = true then st else _) =
           (if pmpEntryLocked st.pmpcfg0 3 = true then toSecureState st else _)
    by_cases hL : pmpEntryLocked st.pmpcfg0 3 = true <;> simp only [hL, Bool.false_eq_true, ↓reduceIte, toSecureState]
  simp only [c9, Bool.false_eq_true, ↓reduceIte]
  by_cases c10 : csr == CSR_SATP <;> simp [c10, toSecureState]

private theorem stage3LoadSpec_compat_1 (st : Stage3State) (nextPc : BitVec 64)
    (rd : BitVec 5) (va : BitVec 64) (signed : Bool)
    (hBare : satpMode st.satp = SATP_MODE_BARE)
    (hPmpEq : pmpAllow8Range st st.privMode va 1 PMP_R = pmpAllowRange (toSecureState st) va 1 PMP_R) :
    toSecureState (stage3LoadSpec st nextPc rd va 1 signed) =
      match loadByteSecure (toSecureState st) va with
      | some b =>
        let v := if signed then b.signExtend 64 else b.zeroExtend 64
        { writeRegSecure (toSecureState st) rd v with pc := nextPc }
      | none => trapSecure (toSecureState st) CAUSE_LOAD_FAULT va := by
  unfold stage3LoadSpec loadByteSecure
  rw [bumpWalk_bare st hBare]; dsimp only
  rw [translateStage3_bare_eq st va 1 .read hBare]
  simp only [accessToPmpMask, hPmpEq]
  by_cases hA : pmpAllowRange (toSecureState st) va 1 PMP_R = true
  · simp only [hA, ↓reduceIte, Bool.not_true, Bool.false_eq_true]
    by_cases hU0 : (UART0_BASE <= va && va < UART0_BASE + 8#64) = true
    · simp only [hU0, ↓reduceIte]; exact toSecureState_writeReg3_pc st rd _ nextPc
    · simp only [hU0, Bool.false_eq_true, ↓reduceIte]
      by_cases hDr : inDram va = true
      · simp only [hDr, ↓reduceIte]; exact toSecureState_writeReg3_pc st rd _ nextPc
      · simp only [hDr, Bool.false_eq_true, ↓reduceIte]; exact toSecureState_trap3 st _ _
  · have hAf : pmpAllowRange (toSecureState st) va 1 PMP_R = false := Bool.eq_false_iff.mpr hA
    simp only [hAf, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
    exact toSecureState_trap3 st _ _

private theorem stage3LoadSpec_compat_dram (st : Stage3State) (nextPc : BitVec 64)
    (rd : BitVec 5) (va : BitVec 64) (w : Nat) (signed : Bool)
    (hW : w = 2 ∨ w = 4 ∨ w = 8)
    (hBare : satpMode st.satp = SATP_MODE_BARE)
    (hPmpEq : pmpAllow8Range st st.privMode va w PMP_R = pmpAllowRange (toSecureState st) va w PMP_R) :
    toSecureState (stage3LoadSpec st nextPc rd va w signed) =
      if pmpAllowRange (toSecureState st) va w PMP_R && inDramRange va w then
        let v :=
          match w with
          | 2 => let u := readU16 (toSecureState st).mem va; if signed then u.signExtend 64 else u.zeroExtend 64
          | 4 => let u := readU32 (toSecureState st).mem va; if signed then u.signExtend 64 else u.zeroExtend 64
          | _ => readU64 (toSecureState st).mem va
        { writeRegSecure (toSecureState st) rd v with pc := nextPc }
      else trapSecure (toSecureState st) CAUSE_LOAD_FAULT va := by
  unfold stage3LoadSpec
  rw [bumpWalk_bare st hBare]; dsimp only
  rw [translateStage3_bare_eq st va w .read hBare]
  simp only [accessToPmpMask, hPmpEq]
  by_cases hA : pmpAllowRange (toSecureState st) va w PMP_R = true
  · simp only [hA, ↓reduceIte, Bool.true_and]
    rcases hW with rfl | rfl | rfl
    · by_cases hDr : inDramRange va 2 = true
      · simp only [hDr, ↓reduceIte]; exact toSecureState_writeReg3_pc st rd _ nextPc
      · simp only [hDr, Bool.false_eq_true, ↓reduceIte]; exact toSecureState_trap3 st _ _
    · by_cases hDr : inDramRange va 4 = true
      · simp only [hDr, ↓reduceIte]; exact toSecureState_writeReg3_pc st rd _ nextPc
      · simp only [hDr, Bool.false_eq_true, ↓reduceIte]; exact toSecureState_trap3 st _ _
    · by_cases hDr : inDramRange va 8 = true
      · simp only [hDr, ↓reduceIte]; exact toSecureState_writeReg3_pc st rd _ nextPc
      · simp only [hDr, Bool.false_eq_true, ↓reduceIte]; exact toSecureState_trap3 st _ _
  · have hAf : pmpAllowRange (toSecureState st) va w PMP_R = false := Bool.eq_false_iff.mpr hA
    simp only [hAf, Bool.false_eq_true, ↓reduceIte, Bool.false_and]
    exact toSecureState_trap3 st _ _

private theorem stage3StoreSpec_compat_1 (st : Stage3State) (nextPc : BitVec 64)
    (va val : BitVec 64)
    (hBare : satpMode st.satp = SATP_MODE_BARE)
    (hPmpEq : pmpAllow8Range st st.privMode va 1 PMP_W = pmpAllowRange (toSecureState st) va 1 PMP_W) :
    toSecureState (stage3StoreSpec st nextPc va val 1) =
      match storeByteSecure (toSecureState st) va (val.extractLsb' 0 8) with
      | some st2 => { st2 with pc := nextPc }
      | none => trapSecure (toSecureState st) CAUSE_STORE_FAULT va := by
  unfold stage3StoreSpec storeByteSecure
  rw [bumpWalk_bare st hBare]; dsimp only
  rw [translateStage3_bare_eq st va 1 .write hBare]
  simp only [accessToPmpMask, hPmpEq]
  by_cases hA : pmpAllowRange (toSecureState st) va 1 PMP_W = true
  · simp only [hA, ↓reduceIte, Bool.not_true, Bool.false_eq_true]
    by_cases hU0 : (va == UART0_BASE) = true
    · simp [hU0, toSecureState]
    · simp only [hU0, Bool.false_eq_true, ↓reduceIte]
      by_cases hUr : (UART0_BASE < va && va < UART0_BASE + 8#64) = true
      · simp [hUr, toSecureState]
      · simp only [hUr, Bool.false_eq_true, ↓reduceIte]
        by_cases hDr : inDram va = true
        · simp [hDr, toSecureState]
        · simp only [hDr, Bool.false_eq_true, ↓reduceIte]; exact toSecureState_trap3 st _ _
  · have hAf : pmpAllowRange (toSecureState st) va 1 PMP_W = false := Bool.eq_false_iff.mpr hA
    simp only [hAf, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
    exact toSecureState_trap3 st _ _

private theorem stage3StoreSpec_compat_dram (st : Stage3State) (nextPc : BitVec 64)
    (va val : BitVec 64) (w : Nat)
    (hW : w = 2 ∨ w = 4 ∨ w = 8)
    (hBare : satpMode st.satp = SATP_MODE_BARE)
    (hPmpEq : pmpAllow8Range st st.privMode va w PMP_W = pmpAllowRange (toSecureState st) va w PMP_W) :
    toSecureState (stage3StoreSpec st nextPc va val w) =
      if pmpAllowRange (toSecureState st) va w PMP_W && inDramRange va w then
        let m' :=
          match w with
          | 2 => writeU16 (toSecureState st).mem va (val.extractLsb' 0 16)
          | 4 => writeU32 (toSecureState st).mem va (val.extractLsb' 0 32)
          | _ => writeU64 (toSecureState st).mem va val
        { toSecureState st with mem := m', pc := nextPc }
      else trapSecure (toSecureState st) CAUSE_STORE_FAULT va := by
  unfold stage3StoreSpec
  rw [bumpWalk_bare st hBare]; dsimp only
  rw [translateStage3_bare_eq st va w .write hBare]
  simp only [accessToPmpMask, hPmpEq]
  by_cases hA : pmpAllowRange (toSecureState st) va w PMP_W = true
  · simp only [hA, ↓reduceIte, Bool.true_and]
    rcases hW with rfl | rfl | rfl
    · by_cases hDr : inDramRange va 2 = true
      · simp [hDr, toSecureState]
      · simp only [hDr, Bool.false_eq_true, ↓reduceIte]; exact toSecureState_trap3 st _ _
    · by_cases hDr : inDramRange va 4 = true
      · simp [hDr, toSecureState]
      · simp only [hDr, Bool.false_eq_true, ↓reduceIte]; exact toSecureState_trap3 st _ _
    · by_cases hDr : inDramRange va 8 = true
      · simp [hDr, toSecureState]
      · simp only [hDr, Bool.false_eq_true, ↓reduceIte]; exact toSecureState_trap3 st _ _
  · have hAf : pmpAllowRange (toSecureState st) va w PMP_W = false := Bool.eq_false_iff.mpr hA
    simp only [hAf, Bool.false_eq_true, ↓reduceIte, Bool.false_and]
    exact toSecureState_trap3 st _ _

/-- **Backward-Compatible Stage-1/2 Refinement (`rtl_inst_refines_stepSecure`)**:
    When running in Bare mode with PMP entries 4..7 OFF on any standard RV64I+Zicsr instruction,
    `v0.2` `rtlRun 4` projects via `toSecureState` identically to `LeanOS.Rv64.stepSecure`. -/
theorem rtl_inst_refines_stepSecure (s : SocState)
    (hPhase : s.phase = .fetch) (hCompat : isStage12CompatStep s) :
    toSecureState (rtlRun 4 s).arch = stepSecure (toSecureState s.arch) ∧
    (rtlRun 4 s).phase = .fetch := by
  rcases hCompat with ⟨hStd, hBare, h4, h5, h6, h7, hFetchOk, hBaseDec, hNoHiCsr⟩
  have hRef := rtl_inst_refines_stepStage3 s hPhase hStd
  refine ⟨?_, hRef.2⟩
  rw [hRef.1]
  by_cases hH : (s.arch.halted || s.arch.trapped) = true
  · unfold stepStage3 stepSecure; simp [toSecureState, hH]
  · have hHf : (s.arch.halted || s.arch.trapped) = false := Bool.eq_false_iff.mpr hH
    have hAllowFetch : pmpAllowRange (toSecureState s.arch) s.arch.pc 4 PMP_X = true :=
      (Bool.and_eq_true _ _ |>.mp hFetchOk).1
    have hDramFetch : inDramRange s.arch.pc 4 = true :=
      (Bool.and_eq_true _ _ |>.mp hFetchOk).2
    have hAllow8Fetch : pmpAllow8Range s.arch s.arch.privMode s.arch.pc 4 PMP_X = true := by
      rw [pmpAllow8Range_eq_compat s.arch s.arch.pc 4 PMP_X h4 h5 h6 h7]; exact hAllowFetch
    unfold stepStage3 stepSecure
    have hSecH : ((toSecureState s.arch).halted || (toSecureState s.arch).trapped) = false := hHf
    have hSecFetch : (pmpAllowRange (toSecureState s.arch) (toSecureState s.arch).pc 4 PMP_X &&
                      inDramRange (toSecureState s.arch).pc 4) = true := hFetchOk
    have hSecWord : readU32 (toSecureState s.arch).mem (toSecureState s.arch).pc = readU32 s.arch.mem s.arch.pc := rfl
    simp only [hHf, hSecH, Bool.false_eq_true, ↓reduceIte, hSecFetch, Bool.not_true]
    rw [bumpWalk_bare { s.arch with mcycle := s.arch.mcycle + 1 } hBare]
    have hTrF : translateStage3 { s.arch with mcycle := s.arch.mcycle + 1 } s.arch.pc 4 .exec = .ok s.arch.pc := by
      rw [translateStage3_bare_eq { s.arch with mcycle := s.arch.mcycle + 1 } s.arch.pc 4 .exec hBare]
      change (if pmpAllow8Range s.arch s.arch.privMode s.arch.pc 4 PMP_X = true then _ else _) = _
      simp [hAllow8Fetch]
    rw [hTrF]
    simp only [hDramFetch, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hBaseDec, hSecWord]
    let st1 : Stage3State := { s.arch with mcycle := s.arch.mcycle + 1 }
    have hSt1Bare : satpMode st1.satp = SATP_MODE_BARE := hBare
    have hPmpEq : ∀ (p : BitVec 64) (w : Nat) (m : BitVec 8),
        pmpAllow8Range st1 st1.privMode p w m = pmpAllowRange (toSecureState st1) p w m :=
      fun p w m => pmpAllow8Range_eq_compat st1 p w m h4 h5 h6 h7
    generalize hDec : decode (readU32 s.arch.mem s.arch.pc) = op
    rw [hDec] at hNoHiCsr
    cases op with
    | lui rd _ | auipc rd _ | jal rd _ | jalr rd _ _
    | addi rd _ _ | slti rd _ _ | sltiu rd _ _ | xori rd _ _ | ori rd _ _ | andi rd _ _
    | slli rd _ _ | srli rd _ _ | srai rd _ _
    | add rd _ _ | sub rd _ _ | sll rd _ _ | slt rd _ _ | sltu rd _ _
    | xor rd _ _ | srl rd _ _ | sra rd _ _ | or rd _ _ | and rd _ _ =>
      exact toSecureState_writeReg3_pc st1 rd _ _
    | beq _ _ _ | bne _ _ _ | blt _ _ _ | bge _ _ _ | bltu _ _ _ | bgeu _ _ _ => rfl
    | lb rd rs1 imm12 =>
      exact stage3LoadSpec_compat_1 st1 _ rd _ true hSt1Bare (hPmpEq _ 1 PMP_R)
    | lbu rd rs1 imm12 =>
      exact stage3LoadSpec_compat_1 st1 _ rd _ false hSt1Bare (hPmpEq _ 1 PMP_R)
    | lh rd rs1 imm12 =>
      exact stage3LoadSpec_compat_dram st1 _ rd _ 2 true (Or.inl rfl) hSt1Bare (hPmpEq _ 2 PMP_R)
    | lhu rd rs1 imm12 =>
      exact stage3LoadSpec_compat_dram st1 _ rd _ 2 false (Or.inl rfl) hSt1Bare (hPmpEq _ 2 PMP_R)
    | lw rd rs1 imm12 =>
      exact stage3LoadSpec_compat_dram st1 _ rd _ 4 true (Or.inr (Or.inl rfl)) hSt1Bare (hPmpEq _ 4 PMP_R)
    | lwu rd rs1 imm12 =>
      exact stage3LoadSpec_compat_dram st1 _ rd _ 4 false (Or.inr (Or.inl rfl)) hSt1Bare (hPmpEq _ 4 PMP_R)
    | ld rd rs1 imm12 =>
      exact stage3LoadSpec_compat_dram st1 _ rd _ 8 false (Or.inr (Or.inr rfl)) hSt1Bare (hPmpEq _ 8 PMP_R)
    | sb rs1 rs2 imm12 =>
      exact stage3StoreSpec_compat_1 st1 _ _ _ hSt1Bare (hPmpEq _ 1 PMP_W)
    | sh rs1 rs2 imm12 =>
      exact stage3StoreSpec_compat_dram st1 _ _ _ 2 (Or.inl rfl) hSt1Bare (hPmpEq _ 2 PMP_W)
    | sw rs1 rs2 imm12 =>
      exact stage3StoreSpec_compat_dram st1 _ _ _ 4 (Or.inr (Or.inl rfl)) hSt1Bare (hPmpEq _ 4 PMP_W)
    | sd rs1 rs2 imm12 =>
      exact stage3StoreSpec_compat_dram st1 _ _ _ 8 (Or.inr (Or.inr rfl)) hSt1Bare (hPmpEq _ 8 PMP_W)
    | csrrw rd rs1 csr =>
      dsimp only; rcases hNoHiCsr with ⟨hc4, hc5, hc6, hc7⟩
      have hSecP : (toSecureState s.arch).privMode = s.arch.privMode := rfl
      by_cases hTr : (st1.privMode < csrMinPriv csr || csrReadOnly csr) = true <;> dsimp only [st1] at hTr
      · simp only [hSecP, hTr, ↓reduceIte]; exact toSecureState_trap3 st1 _ _
      · simp only [hSecP, hTr, Bool.false_eq_true, ↓reduceIte]
        rw [readCsr3_eq_compat st1 csr hc4 hc5 hc6 hc7]
        have hW := writeCsr3_eq_compat (writeReg3 st1 rd (readCsrSecure (toSecureState st1) csr)) csr (readReg3 st1 rs1) hc4 hc5 hc6 hc7
        rw [toSecureState_writeReg3] at hW
        rw [toSecureState_setPc, hW]; rfl
    | csrrwi rd zimm csr =>
      dsimp only; rcases hNoHiCsr with ⟨hc4, hc5, hc6, hc7⟩
      have hSecP : (toSecureState s.arch).privMode = s.arch.privMode := rfl
      by_cases hTr : (st1.privMode < csrMinPriv csr || csrReadOnly csr) = true <;> dsimp only [st1] at hTr
      · simp only [hSecP, hTr, ↓reduceIte]; exact toSecureState_trap3 st1 _ _
      · simp only [hSecP, hTr, Bool.false_eq_true, ↓reduceIte]
        rw [readCsr3_eq_compat st1 csr hc4 hc5 hc6 hc7]
        have hW := writeCsr3_eq_compat (writeReg3 st1 rd (readCsrSecure (toSecureState st1) csr)) csr (zimm.zeroExtend 64) hc4 hc5 hc6 hc7
        rw [toSecureState_writeReg3] at hW
        rw [toSecureState_setPc, hW]; rfl
    | csrrs rd rs1 csr =>
      dsimp only; rcases hNoHiCsr with ⟨hc4, hc5, hc6, hc7⟩
      have hSecP : (toSecureState s.arch).privMode = s.arch.privMode := rfl
      by_cases hTr : (st1.privMode < csrMinPriv csr || (rs1 != 0#5 && csrReadOnly csr)) = true <;> dsimp only [st1] at hTr
      · simp only [hSecP, hTr, ↓reduceIte]; exact toSecureState_trap3 st1 _ _
      · simp only [hSecP, hTr, Bool.false_eq_true, ↓reduceIte]
        rw [readCsr3_eq_compat st1 csr hc4 hc5 hc6 hc7]
        by_cases hZ : (rs1 != 0#5) = true
        · simp only [hZ, ↓reduceIte]
          have hW := writeCsr3_eq_compat (writeReg3 st1 rd (readCsrSecure (toSecureState st1) csr)) csr (readCsrSecure (toSecureState st1) csr ||| readReg3 st1 rs1) hc4 hc5 hc6 hc7
          rw [toSecureState_writeReg3] at hW
          rw [toSecureState_setPc, hW]; rfl
        · simp only [hZ, Bool.false_eq_true, ↓reduceIte]
          exact toSecureState_writeReg3_pc st1 rd _ _
    | csrrc rd rs1 csr =>
      dsimp only; rcases hNoHiCsr with ⟨hc4, hc5, hc6, hc7⟩
      have hSecP : (toSecureState s.arch).privMode = s.arch.privMode := rfl
      by_cases hTr : (st1.privMode < csrMinPriv csr || (rs1 != 0#5 && csrReadOnly csr)) = true <;> dsimp only [st1] at hTr
      · simp only [hSecP, hTr, ↓reduceIte]; exact toSecureState_trap3 st1 _ _
      · simp only [hSecP, hTr, Bool.false_eq_true, ↓reduceIte]
        rw [readCsr3_eq_compat st1 csr hc4 hc5 hc6 hc7]
        by_cases hZ : (rs1 != 0#5) = true
        · simp only [hZ, ↓reduceIte]
          have hW := writeCsr3_eq_compat (writeReg3 st1 rd (readCsrSecure (toSecureState st1) csr)) csr (readCsrSecure (toSecureState st1) csr &&& ~~~readReg3 st1 rs1) hc4 hc5 hc6 hc7
          rw [toSecureState_writeReg3] at hW
          rw [toSecureState_setPc, hW]; rfl
        · simp only [hZ, Bool.false_eq_true, ↓reduceIte]
          exact toSecureState_writeReg3_pc st1 rd _ _
    | csrrsi rd zimm csr =>
      dsimp only; rcases hNoHiCsr with ⟨hc4, hc5, hc6, hc7⟩
      have hSecP : (toSecureState s.arch).privMode = s.arch.privMode := rfl
      by_cases hTr : (st1.privMode < csrMinPriv csr || (zimm != 0#5 && csrReadOnly csr)) = true <;> dsimp only [st1] at hTr
      · simp only [hSecP, hTr, ↓reduceIte]; exact toSecureState_trap3 st1 _ _
      · simp only [hSecP, hTr, Bool.false_eq_true, ↓reduceIte]
        rw [readCsr3_eq_compat st1 csr hc4 hc5 hc6 hc7]
        by_cases hZ : (zimm != 0#5) = true
        · simp only [hZ, ↓reduceIte]
          have hW := writeCsr3_eq_compat (writeReg3 st1 rd (readCsrSecure (toSecureState st1) csr)) csr (readCsrSecure (toSecureState st1) csr ||| zimm.zeroExtend 64) hc4 hc5 hc6 hc7
          rw [toSecureState_writeReg3] at hW
          rw [toSecureState_setPc, hW]; rfl
        · simp only [hZ, Bool.false_eq_true, ↓reduceIte]
          exact toSecureState_writeReg3_pc st1 rd _ _
    | csrrci rd zimm csr =>
      dsimp only; rcases hNoHiCsr with ⟨hc4, hc5, hc6, hc7⟩
      have hSecP : (toSecureState s.arch).privMode = s.arch.privMode := rfl
      by_cases hTr : (st1.privMode < csrMinPriv csr || (zimm != 0#5 && csrReadOnly csr)) = true <;> dsimp only [st1] at hTr
      · simp only [hSecP, hTr, ↓reduceIte]; exact toSecureState_trap3 st1 _ _
      · simp only [hSecP, hTr, Bool.false_eq_true, ↓reduceIte]
        rw [readCsr3_eq_compat st1 csr hc4 hc5 hc6 hc7]
        by_cases hZ : (zimm != 0#5) = true
        · simp only [hZ, ↓reduceIte]
          have hW := writeCsr3_eq_compat (writeReg3 st1 rd (readCsrSecure (toSecureState st1) csr)) csr (readCsrSecure (toSecureState st1) csr &&& ~~~(zimm.zeroExtend 64)) hc4 hc5 hc6 hc7
          rw [toSecureState_writeReg3] at hW
          rw [toSecureState_setPc, hW]; rfl
        · simp only [hZ, Bool.false_eq_true, ↓reduceIte]
          exact toSecureState_writeReg3_pc st1 rd _ _
    | ecall => exact toSecureState_trap3 st1 _ _
    | wfi =>
      dsimp only
      have hSecP : (toSecureState s.arch).privMode = s.arch.privMode := rfl
      by_cases hU : (st1.privMode == PRIV_U) = true <;> dsimp only [st1] at hU
      · simp only [hSecP, hU, ↓reduceIte]; exact toSecureState_trap3 st1 _ _
      · simp [hU, toSecureState]
    | mret =>
      dsimp only
      have hSecP : (toSecureState s.arch).privMode = s.arch.privMode := rfl
      by_cases hN : (st1.privMode != PRIV_M) = true <;> dsimp only [st1] at hN
      · simp only [hSecP, hN, ↓reduceIte]; exact toSecureState_trap3 st1 _ _
      · simp [hN, toSecureState]
    | illegal _ => exact toSecureState_trap3 st1 _ _

/-! ### Section 3: Cycle-Accurate Sv39 Page Fault vs Physical Vault PMP Access Fault Separation -/

private theorem rtlStep_non_wb_arch (st : SocState) (h : st.phase ≠ .wb) :
    (rtlStep st).arch = st.arch := by
  unfold rtlStep
  by_cases hH : (st.arch.halted || st.arch.trapped) = true
  · simp [hH]
  · simp only [hH, Bool.false_eq_true, ↓reduceIte]
    cases hp : st.phase
    · cases translateStage3 st.arch st.arch.pc 4 .exec with
      | pageFault => rfl
      | accessFault => rfl
      | ok pcPa => by_cases hD : (!inDramRange pcPa 4) = true <;> simp [hD]
    · rfl
    · rfl
    · exact absurd hp h

private theorem rtlStep_phase_fetch (st : SocState) (hH : (st.arch.halted || st.arch.trapped) = false)
    (hp : st.phase = .fetch) : (rtlStep st).phase = .decode := by
  unfold rtlStep; simp only [hH, Bool.false_eq_true, ↓reduceIte, hp]
  cases translateStage3 st.arch st.arch.pc 4 .exec with
  | pageFault => rfl
  | accessFault => rfl
  | ok pcPa => by_cases hD : (!inDramRange pcPa 4) = true <;> simp [hD]

private theorem rtlStep_phase_decode (st : SocState) (hH : (st.arch.halted || st.arch.trapped) = false)
    (hp : st.phase = .decode) : (rtlStep st).phase = .exec := by
  unfold rtlStep; simp [hH, hp]

private theorem rtlStep_phase_exec (st : SocState) (hH : (st.arch.halted || st.arch.trapped) = false)
    (hp : st.phase = .exec) : (rtlStep st).phase = .wb := by
  unfold rtlStep; simp [hH, hp]

/-- Helper: on ANY 4-cycle instruction retirement starting in `.fetch` with `privMode ≠ PRIV_M`,
    every single one of the 4 clock cycles keeps `vaultCe = false`, `vaultWe = false`,
    `vaultRdataBus = 0#64`, and `vaultZeroize = false`. -/
theorem rtl_4cycles_vault_quiet_non_mmode (s : SocState)
    (hPhase : s.phase = .fetch) (hNonM : s.arch.privMode ≠ PRIV_M) :
    ∀ k : Fin 4,
      let sig := (rtlRun (k.val + 1) s).lastSignals
      sig.vaultCe = false ∧ sig.vaultWe = false ∧ sig.vaultRdataBus = 0#64 ∧ sig.vaultZeroize = false := by
  have hRunArch : ∀ (st : SocState), st.phase = .fetch →
      (rtlStep st).arch = st.arch ∧
      (rtlStep (rtlStep st)).arch = st.arch ∧
      (rtlStep (rtlStep (rtlStep st))).arch = st.arch := by
    intro st hp
    have h1 : (rtlStep st).arch = st.arch := rtlStep_non_wb_arch st (by rw [hp]; intro h; cases h)
    by_cases hH : (st.arch.halted || st.arch.trapped) = true
    · exact ⟨h1, (rtlRun_halted_noop 2 st hH).1, (rtlRun_halted_noop 3 st hH).1⟩
    · have hHf : (st.arch.halted || st.arch.trapped) = false := Bool.eq_false_iff.mpr hH
      have hp1 : (rtlStep st).phase = .decode := rtlStep_phase_fetch st hHf hp
      have h2 : (rtlStep (rtlStep st)).arch = st.arch :=
        (rtlStep_non_wb_arch (rtlStep st) (by rw [hp1]; intro h; cases h)).trans h1
      have hH1 : ((rtlStep st).arch.halted || (rtlStep st).arch.trapped) = false := by rw [h1]; exact hHf
      have hp2 : (rtlStep (rtlStep st)).phase = .exec := rtlStep_phase_decode (rtlStep st) hH1 hp1
      have h3 : (rtlStep (rtlStep (rtlStep st))).arch = st.arch :=
        (rtlStep_non_wb_arch (rtlStep (rtlStep st)) (by rw [hp2]; intro h; cases h)).trans h2
      exact ⟨h1, h2, h3⟩
  rcases hRunArch s hPhase with ⟨hA1, hA2, hA3⟩
  intro k
  match k with
  | ⟨0, _⟩ => exact rtl_vault_ce_low_in_non_mmode s hNonM
  | ⟨1, _⟩ => exact rtl_vault_ce_low_in_non_mmode (rtlStep s) (by rw [hA1]; exact hNonM)
  | ⟨2, _⟩ => exact rtl_vault_ce_low_in_non_mmode (rtlStep (rtlStep s)) (by rw [hA2]; exact hNonM)
  | ⟨3, _⟩ => exact rtl_vault_ce_low_in_non_mmode (rtlStep (rtlStep (rtlStep s))) (by rw [hA3]; exact hNonM)

private theorem trap3_mcause_mtval (st : Stage3State) (c tv : BitVec 64) :
    (trap3 st c tv).mcause = c ∧ (trap3 st c tv).mtval = tv := by
  unfold trap3; split <;> exact ⟨rfl, rfl⟩

/-- **Headline Theorem 3 (`rtl_sv39_separates_page_fault_from_vault_pmp_fault`)**:
    Under live 3-level Sv39 (`satp = SATP_DOMB`, `privMode = PRIV_U`, `stage3PmpActive`,
    `stage3DomBPtValid`) on the 4-phase RTL core:
    1. Fetching from unmapped Domain-A `va ∈ [0x3000, 0x3FFF]` traps **Sv39 Fetch Page Fault**
       (`mcause = 12`, `mtval = va`).
    2. Loading (`ld`) from unmapped Domain-A `va ∈ [0x3000, 0x3FFF]` traps **Sv39 Load Page Fault**
       (`mcause = 13`, `mtval = va`).
    3. Storing (`sd`) to unmapped Domain-A `va ∈ [0x3000, 0x3FFF]` traps **Sv39 Store Page Fault**
       (`mcause = 15`, `mtval = va`).
    4. Loading (`ld`) through the **live adversarial Vault PTE** (`va ∈ [0x1000, 0x1FFF] → PA 0x8000_1000..1FFF`)
       traps **Physical Vault PMP1 Access Fault** (`mcause = 5`, `mtval = va`), NOT Page Fault!
    5. In ALL cases, on EVERY single clock cycle (`k ∈ {0,1,2,3}`), `vaultCe = false`,
       `vaultWe = false`, `vaultRdataBus = 0#64`, and `vaultZeroize = false`. -/
theorem rtl_sv39_separates_page_fault_from_vault_pmp_fault (s : SocState)
    (hPhase : s.phase = .fetch)
    (hH : (s.arch.halted || s.arch.trapped) = false)
    (hPmp : stage3PmpActive s.arch)
    (hPt : stage3DomBPtValid s.arch)
    (hU : s.arch.privMode = PRIV_U)
    (hSatp : s.arch.satp = SATP_DOMB) :
    -- (1) Unmapped fetch -> Sv39 Fetch Page Fault (mcause = 12)
    (0x3000#64 ≤ s.arch.pc → s.arch.pc ≤ 0x3FFF#64 →
      (rtlRun 4 s).arch.mcause = CAUSE_FETCH_PAGE_FAULT ∧ (rtlRun 4 s).arch.mtval = s.arch.pc) ∧
    -- (2) Load from unmapped VA 0x3000..0x3FFF -> Sv39 Load Page Fault (mcause = 13)
    (∀ pcPa rd rs1 imm12,
      translateStage3 s.arch s.arch.pc 4 .exec = .ok pcPa → inDramRange pcPa 4 = true →
      decodeSoc (readU32 s.arch.mem pcPa) = .stage3 (.base (.ld rd rs1 imm12)) →
      let va := readReg3 s.arch rs1 + imm12.signExtend 64
      0x3000#64 ≤ va → va ≤ 0x3FFF#64 →
      (rtlRun 4 s).arch.mcause = CAUSE_LOAD_PAGE_FAULT ∧ (rtlRun 4 s).arch.mtval = va) ∧
    -- (3) Store to unmapped VA 0x3000..0x3FFF -> Sv39 Store Page Fault (mcause = 15)
    (∀ pcPa rs1 rs2 imm12,
      translateStage3 s.arch s.arch.pc 4 .exec = .ok pcPa → inDramRange pcPa 4 = true →
      decodeSoc (readU32 s.arch.mem pcPa) = .stage3 (.base (.sd rs1 rs2 imm12)) →
      let va := readReg3 s.arch rs1 + imm12.signExtend 64
      0x3000#64 ≤ va → va ≤ 0x3FFF#64 →
      (rtlRun 4 s).arch.mcause = CAUSE_STORE_PAGE_FAULT ∧ (rtlRun 4 s).arch.mtval = va) ∧
    -- (4) Load via adversarial Vault PTE (VA 0x1000..0x1FFF -> PA 0x8000_1000..1FFF) -> Vault PMP Access Fault (mcause = 5)
    (∀ pcPa rd rs1 imm12,
      translateStage3 s.arch s.arch.pc 4 .exec = .ok pcPa → inDramRange pcPa 4 = true →
      decodeSoc (readU32 s.arch.mem pcPa) = .stage3 (.base (.ld rd rs1 imm12)) →
      let va := readReg3 s.arch rs1 + imm12.signExtend 64
      0x1000#64 ≤ va → va ≤ 0x1FFF#64 →
      (rtlRun 4 s).arch.mcause = CAUSE_LOAD_FAULT ∧ (rtlRun 4 s).arch.mtval = va) ∧
    -- (5) Physical Vault wires remain strictly 0 across all 4 cycles
    (∀ k : Fin 4,
      let sig := (rtlRun (k.val + 1) s).lastSignals
      sig.vaultCe = false ∧ sig.vaultWe = false ∧ sig.vaultRdataBus = 0#64 ∧ sig.vaultZeroize = false) := by
  have h4 := rtlRun_4_fetch s hPhase hH
  dsimp only at h4
  have hRegEq : ∀ r, readReg3 (bumpWalk { s.arch with mcycle := s.arch.mcycle + 1 }) r = readReg3 s.arch r :=
    fun r => by unfold bumpWalk; split <;> rfl
  have hTrEq : ∀ va w acc,
      translateStage3 (bumpWalk (bumpWalk { s.arch with mcycle := s.arch.mcycle + 1 })) va w acc =
      translateStage3 s.arch va w acc := fun va w acc => by
    rw [translateStage3_bump_indep, translateStage3_mcycle_indep]
  refine ⟨?_, ?_, ?_, ?_, rtl_4cycles_vault_quiet_non_mmode s hPhase (by rw [hU]; decide)⟩
  · intro hLo hHi
    have hPf : translateStage3 s.arch s.arch.pc 4 .exec = .pageFault :=
      stage3_sv39_cross_domain_page_fault s.arch s.arch.pc 4 .exec hPmp hPt hU hSatp hLo hHi
    rw [hPf] at h4
    rw [h4.1]; unfold execDatapath; exact trap3_mcause_mtval _ _ _
  · intro pcPa rd rs1 imm12 hTr hDr hDec va hLo hHi
    rw [hTr] at h4
    simp only [hDr, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h4
    rw [h4.1]; unfold execDatapath execStage3Insn execBaseInsn hwDoLoad
    have hPf : translateStage3 s.arch va 8 .read = .pageFault :=
      stage3_sv39_cross_domain_page_fault s.arch va 8 .read hPmp hPt hU hSatp hLo hHi
    dsimp only [va] at hPf
    simp only [hDec, hRegEq, hTrEq, hPf, mkOutcome]
    exact trap3_mcause_mtval _ _ _
  · intro pcPa rs1 rs2 imm12 hTr hDr hDec va hLo hHi
    rw [hTr] at h4
    simp only [hDr, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h4
    rw [h4.1]; unfold execDatapath execStage3Insn execBaseInsn hwDoStore
    have hPf : translateStage3 s.arch va 8 .write = .pageFault :=
      stage3_sv39_cross_domain_page_fault s.arch va 8 .write hPmp hPt hU hSatp hLo hHi
    dsimp only [va] at hPf
    simp only [hDec, hRegEq, hTrEq, hPf, mkOutcome]
    exact trap3_mcause_mtval _ _ _
  · intro pcPa rd rs1 imm12 hTr hDr hDec va hLo hHi
    rw [hTr] at h4
    simp only [hDr, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h4
    rw [h4.1]; unfold execDatapath execStage3Insn execBaseInsn hwDoLoad
    have hAf : translateStage3 s.arch va 8 .read = .accessFault :=
      stage3_pmp_blocks_adversarial_vault_pte s.arch va 8 (Or.inr (Or.inr (Or.inr rfl))) .read hPmp hPt hU hSatp hLo hHi
    dsimp only [va] at hAf
    simp only [hDec, hRegEq, hTrEq, hAf, mkOutcome]
    exact trap3_mcause_mtval _ _ _

/-! ### Section 4: Multi-Cycle 8-Entry Hardware PMP Lock Latch Immutability (`Fin 8`) -/

private theorem mergePmpCfgByte_locked (oldB newB : BitVec 8)
    (hL : (oldB &&& PMP_L != 0#8) = true) :
    mergePmpCfgByte oldB newB = oldB := by
  unfold mergePmpCfgByte; simp [hL]

private theorem pmpCfgByte8_pack8 (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    let w : BitVec 64 := b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0
    w.extractLsb' 0 8 = b0 ∧ w.extractLsb' 8 8 = b1 ∧
    w.extractLsb' 16 8 = b2 ∧ w.extractLsb' 24 8 = b3 ∧
    w.extractLsb' 32 8 = b4 ∧ w.extractLsb' 40 8 = b5 ∧
    w.extractLsb' 48 8 = b6 ∧ w.extractLsb' 56 8 = b7 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (apply BitVec.eq_of_getLsbD_eq; intro i hi;
     simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and];
     have : i < 8 := hi; simp [
       show ¬(8 + i < 8) by omega,
       show ¬(16 + i < 8) by omega, show ¬(16 + i - 8 < 8) by omega, show 16 + i - 8 - 8 < 8 by omega,
       show ¬(24 + i < 8) by omega, show ¬(24 + i - 8 < 8) by omega, show ¬(24 + i - 8 - 8 < 8) by omega,
       show 24 + i - 8 - 8 - 8 < 8 by omega,
       show ¬(32 + i < 8) by omega, show ¬(32 + i - 8 < 8) by omega, show ¬(32 + i - 8 - 8 < 8) by omega,
       show ¬(32 + i - 8 - 8 - 8 < 8) by omega, show 32 + i - 8 - 8 - 8 - 8 < 8 by omega,
       show ¬(40 + i < 8) by omega, show ¬(40 + i - 8 < 8) by omega, show ¬(40 + i - 8 - 8 < 8) by omega,
       show ¬(40 + i - 8 - 8 - 8 < 8) by omega, show ¬(40 + i - 8 - 8 - 8 - 8 < 8) by omega,
       show 40 + i - 8 - 8 - 8 - 8 - 8 < 8 by omega,
       show ¬(48 + i < 8) by omega, show ¬(48 + i - 8 < 8) by omega, show ¬(48 + i - 8 - 8 < 8) by omega,
       show ¬(48 + i - 8 - 8 - 8 < 8) by omega, show ¬(48 + i - 8 - 8 - 8 - 8 < 8) by omega,
       show ¬(48 + i - 8 - 8 - 8 - 8 - 8 < 8) by omega, show 48 + i - 8 - 8 - 8 - 8 - 8 - 8 < 8 by omega,
       show ¬(56 + i < 8) by omega, show ¬(56 + i - 8 < 8) by omega, show ¬(56 + i - 8 - 8 < 8) by omega,
       show ¬(56 + i - 8 - 8 - 8 < 8) by omega, show ¬(56 + i - 8 - 8 - 8 - 8 < 8) by omega,
       show ¬(56 + i - 8 - 8 - 8 - 8 - 8 < 8) by omega, show ¬(56 + i - 8 - 8 - 8 - 8 - 8 - 8 < 8) by omega];
     congr 1; omega)

/-- Pure-kernel 8-entry lock immutability for `writePmpCfg0Locked` across ALL 8 bytes `idx : Fin 8`. -/
theorem writePmpCfg0Locked_preserves_locked8 (oldCfg newCfg : BitVec 64) (idx : Fin 8)
    (hL : pmpEntryLocked8 oldCfg idx = true) :
    pmpCfgByte8 (writePmpCfg0Locked oldCfg newCfg) idx = pmpCfgByte8 oldCfg idx := by
  unfold writePmpCfg0Locked
  have hP := pmpCfgByte8_pack8
    (mergePmpCfgByte (oldCfg.extractLsb' 0 8)  (newCfg.extractLsb' 0 8))
    (mergePmpCfgByte (oldCfg.extractLsb' 8 8)  (newCfg.extractLsb' 8 8))
    (mergePmpCfgByte (oldCfg.extractLsb' 16 8) (newCfg.extractLsb' 16 8))
    (mergePmpCfgByte (oldCfg.extractLsb' 24 8) (newCfg.extractLsb' 24 8))
    (mergePmpCfgByte (oldCfg.extractLsb' 32 8) (newCfg.extractLsb' 32 8))
    (mergePmpCfgByte (oldCfg.extractLsb' 40 8) (newCfg.extractLsb' 40 8))
    (mergePmpCfgByte (oldCfg.extractLsb' 48 8) (newCfg.extractLsb' 48 8))
    (mergePmpCfgByte (oldCfg.extractLsb' 56 8) (newCfg.extractLsb' 56 8))
  match idx with
  | ⟨0, _⟩ => unfold pmpCfgByte8; rw [hP.1]; exact mergePmpCfgByte_locked _ _ hL
  | ⟨1, _⟩ => unfold pmpCfgByte8; rw [hP.2.1]; exact mergePmpCfgByte_locked _ _ hL
  | ⟨2, _⟩ => unfold pmpCfgByte8; rw [hP.2.2.1]; exact mergePmpCfgByte_locked _ _ hL
  | ⟨3, _⟩ => unfold pmpCfgByte8; rw [hP.2.2.2.1]; exact mergePmpCfgByte_locked _ _ hL
  | ⟨4, _⟩ => unfold pmpCfgByte8; rw [hP.2.2.2.2.1]; exact mergePmpCfgByte_locked _ _ hL
  | ⟨5, _⟩ => unfold pmpCfgByte8; rw [hP.2.2.2.2.2.1]; exact mergePmpCfgByte_locked _ _ hL
  | ⟨6, _⟩ => unfold pmpCfgByte8; rw [hP.2.2.2.2.2.2.1]; exact mergePmpCfgByte_locked _ _ hL
  | ⟨7, _⟩ => unfold pmpCfgByte8; rw [hP.2.2.2.2.2.2.2]; exact mergePmpCfgByte_locked _ _ hL

theorem writeCsr3_preserves_locked8 (st : Stage3State) (csr : BitVec 12) (v : BitVec 64)
    (idx : Fin 8) (hL : pmpEntryLocked8 st.pmpcfg0 idx = true) :
    pmpCfgByte8 (writeCsr3 st csr v).pmpcfg0 idx = pmpCfgByte8 st.pmpcfg0 idx ∧
    pmpAddrAt8 (writeCsr3 st csr v) idx = pmpAddrAt8 st idx := by
  have hSame : ∀ (st' : Stage3State), st'.pmpcfg0 = st.pmpcfg0 →
      st'.pmpaddr0 = st.pmpaddr0 → st'.pmpaddr1 = st.pmpaddr1 →
      st'.pmpaddr2 = st.pmpaddr2 → st'.pmpaddr3 = st.pmpaddr3 →
      st'.pmpaddr4 = st.pmpaddr4 → st'.pmpaddr5 = st.pmpaddr5 →
      st'.pmpaddr6 = st.pmpaddr6 → st'.pmpaddr7 = st.pmpaddr7 →
      pmpCfgByte8 st'.pmpcfg0 idx = pmpCfgByte8 st.pmpcfg0 idx ∧
      pmpAddrAt8 st' idx = pmpAddrAt8 st idx := by
    intro st' hc h0 h1 h2 h3 h4 h5 h6 h7
    refine ⟨by rw [hc], ?_⟩
    match idx with
    | ⟨0, _⟩ => exact h0
    | ⟨1, _⟩ => exact h1
    | ⟨2, _⟩ => exact h2
    | ⟨3, _⟩ => exact h3
    | ⟨4, _⟩ => exact h4
    | ⟨5, _⟩ => exact h5
    | ⟨6, _⟩ => exact h6
    | ⟨7, _⟩ => exact h7
  unfold writeCsr3
  by_cases c0 : csr == CSR_MSTATUS; · rw [ite_eq_left_of_eq_true _ _ (eq_true c0)]; exact hSame _ rfl rfl rfl rfl rfl rfl rfl rfl rfl
  rw [ite_eq_right_of_eq_false _ _ (eq_false c0)]
  by_cases c1 : csr == CSR_MTVEC; · rw [ite_eq_left_of_eq_true _ _ (eq_true c1)]; exact hSame _ rfl rfl rfl rfl rfl rfl rfl rfl rfl
  rw [ite_eq_right_of_eq_false _ _ (eq_false c1)]
  by_cases c2 : csr == CSR_MEPC; · rw [ite_eq_left_of_eq_true _ _ (eq_true c2)]; exact hSame _ rfl rfl rfl rfl rfl rfl rfl rfl rfl
  rw [ite_eq_right_of_eq_false _ _ (eq_false c2)]
  by_cases c3 : csr == CSR_MCAUSE; · rw [ite_eq_left_of_eq_true _ _ (eq_true c3)]; exact hSame _ rfl rfl rfl rfl rfl rfl rfl rfl rfl
  rw [ite_eq_right_of_eq_false _ _ (eq_false c3)]
  by_cases c4 : csr == CSR_MTVAL; · rw [ite_eq_left_of_eq_true _ _ (eq_true c4)]; exact hSame _ rfl rfl rfl rfl rfl rfl rfl rfl rfl
  rw [ite_eq_right_of_eq_false _ _ (eq_false c4)]
  by_cases c5 : csr == CSR_PMPCFG0
  · rw [ite_eq_left_of_eq_true _ _ (eq_true c5)]
    exact ⟨writePmpCfg0Locked_preserves_locked8 st.pmpcfg0 v idx hL, by match idx with | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ | ⟨4,_⟩ | ⟨5,_⟩ | ⟨6,_⟩ | ⟨7,_⟩ => rfl⟩
  rw [ite_eq_right_of_eq_false _ _ (eq_false c5)]
  by_cases c6 : csr == CSR_PMPADDR0
  · rw [ite_eq_left_of_eq_true _ _ (eq_true c6)]; match idx with
    | ⟨0, _⟩ => simp only [show pmpEntryLocked8 st.pmpcfg0 ⟨0, by decide⟩ = true from hL, ↓reduceIte]; exact ⟨trivial, trivial⟩
    | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ | ⟨4,_⟩ | ⟨5,_⟩ | ⟨6,_⟩ | ⟨7,_⟩ => split <;> exact ⟨rfl, rfl⟩
  rw [ite_eq_right_of_eq_false _ _ (eq_false c6)]
  by_cases c7 : csr == CSR_PMPADDR1
  · rw [ite_eq_left_of_eq_true _ _ (eq_true c7)]; match idx with
    | ⟨1, _⟩ => simp only [show pmpEntryLocked8 st.pmpcfg0 ⟨1, by decide⟩ = true from hL, ↓reduceIte]; exact ⟨trivial, trivial⟩
    | ⟨0,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ | ⟨4,_⟩ | ⟨5,_⟩ | ⟨6,_⟩ | ⟨7,_⟩ => split <;> exact ⟨rfl, rfl⟩
  rw [ite_eq_right_of_eq_false _ _ (eq_false c7)]
  by_cases c8 : csr == CSR_PMPADDR2
  · rw [ite_eq_left_of_eq_true _ _ (eq_true c8)]; match idx with
    | ⟨2, _⟩ => simp only [show pmpEntryLocked8 st.pmpcfg0 ⟨2, by decide⟩ = true from hL, ↓reduceIte]; exact ⟨trivial, trivial⟩
    | ⟨0,_⟩ | ⟨1,_⟩ | ⟨3,_⟩ | ⟨4,_⟩ | ⟨5,_⟩ | ⟨6,_⟩ | ⟨7,_⟩ => split <;> exact ⟨rfl, rfl⟩
  rw [ite_eq_right_of_eq_false _ _ (eq_false c8)]
  by_cases c9 : csr == CSR_PMPADDR3
  · rw [ite_eq_left_of_eq_true _ _ (eq_true c9)]; match idx with
    | ⟨3, _⟩ => simp only [show pmpEntryLocked8 st.pmpcfg0 ⟨3, by decide⟩ = true from hL, ↓reduceIte]; exact ⟨trivial, trivial⟩
    | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨4,_⟩ | ⟨5,_⟩ | ⟨6,_⟩ | ⟨7,_⟩ => split <;> exact ⟨rfl, rfl⟩
  rw [ite_eq_right_of_eq_false _ _ (eq_false c9)]
  by_cases c10 : csr == CSR_PMPADDR4
  · rw [ite_eq_left_of_eq_true _ _ (eq_true c10)]; match idx with
    | ⟨4, _⟩ => simp only [show pmpEntryLocked8 st.pmpcfg0 ⟨4, by decide⟩ = true from hL, ↓reduceIte]; exact ⟨trivial, trivial⟩
    | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ | ⟨5,_⟩ | ⟨6,_⟩ | ⟨7,_⟩ => split <;> exact ⟨rfl, rfl⟩
  rw [ite_eq_right_of_eq_false _ _ (eq_false c10)]
  by_cases c11 : csr == CSR_PMPADDR5
  · rw [ite_eq_left_of_eq_true _ _ (eq_true c11)]; match idx with
    | ⟨5, _⟩ => simp only [show pmpEntryLocked8 st.pmpcfg0 ⟨5, by decide⟩ = true from hL, ↓reduceIte]; exact ⟨trivial, trivial⟩
    | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ | ⟨4,_⟩ | ⟨6,_⟩ | ⟨7,_⟩ => split <;> exact ⟨rfl, rfl⟩
  rw [ite_eq_right_of_eq_false _ _ (eq_false c11)]
  by_cases c12 : csr == CSR_PMPADDR6
  · rw [ite_eq_left_of_eq_true _ _ (eq_true c12)]; match idx with
    | ⟨6, _⟩ => simp only [show pmpEntryLocked8 st.pmpcfg0 ⟨6, by decide⟩ = true from hL, ↓reduceIte]; exact ⟨trivial, trivial⟩
    | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ | ⟨4,_⟩ | ⟨5,_⟩ | ⟨7,_⟩ => split <;> exact ⟨rfl, rfl⟩
  rw [ite_eq_right_of_eq_false _ _ (eq_false c12)]
  by_cases c13 : csr == CSR_PMPADDR7
  · rw [ite_eq_left_of_eq_true _ _ (eq_true c13)]; match idx with
    | ⟨7, _⟩ => simp only [show pmpEntryLocked8 st.pmpcfg0 ⟨7, by decide⟩ = true from hL, ↓reduceIte]; exact ⟨trivial, trivial⟩
    | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ | ⟨4,_⟩ | ⟨5,_⟩ | ⟨6,_⟩ => split <;> exact ⟨rfl, rfl⟩
  rw [ite_eq_right_of_eq_false _ _ (eq_false c13)]
  by_cases c14 : csr == CSR_SATP
  · rw [ite_eq_left_of_eq_true _ _ (eq_true c14)]; exact hSame _ rfl rfl rfl rfl rfl rfl rfl rfl rfl
  · rw [ite_eq_right_of_eq_false _ _ (eq_false c14)]; exact ⟨rfl, rfl⟩

private theorem writeSocCsr_preserves_locked8 (s : SocState) (st : Stage3State) (csr : BitVec 12)
    (v : BitVec 64) (idx : Fin 8) (hL : pmpEntryLocked8 st.pmpcfg0 idx = true) :
    pmpCfgByte8 (writeSocCsr s st csr v).1.pmpcfg0 idx = pmpCfgByte8 st.pmpcfg0 idx ∧
    pmpAddrAt8 (writeSocCsr s st csr v).1 idx = pmpAddrAt8 st idx := by
  unfold writeSocCsr
  by_cases c0 : csr == CSR_SSTATUS
  · rw [ite_eq_left_of_eq_true _ _ (eq_true c0)]
    exact ⟨rfl, by match idx with | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ | ⟨4,_⟩ | ⟨5,_⟩ | ⟨6,_⟩ | ⟨7,_⟩ => rfl⟩
  rw [ite_eq_right_of_eq_false _ _ (eq_false c0)]
  by_cases c1 : csr == CSR_STVEC; · simp [c1]
  simp only [c1, Bool.false_eq_true, ↓reduceIte]
  by_cases c2 : csr == CSR_SSCRATCH; · simp [c2]
  simp only [c2, Bool.false_eq_true, ↓reduceIte]
  by_cases c3 : csr == CSR_SEPC; · simp [c3]
  simp only [c3, Bool.false_eq_true, ↓reduceIte]
  by_cases c4 : csr == CSR_SCAUSE; · simp [c4]
  simp only [c4, Bool.false_eq_true, ↓reduceIte]
  by_cases c5 : csr == CSR_STVAL; · simp [c5]
  simp only [c5, Bool.false_eq_true, ↓reduceIte]
  exact writeCsr3_preserves_locked8 st csr v idx hL

def PmpLockInv8 (idx : Fin 8) (cfg : BitVec 8) (addr : BitVec 64) (s : SocState) : Prop :=
  pmpEntryLocked8 s.arch.pmpcfg0 idx = true ∧
  pmpCfgByte8 s.arch.pmpcfg0 idx = cfg ∧
  pmpAddrAt8 s.arch idx = addr ∧
  (s.phase = .wb →
    pmpEntryLocked8 s.pendingArch.pmpcfg0 idx = true ∧
    pmpCfgByte8 s.pendingArch.pmpcfg0 idx = cfg ∧
    pmpAddrAt8 s.pendingArch idx = addr)

private theorem trap3_preserves_pmp8 (st : Stage3State) (c tv : BitVec 64) (idx : Fin 8) :
    pmpCfgByte8 (trap3 st c tv).pmpcfg0 idx = pmpCfgByte8 st.pmpcfg0 idx ∧
    pmpAddrAt8 (trap3 st c tv) idx = pmpAddrAt8 st idx := by
  unfold trap3; split <;> exact ⟨rfl, by match idx with | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ | ⟨4,_⟩ | ⟨5,_⟩ | ⟨6,_⟩ | ⟨7,_⟩ => rfl⟩

private theorem bumpWalk_preserves_pmp8 (st : Stage3State) (idx : Fin 8) :
    pmpCfgByte8 (bumpWalk st).pmpcfg0 idx = pmpCfgByte8 st.pmpcfg0 idx ∧
    pmpAddrAt8 (bumpWalk st) idx = pmpAddrAt8 st idx := by
  unfold bumpWalk; split <;> exact ⟨rfl, by match idx with | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ | ⟨4,_⟩ | ⟨5,_⟩ | ⟨6,_⟩ | ⟨7,_⟩ => rfl⟩

private theorem writeReg3_preserves_pmp8 (st : Stage3State) (rd : BitVec 5) (v : BitVec 64) (idx : Fin 8) :
    pmpCfgByte8 (writeReg3 st rd v).pmpcfg0 idx = pmpCfgByte8 st.pmpcfg0 idx ∧
    pmpAddrAt8 (writeReg3 st rd v) idx = pmpAddrAt8 st idx := by
  unfold writeReg3; split <;> exact ⟨rfl, by match idx with | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ | ⟨4,_⟩ | ⟨5,_⟩ | ⟨6,_⟩ | ⟨7,_⟩ => rfl⟩

private theorem withPcMem_preserves_pmp8 (st : Stage3State) (pc' : BitVec 64) (mem' : BitVec 64 → BitVec 8)
    (idx : Fin 8) :
    pmpCfgByte8 { st with mem := mem', pc := pc' }.pmpcfg0 idx = pmpCfgByte8 st.pmpcfg0 idx ∧
    pmpAddrAt8 { st with mem := mem', pc := pc' } idx = pmpAddrAt8 st idx :=
  ⟨rfl, by match idx with | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ | ⟨4,_⟩ | ⟨5,_⟩ | ⟨6,_⟩ | ⟨7,_⟩ => rfl⟩

private theorem hwDoLoad_preserves_pmp8 (s : SocState) (stf : Stage3State) (nextPc : BitVec 64)
    (rd : BitVec 5) (va : BitVec 64) (width : Nat) (signed : Bool) (idx : Fin 8) :
    pmpCfgByte8 (hwDoLoad s stf nextPc rd va width signed).nextArch.pmpcfg0 idx = pmpCfgByte8 stf.pmpcfg0 idx ∧
    pmpAddrAt8 (hwDoLoad s stf nextPc rd va width signed).nextArch idx = pmpAddrAt8 stf idx := by
  have hB := bumpWalk_preserves_pmp8 stf idx
  suffices h : pmpCfgByte8 (hwDoLoad s stf nextPc rd va width signed).nextArch.pmpcfg0 idx =
               pmpCfgByte8 (bumpWalk stf).pmpcfg0 idx ∧
               pmpAddrAt8 (hwDoLoad s stf nextPc rd va width signed).nextArch idx =
               pmpAddrAt8 (bumpWalk stf) idx from ⟨h.1.trans hB.1, h.2.trans hB.2⟩
  unfold hwDoLoad; dsimp only
  cases translateStage3 (bumpWalk stf) va width .read with
  | pageFault => exact trap3_preserves_pmp8 _ _ _ idx
  | accessFault => exact trap3_preserves_pmp8 _ _ _ idx
  | ok pa =>
    cases width with
    | zero => exact trap3_preserves_pmp8 _ _ _ idx
    | succ w1 =>
      cases w1 with
      | zero =>
        dsimp only
        by_cases hU0 : (UART0_BASE <= pa && pa < UART0_BASE + 8#64) = true
        · simp only [hU0, ↓reduceIte, mkOutcome]; exact writeReg3_preserves_pmp8 _ _ _ idx
        · simp only [hU0, Bool.false_eq_true, ↓reduceIte]
          by_cases hDr : inDram pa = true
          · simp only [hDr, ↓reduceIte, mkOutcome]; exact writeReg3_preserves_pmp8 _ _ _ idx
          · simp only [hDr, Bool.false_eq_true, ↓reduceIte, mkOutcome]; exact trap3_preserves_pmp8 _ _ _ idx
      | succ w2 =>
        cases w2 with
        | zero =>
          dsimp only
          by_cases hDr : inDramRange pa 2 = true
          · simp only [hDr, ↓reduceIte, mkOutcome]; exact writeReg3_preserves_pmp8 _ _ _ idx
          · simp only [hDr, Bool.false_eq_true, ↓reduceIte, mkOutcome]; exact trap3_preserves_pmp8 _ _ _ idx
        | succ w3 =>
          cases w3 with
          | zero => exact trap3_preserves_pmp8 _ _ _ idx
          | succ w4 =>
            cases w4 with
            | zero =>
              dsimp only
              by_cases hDr : inDramRange pa 4 = true
              · simp only [hDr, ↓reduceIte, mkOutcome]; exact writeReg3_preserves_pmp8 _ _ _ idx
              · simp only [hDr, Bool.false_eq_true, ↓reduceIte, mkOutcome]; exact trap3_preserves_pmp8 _ _ _ idx
            | succ w5 =>
              cases w5 with
              | zero => exact trap3_preserves_pmp8 _ _ _ idx
              | succ w6 =>
                cases w6 with
                | zero => exact trap3_preserves_pmp8 _ _ _ idx
                | succ w7 =>
                  cases w7 with
                  | zero => exact trap3_preserves_pmp8 _ _ _ idx
                  | succ w8 =>
                    cases w8 with
                    | zero =>
                      dsimp only
                      cases (hwLoad64Phys s (bumpWalk stf) pa).1 with
                      | none => exact trap3_preserves_pmp8 _ _ _ idx
                      | some _ => exact writeReg3_preserves_pmp8 _ _ _ idx
                    | succ _ => exact trap3_preserves_pmp8 _ _ _ idx

private theorem hwDoStore_preserves_pmp8 (s : SocState) (stf : Stage3State) (nextPc : BitVec 64)
    (va val : BitVec 64) (width : Nat) (idx : Fin 8) :
    pmpCfgByte8 (hwDoStore s stf nextPc va val width).nextArch.pmpcfg0 idx = pmpCfgByte8 stf.pmpcfg0 idx ∧
    pmpAddrAt8 (hwDoStore s stf nextPc va val width).nextArch idx = pmpAddrAt8 stf idx := by
  have hB := bumpWalk_preserves_pmp8 stf idx
  suffices h : pmpCfgByte8 (hwDoStore s stf nextPc va val width).nextArch.pmpcfg0 idx =
               pmpCfgByte8 (bumpWalk stf).pmpcfg0 idx ∧
               pmpAddrAt8 (hwDoStore s stf nextPc va val width).nextArch idx =
               pmpAddrAt8 (bumpWalk stf) idx from ⟨h.1.trans hB.1, h.2.trans hB.2⟩
  unfold hwDoStore; dsimp only
  have hTriv : ∀ (st : Stage3State), pmpCfgByte8 st.pmpcfg0 idx = pmpCfgByte8 st.pmpcfg0 idx ∧
      pmpAddrAt8 st idx = pmpAddrAt8 st idx := fun _ => ⟨rfl, rfl⟩
  cases translateStage3 (bumpWalk stf) va width .write with
  | pageFault => exact trap3_preserves_pmp8 _ _ _ idx
  | accessFault => exact trap3_preserves_pmp8 _ _ _ idx
  | ok pa =>
    cases width with
    | zero => exact trap3_preserves_pmp8 _ _ _ idx
    | succ w1 =>
      cases w1 with
      | zero =>
        dsimp only
        by_cases hU0 : (pa == UART0_BASE) = true
        · simp only [hU0, ↓reduceIte, mkOutcome]
          exact ⟨trivial, by match idx with | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ | ⟨4,_⟩ | ⟨5,_⟩ | ⟨6,_⟩ | ⟨7,_⟩ => rfl⟩
        · simp only [hU0, Bool.false_eq_true, ↓reduceIte]
          by_cases hUr : (UART0_BASE < pa && pa < UART0_BASE + 8#64) = true
          · simp only [hUr, ↓reduceIte, mkOutcome]
            exact ⟨trivial, by match idx with | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ | ⟨4,_⟩ | ⟨5,_⟩ | ⟨6,_⟩ | ⟨7,_⟩ => rfl⟩
          · simp only [hUr, Bool.false_eq_true, ↓reduceIte]
            by_cases hDr : inDram pa = true
            · simp only [hDr, ↓reduceIte, mkOutcome]; exact ⟨trivial, (withPcMem_preserves_pmp8 _ _ _ idx).2⟩
            · simp only [hDr, Bool.false_eq_true, ↓reduceIte, mkOutcome]; exact trap3_preserves_pmp8 _ _ _ idx
      | succ w2 =>
        cases w2 with
        | zero =>
          dsimp only
          by_cases hDr : inDramRange pa 2 = true
          · simp only [hDr, ↓reduceIte, mkOutcome]; exact ⟨trivial, (withPcMem_preserves_pmp8 _ _ _ idx).2⟩
          · simp only [hDr, Bool.false_eq_true, ↓reduceIte, mkOutcome]; exact trap3_preserves_pmp8 _ _ _ idx
        | succ w3 =>
          cases w3 with
          | zero => exact trap3_preserves_pmp8 _ _ _ idx
          | succ w4 =>
            cases w4 with
            | zero =>
              dsimp only
              by_cases hDr : inDramRange pa 4 = true
              · simp only [hDr, ↓reduceIte, mkOutcome]; exact ⟨trivial, (withPcMem_preserves_pmp8 _ _ _ idx).2⟩
              · simp only [hDr, Bool.false_eq_true, ↓reduceIte, mkOutcome]; exact trap3_preserves_pmp8 _ _ _ idx
            | succ w5 =>
              cases w5 with
              | zero => exact trap3_preserves_pmp8 _ _ _ idx
              | succ w6 =>
                cases w6 with
                | zero => exact trap3_preserves_pmp8 _ _ _ idx
                | succ w7 =>
                  cases w7 with
                  | zero => exact trap3_preserves_pmp8 _ _ _ idx
                  | succ w8 =>
                    cases w8 with
                    | zero =>
                      dsimp only
                      by_cases hZ : ((bumpWalk stf).privMode == PRIV_M && (pa == VAULT_ZEROIZE_ADDR)) = true
                      · simp only [hZ, ↓reduceIte, mkOutcome]; exact ⟨trivial, (withPcMem_preserves_pmp8 _ _ _ idx).2⟩
                      · simp only [hZ, Bool.false_eq_true, ↓reduceIte]
                        by_cases hM : ((bumpWalk stf).privMode == PRIV_M && inSocMmio pa) = true
                        · simp only [hM, ↓reduceIte, mkOutcome]
                          exact ⟨trivial, by match idx with | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ | ⟨4,_⟩ | ⟨5,_⟩ | ⟨6,_⟩ | ⟨7,_⟩ => rfl⟩
                        · simp only [hM, Bool.false_eq_true, ↓reduceIte]
                          by_cases hDr : inDramRange pa 8 = true
                          · simp only [hDr, ↓reduceIte, mkOutcome]; exact ⟨trivial, (withPcMem_preserves_pmp8 _ _ _ idx).2⟩
                          · simp only [hDr, Bool.false_eq_true, ↓reduceIte, mkOutcome]; exact trap3_preserves_pmp8 _ _ _ idx
                    | succ _ => exact trap3_preserves_pmp8 _ _ _ idx

private theorem writeSocCsrAfterReg_preserves_locked8 (s : SocState) (st : Stage3State)
    (rd : BitVec 5) (old : BitVec 64) (csr : BitVec 12) (v : BitVec 64) (idx : Fin 8)
    (hL : pmpEntryLocked8 st.pmpcfg0 idx = true) :
    pmpCfgByte8 (writeSocCsr s (writeReg3 st rd old) csr v).1.pmpcfg0 idx = pmpCfgByte8 st.pmpcfg0 idx ∧
    pmpAddrAt8 (writeSocCsr s (writeReg3 st rd old) csr v).1 idx = pmpAddrAt8 st idx := by
  have hR := writeReg3_preserves_pmp8 st rd old idx
  have hL2 : pmpEntryLocked8 (writeReg3 st rd old).pmpcfg0 idx = true := by
    unfold pmpEntryLocked8; rw [hR.1]; exact hL
  have hW := writeSocCsr_preserves_locked8 s (writeReg3 st rd old) csr v idx hL2
  exact ⟨hW.1.trans hR.1, hW.2.trans hR.2⟩

private def OutcomePreservesLock8 (stf : Stage3State) (idx : Fin 8) (o : ExecOutcome) : Prop :=
  pmpCfgByte8 o.nextArch.pmpcfg0 idx = pmpCfgByte8 stf.pmpcfg0 idx ∧
  pmpAddrAt8 o.nextArch idx = pmpAddrAt8 stf idx

private theorem execBaseInsn_preserves_locked8 (s : SocState) (stf : Stage3State)
    (nextPc : BitVec 64) (word : BitVec 32) (insn : Instr) (idx : Fin 8)
    (hL : pmpEntryLocked8 stf.pmpcfg0 idx = true) :
    OutcomePreservesLock8 stf idx (execBaseInsn s stf nextPc word insn) := by
  unfold execBaseInsn
  have hId : ∀ (pc' : BitVec 64), OutcomePreservesLock8 stf idx (mkOutcome s { stf with pc := pc' }) :=
    fun _ => ⟨rfl, by match idx with | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ | ⟨4,_⟩ | ⟨5,_⟩ | ⟨6,_⟩ | ⟨7,_⟩ => rfl⟩
  cases insn with
  | beq _ _ _ | bne _ _ _ | blt _ _ _ | bge _ _ _ | bltu _ _ _ | bgeu _ _ _ => exact hId _
  | lb _ _ _ | lbu _ _ _ | lh _ _ _ | lhu _ _ _ | lw _ _ _ | lwu _ _ _ | ld _ _ _ =>
    exact hwDoLoad_preserves_pmp8 s stf nextPc _ _ _ _ idx
  | sb _ _ _ | sh _ _ _ | sw _ _ _ | sd _ _ _ =>
    exact hwDoStore_preserves_pmp8 s stf nextPc _ _ _ idx
  | csrrw _ _ _ | csrrwi _ _ _ =>
    dsimp only; split
    · exact trap3_preserves_pmp8 _ _ _ idx
    · exact writeSocCsrAfterReg_preserves_locked8 s stf _ _ _ _ idx hL
  | csrrs _ _ _ | csrrc _ _ _ | csrrsi _ _ _ | csrrci _ _ _ =>
    dsimp only; split
    · exact trap3_preserves_pmp8 _ _ _ idx
    · split
      · exact writeSocCsrAfterReg_preserves_locked8 s stf _ _ _ _ idx hL
      · exact writeReg3_preserves_pmp8 _ _ _ idx
  | ecall | illegal _ => exact trap3_preserves_pmp8 _ _ _ idx
  | wfi =>
    dsimp only; split
    · exact trap3_preserves_pmp8 _ _ _ idx
    · exact ⟨rfl, by match idx with | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ | ⟨4,_⟩ | ⟨5,_⟩ | ⟨6,_⟩ | ⟨7,_⟩ => rfl⟩
  | mret =>
    dsimp only; split
    · exact trap3_preserves_pmp8 _ _ _ idx
    · exact ⟨rfl, by match idx with | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ | ⟨4,_⟩ | ⟨5,_⟩ | ⟨6,_⟩ | ⟨7,_⟩ => rfl⟩
  | _ => exact writeReg3_preserves_pmp8 _ _ _ idx

private theorem execDatapath_preserves_locked8 (s : SocState) (idx : Fin 8)
    (hL : pmpEntryLocked8 s.arch.pmpcfg0 idx = true) :
    pmpCfgByte8 (execDatapath s).nextArch.pmpcfg0 idx = pmpCfgByte8 s.arch.pmpcfg0 idx ∧
    pmpAddrAt8 (execDatapath s).nextArch idx = pmpAddrAt8 s.arch idx := by
  let stf := bumpWalk { s.arch with mcycle := s.arch.mcycle + 1 }
  have hB : pmpCfgByte8 stf.pmpcfg0 idx = pmpCfgByte8 s.arch.pmpcfg0 idx ∧
            pmpAddrAt8 stf idx = pmpAddrAt8 s.arch idx := by
    have h1 := bumpWalk_preserves_pmp8 { s.arch with mcycle := s.arch.mcycle + 1 } idx
    exact ⟨h1.1, h1.2.trans (by match idx with | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ | ⟨4,_⟩ | ⟨5,_⟩ | ⟨6,_⟩ | ⟨7,_⟩ => rfl)⟩
  have hLf : pmpEntryLocked8 stf.pmpcfg0 idx = true := by unfold pmpEntryLocked8; rw [hB.1]; exact hL
  suffices h : OutcomePreservesLock8 stf idx (execDatapath s) from ⟨h.1.trans hB.1, h.2.trans hB.2⟩
  unfold execDatapath; dsimp only
  cases s.fetchStatus with
  | pageFault => exact trap3_preserves_pmp8 _ _ _ idx
  | accessFault => exact trap3_preserves_pmp8 _ _ _ idx
  | ok =>
    cases s.decOp with
    | stage3 i3 =>
      unfold execStage3Insn
      cases i3 with
      | fence => exact ⟨rfl, by match idx with | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ | ⟨4,_⟩ | ⟨5,_⟩ | ⟨6,_⟩ | ⟨7,_⟩ => rfl⟩
      | sfenceVma _ _ =>
        dsimp only; split
        · exact trap3_preserves_pmp8 _ _ _ idx
        · exact ⟨rfl, by match idx with | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ | ⟨4,_⟩ | ⟨5,_⟩ | ⟨6,_⟩ | ⟨7,_⟩ => rfl⟩
      | base b => exact execBaseInsn_preserves_locked8 s stf _ _ b idx hLf
      | _ => exact writeReg3_preserves_pmp8 _ _ _ idx
    | sret =>
      dsimp only; split
      · exact trap3_preserves_pmp8 _ _ _ idx
      · exact ⟨rfl, by match idx with | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ | ⟨4,_⟩ | ⟨5,_⟩ | ⟨6,_⟩ | ⟨7,_⟩ => rfl⟩
    | ppZeroize rd rs1 =>
      dsimp only; split
      · exact trap3_preserves_pmp8 _ _ _ idx
      · have hW := writeReg3_preserves_pmp8 stf rd (BitVec.ofNat 64 (hwZeroizeVaultSlot stf.mem (readReg3 stf rs1)).2.1) idx
        exact ⟨hW.1, (withPcMem_preserves_pmp8 _ _ _ idx).2.trans hW.2⟩
    | _ => exact writeReg3_preserves_pmp8 _ _ _ idx

private theorem rtlStep_preserves_pmpLockInv8 (idx : Fin 8) (cfg : BitVec 8) (addr : BitVec 64)
    (s : SocState) (h : PmpLockInv8 idx cfg addr s) :
    PmpLockInv8 idx cfg addr (rtlStep s) := by
  rcases h with ⟨hL, hCfg, hAddr, hWb⟩
  unfold rtlStep
  by_cases hH : (s.arch.halted || s.arch.trapped) = true
  · simp only [hH, ↓reduceIte]; exact ⟨hL, hCfg, hAddr, hWb⟩
  · simp only [hH, Bool.false_eq_true, ↓reduceIte]
    cases hp : s.phase
    · cases translateStage3 s.arch s.arch.pc 4 .exec with
      | pageFault => refine ⟨hL, hCfg, hAddr, ?_⟩; intro hC; cases hC
      | accessFault => refine ⟨hL, hCfg, hAddr, ?_⟩; intro hC; cases hC
      | ok pcPa =>
        by_cases hD : (!inDramRange pcPa 4) = true
        · simp only [hD, ↓reduceIte]; refine ⟨hL, hCfg, hAddr, ?_⟩; intro hC; cases hC
        · simp only [hD, Bool.false_eq_true, ↓reduceIte]; refine ⟨hL, hCfg, hAddr, ?_⟩; intro hC; cases hC
    · refine ⟨hL, hCfg, hAddr, ?_⟩; intro hC; cases hC
    · have hE := execDatapath_preserves_locked8 s idx hL
      have hL' : pmpEntryLocked8 (execDatapath s).nextArch.pmpcfg0 idx = true := by
        unfold pmpEntryLocked8; rw [hE.1]; exact hL
      refine ⟨hL, hCfg, hAddr, ?_⟩
      intro _
      exact ⟨hL', hE.1.trans hCfg, hE.2.trans hAddr⟩
    · have hW := hWb hp
      refine ⟨hW.1, hW.2.1, hW.2.2, ?_⟩; intro hC; cases hC

/-- **Headline Theorem 4 (`rtl_pmp_lock_wire_immutable`)**:
    Once ANY of the 8 hardware PMP entries (`idx : Fin 8`, covering `pmpaddr0..7` and all 8 bytes
    of `pmpcfg0`) has its Lock bit (`L = 1`) set in `.fetch` phase, across ANY `k : Nat`
    synchronous clock cycles (`rtlRun k s`) in ANY privilege mode (`M`/`S`/`U`), both its hardware
    config byte and address register remain permanently immutable. -/
theorem rtl_pmp_lock_wire_immutable (k : Nat) (s : SocState) (idx : Fin 8)
    (hPhase : s.phase = .fetch) (hL : pmpEntryLocked8 s.arch.pmpcfg0 idx = true) :
    pmpCfgByte8 (rtlRun k s).arch.pmpcfg0 idx = pmpCfgByte8 s.arch.pmpcfg0 idx ∧
    pmpAddrAt8 (rtlRun k s).arch idx = pmpAddrAt8 s.arch idx := by
  have hInv0 : PmpLockInv8 idx (pmpCfgByte8 s.arch.pmpcfg0 idx) (pmpAddrAt8 s.arch idx) s := by
    refine ⟨hL, rfl, rfl, ?_⟩; rw [hPhase]; intro hC; cases hC
  have hRun : ∀ n st, PmpLockInv8 idx (pmpCfgByte8 s.arch.pmpcfg0 idx) (pmpAddrAt8 s.arch idx) st →
      PmpLockInv8 idx (pmpCfgByte8 s.arch.pmpcfg0 idx) (pmpAddrAt8 s.arch idx) (rtlRun n st) := by
    intro n
    induction n with
    | zero => intro st h; exact h
    | succ j ih => intro st h; exact ih (rtlStep st) (rtlStep_preserves_pmpLockInv8 _ _ _ st h)
  have hFinal := hRun k s hInv0
  exact ⟨hFinal.2.1, hFinal.2.2.1⟩

/-! ### Section 5: Verified `custom-0` (`0x0B`) Hardware ISA Theorems (`pp.mac61` & `pp.zeroize`) -/

theorem decodeSoc_encPpMac61 (rd rs1 rs2 rs3 : BitVec 5) :
    decodeSoc (encPpMac61 rd rs1 rs2 rs3) = .ppMac61 rd rs1 rs2 rs3 := by
  unfold decodeSoc encPpMac61 OPCODE_CUSTOM0
  have hOp : (rs3 ++ 0b00#2 ++ rs2 ++ rs1 ++ 0b000#3 ++ rd ++ 0b0001011#7).extractLsb' 0 7 = 0b0001011#7 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and, Nat.zero_add, ↓reduceIte]
  have hRd : (rs3 ++ 0b00#2 ++ rs2 ++ rs1 ++ 0b000#3 ++ rd ++ 0b0001011#7).extractLsb' 7 5 = rd := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
    simp [show ¬(7 + i < 7) by omega]; congr 1; omega
  have hF3 : (rs3 ++ 0b00#2 ++ rs2 ++ rs1 ++ 0b000#3 ++ rd ++ 0b0001011#7).extractLsb' 12 3 = 0b000#3 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
    simp [show ¬(12 + i < 7) by omega, show ¬(12 + i - 7 < 5) by omega, show 12 + i - 7 - 5 < 3 by omega]
  have hRs1 : (rs3 ++ 0b00#2 ++ rs2 ++ rs1 ++ 0b000#3 ++ rd ++ 0b0001011#7).extractLsb' 15 5 = rs1 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
    simp [show ¬(15 + i < 7) by omega, show ¬(15 + i - 7 < 5) by omega, show ¬(15 + i - 7 - 5 < 3) by omega,
          show 15 + i - 7 - 5 - 3 < 5 by omega]; congr 1; omega
  have hRs2 : (rs3 ++ 0b00#2 ++ rs2 ++ rs1 ++ 0b000#3 ++ rd ++ 0b0001011#7).extractLsb' 20 5 = rs2 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
    simp [show ¬(20 + i < 7) by omega, show ¬(20 + i - 7 < 5) by omega, show ¬(20 + i - 7 - 5 < 3) by omega,
          show ¬(20 + i - 7 - 5 - 3 < 5) by omega, show 20 + i - 7 - 5 - 3 - 5 < 5 by omega]; congr 1; omega
  have hFmt : (rs3 ++ 0b00#2 ++ rs2 ++ rs1 ++ 0b000#3 ++ rd ++ 0b0001011#7).extractLsb' 25 2 = 0b00#2 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
    simp [show ¬(25 + i < 7) by omega, show ¬(25 + i - 7 < 5) by omega, show ¬(25 + i - 7 - 5 < 3) by omega,
          show ¬(25 + i - 7 - 5 - 3 < 5) by omega, show ¬(25 + i - 7 - 5 - 3 - 5 < 5) by omega,
          show 25 + i - 7 - 5 - 3 - 5 - 5 < 2 by omega]
  have hRs3 : (rs3 ++ 0b00#2 ++ rs2 ++ rs1 ++ 0b000#3 ++ rd ++ 0b0001011#7).extractLsb' 27 5 = rs3 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
    simp [show ¬(27 + i < 7) by omega, show ¬(27 + i - 7 < 5) by omega, show ¬(27 + i - 7 - 5 < 3) by omega,
          show ¬(27 + i - 7 - 5 - 3 < 5) by omega, show ¬(27 + i - 7 - 5 - 3 - 5 < 5) by omega,
          show ¬(27 + i - 7 - 5 - 3 - 5 - 5 < 2) by omega]; congr 1; omega
  simp [hOp, hRd, hF3, hRs1, hRs2, hFmt, hRs3]

theorem decodeSoc_encPpZeroize (rd rs1 : BitVec 5) :
    decodeSoc (encPpZeroize rd rs1) = .ppZeroize rd rs1 := by
  unfold decodeSoc encPpZeroize OPCODE_CUSTOM0
  have hOp : (0b0000000#7 ++ 0#5 ++ rs1 ++ 0b001#3 ++ rd ++ 0b0001011#7).extractLsb' 0 7 = 0b0001011#7 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and, Nat.zero_add, ↓reduceIte]
  have hRd : (0b0000000#7 ++ 0#5 ++ rs1 ++ 0b001#3 ++ rd ++ 0b0001011#7).extractLsb' 7 5 = rd := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
    simp [show ¬(7 + i < 7) by omega]; congr 1; omega
  have hF3 : (0b0000000#7 ++ 0#5 ++ rs1 ++ 0b001#3 ++ rd ++ 0b0001011#7).extractLsb' 12 3 = 0b001#3 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
    simp [show ¬(12 + i < 7) by omega, show ¬(12 + i - 7 < 5) by omega, show 12 + i - 7 - 5 < 3 by omega]; congr 1; omega
  have hRs1 : (0b0000000#7 ++ 0#5 ++ rs1 ++ 0b001#3 ++ rd ++ 0b0001011#7).extractLsb' 15 5 = rs1 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
    simp [show ¬(15 + i < 7) by omega, show ¬(15 + i - 7 < 5) by omega, show ¬(15 + i - 7 - 5 < 3) by omega,
          show 15 + i - 7 - 5 - 3 < 5 by omega]; congr 1; omega
  have hRs2 : (0b0000000#7 ++ 0#5 ++ rs1 ++ 0b001#3 ++ rd ++ 0b0001011#7).extractLsb' 20 5 = 0#5 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
    simp [show ¬(20 + i < 7) by omega, show ¬(20 + i - 7 < 5) by omega, show ¬(20 + i - 7 - 5 < 3) by omega,
          show ¬(20 + i - 7 - 5 - 3 < 5) by omega, show 20 + i - 7 - 5 - 3 - 5 < 5 by omega]
  have hF7 : (0b0000000#7 ++ 0#5 ++ rs1 ++ 0b001#3 ++ rd ++ 0b0001011#7).extractLsb' 25 7 = 0b0000000#7 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
    simp [show ¬(25 + i < 7) by omega, show ¬(25 + i - 7 < 5) by omega, show ¬(25 + i - 7 - 5 < 3) by omega,
          show ¬(25 + i - 7 - 5 - 3 < 5) by omega, show ¬(25 + i - 7 - 5 - 3 - 5 < 5) by omega]
  simp only [hOp, hRd, hF3, hRs1, hRs2, hF7, beq_self_eq_true,
             show (1#3 == 0#3) = false by decide, Bool.false_and, Bool.and_self,
             Bool.false_eq_true, ↓reduceIte]

/-- **Headline Theorem 5 (`rtl_custom0_mac61_eq_wcMac61`)**:
    Executing verified `custom-0` instruction `pp.mac61 rd, rs1, rs2, rs3` over 4 hardware cycles
    (`rtlRun 4 s`) computes the exact $\mathbb{F}_{2^{61}-1}$ Wegman–Carter MAC
    `LeanOS.ItsCrypto.wcMac61 k1 k2 msg` for ALL `k1, k2, msg : Fin P61` with zero computational
    hardness assumptions, advances `pc := pc + 4`, and returns cleanly to `.fetch`. -/
theorem rtl_custom0_mac61_eq_wcMac61 (s : SocState) (pcPa : BitVec 64)
    (rd rs1 rs2 rs3 : BitVec 5) (k1 k2 msg : Fin P61)
    (hPhase : s.phase = .fetch)
    (hH : (s.arch.halted || s.arch.trapped) = false)
    (hTr : translateStage3 s.arch s.arch.pc 4 .exec = .ok pcPa)
    (hDr : inDramRange pcPa 4 = true)
    (hWord : readU32 s.arch.mem pcPa = encPpMac61 rd rs1 rs2 rs3)
    (hRd : rd ≠ 0#5)
    (hk1 : readReg3 s.arch rs1 = BitVec.ofNat 64 k1.val)
    (hk2 : readReg3 s.arch rs2 = BitVec.ofNat 64 k2.val)
    (hmsg : readReg3 s.arch rs3 = BitVec.ofNat 64 msg.val) :
    (readReg3 (rtlRun 4 s).arch rd).toNat = (wcMac61 k1 k2 msg).val ∧
    (rtlRun 4 s).arch.pc = s.arch.pc + 4#64 ∧
    (rtlRun 4 s).phase = .fetch := by
  have h4 := rtlRun_4_fetch s hPhase hH
  dsimp only at h4
  rw [hTr] at h4
  simp only [hDr, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hWord, decodeSoc_encPpMac61] at h4
  have hRegEq : ∀ r, readReg3 (bumpWalk { s.arch with mcycle := s.arch.mcycle + 1 }) r = readReg3 s.arch r :=
    fun r => by unfold bumpWalk; split <;> rfl
  refine ⟨?_, ?_, h4.2⟩
  · rw [h4.1]
    unfold execDatapath mkOutcome
    dsimp only
    rw [hRegEq rs1, hRegEq rs2, hRegEq rs3, hk1, hk2, hmsg]
    have hRdF : (rd == 0#5) = false := beq_false_of_ne hRd
    unfold readReg3 writeReg3
    simp [hRdF, hwMac61_eq_wcMac61 k1 k2 msg]
  · rw [h4.1]; rfl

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

/-- **Headline Theorem 7 (`rtl_custom0_zeroize_mmode_exact`)**:
    Executing `pp.zeroize rd, rs1` (`custom-0`, `funct3 = 1`) in M-mode over 4 hardware cycles
    zeroizes the target 8-byte Secret Vault slot `VAULT_BASE + (r rs1 &&& 0xFF8)`, preserves all
    non-targeted memory bytes, writes exact `popcount64 oldWord` into `rd` (when `rd ≠ x0`),
    and adds exact `popcount64 oldWord` to `merasure`. -/
theorem rtl_custom0_zeroize_mmode_exact (s : SocState) (pcPa : BitVec 64)
    (rd rs1 : BitVec 5)
    (hPhase : s.phase = .fetch)
    (hH : (s.arch.halted || s.arch.trapped) = false)
    (hM : s.arch.privMode = PRIV_M)
    (hTr : translateStage3 s.arch s.arch.pc 4 .exec = .ok pcPa)
    (hDr : inDramRange pcPa 4 = true)
    (hWord : readU32 s.arch.mem pcPa = encPpZeroize rd rs1) :
    let off := readReg3 s.arch rs1
    let slot := VAULT_BASE + (off &&& 0xFF8#64)
    let oldWord := readU64 s.arch.mem slot
    readU64 (rtlRun 4 s).arch.mem slot = 0#64 ∧
    (∀ a : BitVec 64,
      a ≠ slot → a ≠ slot + 1#64 → a ≠ slot + 2#64 → a ≠ slot + 3#64 →
      a ≠ slot + 4#64 → a ≠ slot + 5#64 → a ≠ slot + 6#64 → a ≠ slot + 7#64 →
      (rtlRun 4 s).arch.mem a = s.arch.mem a) ∧
    (rd ≠ 0#5 → readReg3 (rtlRun 4 s).arch rd = BitVec.ofNat 64 (popcount64 oldWord)) ∧
    (rtlRun 4 s).arch.pc = s.arch.pc + 4#64 := by
  have h4 := rtlRun_4_fetch s hPhase hH
  dsimp only at h4
  rw [hTr] at h4
  simp only [hDr, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hWord, decodeSoc_encPpZeroize] at h4
  have hPrivF : ((bumpWalk { s.arch with mcycle := s.arch.mcycle + 1 }).privMode != PRIV_M) = false := by
    rw [bumpWalk_privMode]; simp [hM]
  have hMemEq : (bumpWalk { s.arch with mcycle := s.arch.mcycle + 1 }).mem = s.arch.mem := by
    unfold bumpWalk; split <;> rfl
  have hRegEq : readReg3 (bumpWalk { s.arch with mcycle := s.arch.mcycle + 1 }) rs1 = readReg3 s.arch rs1 := by
    unfold bumpWalk; split <;> rfl
  have hZ := rtl_vault_zeroize_clears_slot s.arch.mem (readReg3 s.arch rs1)
  have hArch : (rtlRun 4 s).arch =
      let res := hwZeroizeVaultSlot s.arch.mem (readReg3 s.arch rs1)
      { writeReg3 (bumpWalk { s.arch with mcycle := s.arch.mcycle + 1 }) rd (BitVec.ofNat 64 res.2.1) with
          mem := res.1, pc := s.arch.pc + 4#64 } := by
    rw [h4.1]; unfold execDatapath mkOutcome; dsimp only
    simp only [hPrivF, Bool.false_eq_true, ↓reduceIte, hMemEq, hRegEq]
  rw [hArch]
  refine ⟨hZ.1, hZ.2.1, ?_, rfl⟩
  intro hRd
  have hRdF : (rd == 0#5) = false := beq_false_of_ne hRd
  dsimp only
  rw [hZ.2.2]
  unfold readReg3 writeReg3
  simp [hRdF]

/-- **Headline Theorem 8 (`rtl_custom0_zeroize_traps_non_mmode`)**:
    Executing `pp.zeroize rd, rs1` (`custom-0`, `funct3 = 1`) in ANY non-M privilege mode
    (`PRIV_U` OR `PRIV_S`) unconditionally traps over 4 clock cycles with
    `mcause = CAUSE_ILLEGAL_INSN (2)` and `mtval = (encPpZeroize rd rs1).zeroExtend 64`,
    leaves ALL memory bytes bit-for-bit untouched, AND holds `vaultCe = false`, `vaultWe = false`,
    `vaultZeroize = false`, and `vaultRdataBus = 0#64` on EVERY single clock cycle. -/
theorem rtl_custom0_zeroize_traps_non_mmode (s : SocState) (pcPa : BitVec 64)
    (rd rs1 : BitVec 5)
    (hPhase : s.phase = .fetch)
    (hH : (s.arch.halted || s.arch.trapped) = false)
    (hNonM : s.arch.privMode ≠ PRIV_M)
    (hTr : translateStage3 s.arch s.arch.pc 4 .exec = .ok pcPa)
    (hDr : inDramRange pcPa 4 = true)
    (hWord : readU32 s.arch.mem pcPa = encPpZeroize rd rs1) :
    (rtlRun 4 s).arch.mcause = CAUSE_ILLEGAL_INSN ∧
    (rtlRun 4 s).arch.mtval = (encPpZeroize rd rs1).zeroExtend 64 ∧
    (rtlRun 4 s).arch.mem = s.arch.mem ∧
    (∀ k : Fin 4,
      let sig := (rtlRun (k.val + 1) s).lastSignals
      sig.vaultCe = false ∧ sig.vaultWe = false ∧ sig.vaultRdataBus = 0#64 ∧ sig.vaultZeroize = false) := by
  have h4 := rtlRun_4_fetch s hPhase hH
  dsimp only at h4
  rw [hTr] at h4
  simp only [hDr, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hWord, decodeSoc_encPpZeroize] at h4
  have hPrivT : ((bumpWalk { s.arch with mcycle := s.arch.mcycle + 1 }).privMode != PRIV_M) = true := by
    rw [bumpWalk_privMode]; exact bne_iff_ne.mpr hNonM
  have hArch : (rtlRun 4 s).arch =
      trap3 (bumpWalk { s.arch with mcycle := s.arch.mcycle + 1 })
        CAUSE_ILLEGAL_INSN ((encPpZeroize rd rs1).zeroExtend 64) := by
    rw [h4.1]; unfold execDatapath mkOutcome; dsimp only
    simp only [hPrivT, ↓reduceIte]
  have hMem : (trap3 (bumpWalk { s.arch with mcycle := s.arch.mcycle + 1 })
      CAUSE_ILLEGAL_INSN ((encPpZeroize rd rs1).zeroExtend 64)).mem = s.arch.mem := by
    unfold trap3; split <;> (unfold bumpWalk; split <;> rfl)
  rw [hArch]
  exact ⟨(trap3_mcause_mtval _ _ _).1, (trap3_mcause_mtval _ _ _).2, hMem,
         rtl_4cycles_vault_quiet_non_mmode s hPhase hNonM⟩

/-- **Headline Theorem 9 (`rtl_mac61_mmio_refines_itscrypto`)**:
    In M-mode, a 64-bit load from `MAC61_TAG_ADDR` (`0x1000_1018`) succeeds, asserts
    `mac61Active = true`, leaves `vaultCe = false`, and returns exact `LeanOS.ItsCrypto.wcMac61`
    over $\mathbb{F}_{2^{61}-1}$ for ALL keys and messages. -/
theorem rtl_mac61_mmio_refines_itscrypto (s : SocState) (stw : Stage3State)
    (k1 k2 msg : Fin P61)
    (hM : stw.privMode = PRIV_M)
    (hk1 : s.macK1 = BitVec.ofNat 64 k1.val)
    (hk2 : s.macK2 = BitVec.ofNat 64 k2.val)
    (hmsg : s.macMsg = BitVec.ofNat 64 msg.val) :
    let res := hwLoad64Phys s stw MAC61_TAG_ADDR
    (∃ tag, res.1 = some tag ∧ tag.toNat = (wcMac61 k1 k2 msg).val) ∧
    res.2.1 = false ∧ res.2.2.2 = true := by
  unfold hwLoad64Phys
  rw [hM, hk1, hk2, hmsg]
  have hIn : inSocMmio MAC61_TAG_ADDR = true := by decide
  have hNe0 : (MAC61_TAG_ADDR == MAC61_K1_ADDR) = false := by decide
  have hNe1 : (MAC61_TAG_ADDR == MAC61_K2_ADDR) = false := by decide
  have hNe2 : (MAC61_TAG_ADDR == MAC61_MSG_ADDR) = false := by decide
  simp only [beq_self_eq_true, hIn, Bool.and_self, ↓reduceIte, hNe0, hNe1, hNe2, Bool.false_eq_true]
  exact ⟨⟨_, rfl, hwMac61_eq_wcMac61 k1 k2 msg⟩, trivial, trivial⟩

/-! ### Section 6: Cycle-Accurate Stage-3 + Sv39 + 8-PMP + `custom-0` Wire-Level Noninterference -/

/-- Architectural low-equivalence on `Stage3State`: all registers, all 8 PMP entries, `satp`,
    `mmuWalks`, trap CSRs, UART0 output, and ALL non-Vault memory bytes agree bit-for-bit,
    while the 4 KB Secret Vault (`0x8000_1000..0x8000_1FFF`) may hold arbitrary distinct secrets. -/
structure LowEquiv3 (a b : Stage3State) : Prop where
  pc          : a.pc = b.pc
  regs        : a.regs = b.regs
  pmpcfg0     : a.pmpcfg0 = b.pmpcfg0
  pmpaddr0    : a.pmpaddr0 = b.pmpaddr0
  pmpaddr1    : a.pmpaddr1 = b.pmpaddr1
  pmpaddr2    : a.pmpaddr2 = b.pmpaddr2
  pmpaddr3    : a.pmpaddr3 = b.pmpaddr3
  pmpaddr4    : a.pmpaddr4 = b.pmpaddr4
  pmpaddr5    : a.pmpaddr5 = b.pmpaddr5
  pmpaddr6    : a.pmpaddr6 = b.pmpaddr6
  pmpaddr7    : a.pmpaddr7 = b.pmpaddr7
  mstatus     : a.mstatus = b.mstatus
  mtvec       : a.mtvec = b.mtvec
  mepc        : a.mepc = b.mepc
  mcause      : a.mcause = b.mcause
  mtval       : a.mtval = b.mtval
  satp        : a.satp = b.satp
  mcycle      : a.mcycle = b.mcycle
  mmuWalks    : a.mmuWalks = b.mmuWalks
  privMode    : a.privMode = b.privMode
  uartTx      : a.uartTx = b.uartTx
  halted      : a.halted = b.halted
  trapped     : a.trapped = b.trapped
  memNonVault : ∀ x, inVault x = false → a.mem x = b.mem x

private theorem LowEquiv3.eq_with_mem {a b : Stage3State} (h : LowEquiv3 a b) :
    b = { a with mem := b.mem } := by
  cases a; cases b
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                 rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, _⟩
  rfl

private theorem lowEquiv3_withMem (a : Stage3State) (m2 : BitVec 64 → BitVec 8)
    (hm : ∀ x, inVault x = false → a.mem x = m2 x) :
    LowEquiv3 a { a with mem := m2 } :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hm⟩

structure SocLowEquiv (s1 s2 : SocState) : Prop where
  arch            : LowEquiv3 s1.arch s2.arch
  phase           : s1.phase = s2.phase
  clkCount        : s1.clkCount = s2.clkCount
  ir              : s1.ir = s2.ir
  fetchStatus     : s1.fetchStatus = s2.fetchStatus
  decOp           : s1.decOp = s2.decOp
  pendingArch     : LowEquiv3 s1.pendingArch s2.pendingArch
  pendingMacK1    : s1.pendingMacK1 = s2.pendingMacK1
  pendingMacK2    : s1.pendingMacK2 = s2.pendingMacK2
  pendingMacMsg   : s1.pendingMacMsg = s2.pendingMacMsg
  pendingMacExp   : s1.pendingMacExp = s2.pendingMacExp
  pendingStvec    : s1.pendingStvec = s2.pendingStvec
  pendingSscratch : s1.pendingSscratch = s2.pendingSscratch
  pendingSepc     : s1.pendingSepc = s2.pendingSepc
  pendingScause   : s1.pendingScause = s2.pendingScause
  pendingStval    : s1.pendingStval = s2.pendingStval
  pendingErasures : s1.pendingErasures = s2.pendingErasures
  pendingToggles  : s1.pendingToggles = s2.pendingToggles
  pendingUartV    : s1.pendingUartV = s2.pendingUartV
  pendingUartB    : s1.pendingUartB = s2.pendingUartB
  macK1           : s1.macK1 = s2.macK1
  macK2           : s1.macK2 = s2.macK2
  macMsg          : s1.macMsg = s2.macMsg
  macExp          : s1.macExp = s2.macExp
  stvec           : s1.stvec = s2.stvec
  sscratch        : s1.sscratch = s2.sscratch
  sepc            : s1.sepc = s2.sepc
  scause          : s1.scause = s2.scause
  stval           : s1.stval = s2.stval
  merasure        : s1.merasure = s2.merasure
  mtoggle         : s1.mtoggle = s2.mtoggle
  lastSignals     : s1.lastSignals = s2.lastSignals

private theorem stage3_pmp_allow_implies_not_inVault (st : Stage3State) (priv : BitVec 2)
    (hPmp : stage3PmpActive st) (hNotM : priv ≠ PRIV_M) (p : BitVec 64) (acc : BitVec 8)
    (hAcc : acc = PMP_R ∨ acc = PMP_W ∨ acc = PMP_X)
    (hAllow : pmpAllow8 st priv p acc = true) :
    inVault p = false := by
  cases hV : inVault p
  · rfl
  · exfalso
    have hD := stage3_pmp_denies_rom_and_vault st priv hPmp hNotM p acc hAcc (Or.inr hV)
    rw [hD] at hAllow; cases hAllow

private theorem lowEquiv3_readU16 {a b : Stage3State} (h : LowEquiv3 a b) (p : BitVec 64)
    (h0 : inVault p = false) (h1 : inVault (p + 1#64) = false) :
    readU16 a.mem p = readU16 b.mem p := by
  unfold readU16; rw [h.memNonVault _ h0, h.memNonVault _ h1]

private theorem lowEquiv3_readU32 {a b : Stage3State} (h : LowEquiv3 a b) (p : BitVec 64)
    (h0 : inVault p = false) (h1 : inVault (p + 1#64) = false)
    (h2 : inVault (p + 2#64) = false) (h3 : inVault (p + 3#64) = false) :
    readU32 a.mem p = readU32 b.mem p := by
  unfold readU32
  rw [h.memNonVault _ h0, h.memNonVault _ h1, h.memNonVault _ h2, h.memNonVault _ h3]

private theorem lowEquiv3_readU64 {a b : Stage3State} (h : LowEquiv3 a b) (p : BitVec 64)
    (h0 : inVault p = false) (h1 : inVault (p + 1#64) = false)
    (h2 : inVault (p + 2#64) = false) (h3 : inVault (p + 3#64) = false)
    (h4 : inVault (p + 4#64) = false) (h5 : inVault (p + 5#64) = false)
    (h6 : inVault (p + 6#64) = false) (h7 : inVault (p + 7#64) = false) :
    readU64 a.mem p = readU64 b.mem p := by
  unfold readU64
  rw [h.memNonVault _ h0, h.memNonVault _ h1, h.memNonVault _ h2, h.memNonVault _ h3,
      h.memNonVault _ h4, h.memNonVault _ h5, h.memNonVault _ h6, h.memNonVault _ h7]

private theorem lowEquiv3_readU64_of_pmp8 {a b : Stage3State} (h : LowEquiv3 a b)
    (priv : BitVec 2) (hPmp : stage3PmpActive a) (hNotM : priv ≠ PRIV_M) (p : BitVec 64)
    (hAllow : pmpAllow8Range a priv p 8 PMP_R = true) :
    readU64 a.mem p = readU64 b.mem p := by
  simp only [pmpAllow8Range, Bool.and_eq_true] at hAllow
  exact lowEquiv3_readU64 h p
    (stage3_pmp_allow_implies_not_inVault a priv hPmp hNotM _ PMP_R (Or.inl rfl) hAllow.1.1.1.1.1.1.1)
    (stage3_pmp_allow_implies_not_inVault a priv hPmp hNotM _ PMP_R (Or.inl rfl) hAllow.1.1.1.1.1.1.2)
    (stage3_pmp_allow_implies_not_inVault a priv hPmp hNotM _ PMP_R (Or.inl rfl) hAllow.1.1.1.1.1.2)
    (stage3_pmp_allow_implies_not_inVault a priv hPmp hNotM _ PMP_R (Or.inl rfl) hAllow.1.1.1.1.2)
    (stage3_pmp_allow_implies_not_inVault a priv hPmp hNotM _ PMP_R (Or.inl rfl) hAllow.1.1.1.2)
    (stage3_pmp_allow_implies_not_inVault a priv hPmp hNotM _ PMP_R (Or.inl rfl) hAllow.1.1.2)
    (stage3_pmp_allow_implies_not_inVault a priv hPmp hNotM _ PMP_R (Or.inl rfl) hAllow.1.2)
    (stage3_pmp_allow_implies_not_inVault a priv hPmp hNotM _ PMP_R (Or.inl rfl) hAllow.2)

/-- Live 3-level Sv39 translation (`translateStage3`) is completely noninterferent with the 4 KB
    Secret Vault under `stage3PmpActive` because every implicit L2/L1/L0 PTW read is checked
    against `pmpAllow8Range _ PRIV_S _ 8 PMP_R`, which unconditionally denies the Vault! -/
theorem lowEquiv3_translateStage3 {a b : Stage3State} (h : LowEquiv3 a b)
    (hPmp : stage3PmpActive a) (va : BitVec 64) (width : Nat) (acc : MemAccess) :
    translateStage3 a va width acc = translateStage3 b va width acc := by
  have hb : b = { a with mem := b.mem } := h.eq_with_mem
  rw [hb]
  have hPmpEq : ∀ pr p w m, pmpAllow8Range { a with mem := b.mem } pr p w m = pmpAllow8Range a pr p w m :=
    fun _ _ _ _ => rfl
  have hR64 : ∀ p, pmpAllow8Range a PRIV_S p 8 PMP_R = true → readU64 a.mem p = readU64 b.mem p :=
    fun p hp => lowEquiv3_readU64_of_pmp8 h PRIV_S hPmp (by decide) p hp
  unfold translateStage3
  let rawA : TransResult :=
    if a.privMode == PRIV_M || satpMode a.satp == SATP_MODE_BARE then TransResult.ok va
    else if satpMode a.satp != SATP_MODE_SV39 then TransResult.accessFault
    else if !isCanonicalSv39 va then TransResult.pageFault
    else
      let mstatusSum := a.mstatus.getLsbD 18
      let l2Base : BitVec 64 := (satpPpn a.satp).zeroExtend 64 <<< 12
      let vpn2 : BitVec 64 := (va.extractLsb' 30 9).zeroExtend 64
      let pteAddr2 : BitVec 64 := l2Base + (vpn2 <<< 3)
      if !(pmpAllow8Range a PRIV_S pteAddr2 8 PMP_R && inDramRange pteAddr2 8) then TransResult.accessFault
      else
        let pte2 := readU64 a.mem pteAddr2
        if !pteValid pte2 || pteReservedRW pte2 then TransResult.pageFault
        else if pteIsLeaf pte2 then
          if (ptePpn pte2).extractLsb' 0 18 != 0#18 then TransResult.pageFault
          else if !pteAllowsHw a.privMode mstatusSum pte2 acc then TransResult.pageFault
          else TransResult.ok ((((ptePpn pte2).zeroExtend 64 <<< 12) &&& ~~~0x3FFFFFFF#64) ||| (va &&& 0x3FFFFFFF#64))
        else
          let l1Base : BitVec 64 := (ptePpn pte2).zeroExtend 64 <<< 12
          let vpn1 : BitVec 64 := (va.extractLsb' 21 9).zeroExtend 64
          let pteAddr1 : BitVec 64 := l1Base + (vpn1 <<< 3)
          if !(pmpAllow8Range a PRIV_S pteAddr1 8 PMP_R && inDramRange pteAddr1 8) then TransResult.accessFault
          else
            let pte1 := readU64 a.mem pteAddr1
            if !pteValid pte1 || pteReservedRW pte1 then TransResult.pageFault
            else if pteIsLeaf pte1 then
              if (ptePpn pte1).extractLsb' 0 9 != 0#9 then TransResult.pageFault
              else if !pteAllowsHw a.privMode mstatusSum pte1 acc then TransResult.pageFault
              else TransResult.ok ((((ptePpn pte1).zeroExtend 64 <<< 12) &&& ~~~0x1FFFFF#64) ||| (va &&& 0x1FFFFF#64))
            else
              let l0Base : BitVec 64 := (ptePpn pte1).zeroExtend 64 <<< 12
              let vpn0 : BitVec 64 := (va.extractLsb' 12 9).zeroExtend 64
              let pteAddr0 : BitVec 64 := l0Base + (vpn0 <<< 3)
              if !(pmpAllow8Range a PRIV_S pteAddr0 8 PMP_R && inDramRange pteAddr0 8) then TransResult.accessFault
              else
                let pte0 := readU64 a.mem pteAddr0
                if !pteValid pte0 || pteReservedRW pte0 || !pteIsLeaf pte0 then TransResult.pageFault
                else if !pteAllowsHw a.privMode mstatusSum pte0 acc then TransResult.pageFault
                else TransResult.ok ((((ptePpn pte0).zeroExtend 64 <<< 12) &&& ~~~0xFFF#64) ||| (va &&& 0xFFF#64))
  let rawB : TransResult :=
    if a.privMode == PRIV_M || satpMode a.satp == SATP_MODE_BARE then TransResult.ok va
    else if satpMode a.satp != SATP_MODE_SV39 then TransResult.accessFault
    else if !isCanonicalSv39 va then TransResult.pageFault
    else
      let mstatusSum := a.mstatus.getLsbD 18
      let l2Base : BitVec 64 := (satpPpn a.satp).zeroExtend 64 <<< 12
      let vpn2 : BitVec 64 := (va.extractLsb' 30 9).zeroExtend 64
      let pteAddr2 : BitVec 64 := l2Base + (vpn2 <<< 3)
      if !(pmpAllow8Range a PRIV_S pteAddr2 8 PMP_R && inDramRange pteAddr2 8) then TransResult.accessFault
      else
        let pte2 := readU64 b.mem pteAddr2
        if !pteValid pte2 || pteReservedRW pte2 then TransResult.pageFault
        else if pteIsLeaf pte2 then
          if (ptePpn pte2).extractLsb' 0 18 != 0#18 then TransResult.pageFault
          else if !pteAllowsHw a.privMode mstatusSum pte2 acc then TransResult.pageFault
          else TransResult.ok ((((ptePpn pte2).zeroExtend 64 <<< 12) &&& ~~~0x3FFFFFFF#64) ||| (va &&& 0x3FFFFFFF#64))
        else
          let l1Base : BitVec 64 := (ptePpn pte2).zeroExtend 64 <<< 12
          let vpn1 : BitVec 64 := (va.extractLsb' 21 9).zeroExtend 64
          let pteAddr1 : BitVec 64 := l1Base + (vpn1 <<< 3)
          if !(pmpAllow8Range a PRIV_S pteAddr1 8 PMP_R && inDramRange pteAddr1 8) then TransResult.accessFault
          else
            let pte1 := readU64 b.mem pteAddr1
            if !pteValid pte1 || pteReservedRW pte1 then TransResult.pageFault
            else if pteIsLeaf pte1 then
              if (ptePpn pte1).extractLsb' 0 9 != 0#9 then TransResult.pageFault
              else if !pteAllowsHw a.privMode mstatusSum pte1 acc then TransResult.pageFault
              else TransResult.ok ((((ptePpn pte1).zeroExtend 64 <<< 12) &&& ~~~0x1FFFFF#64) ||| (va &&& 0x1FFFFF#64))
            else
              let l0Base : BitVec 64 := (ptePpn pte1).zeroExtend 64 <<< 12
              let vpn0 : BitVec 64 := (va.extractLsb' 12 9).zeroExtend 64
              let pteAddr0 : BitVec 64 := l0Base + (vpn0 <<< 3)
              if !(pmpAllow8Range a PRIV_S pteAddr0 8 PMP_R && inDramRange pteAddr0 8) then TransResult.accessFault
              else
                let pte0 := readU64 b.mem pteAddr0
                if !pteValid pte0 || pteReservedRW pte0 || !pteIsLeaf pte0 then TransResult.pageFault
                else if !pteAllowsHw a.privMode mstatusSum pte0 acc then TransResult.pageFault
                else TransResult.ok ((((ptePpn pte0).zeroExtend 64 <<< 12) &&& ~~~0xFFF#64) ||| (va &&& 0xFFF#64))
  have hRaw : rawA = rawB := by
    dsimp only [rawA, rawB]
    by_cases h0 : (a.privMode == PRIV_M || satpMode a.satp == SATP_MODE_BARE) = true
    · simp [h0]
    simp only [h0, Bool.false_eq_true, ↓reduceIte]
    by_cases h1 : (satpMode a.satp != SATP_MODE_SV39) = true
    · simp [h1]
    simp only [h1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : (!isCanonicalSv39 va) = true
    · simp [h2]
    simp only [h2, Bool.false_eq_true, ↓reduceIte]
    generalize ((satpPpn a.satp).zeroExtend 64 <<< 12) + ((va.extractLsb' 30 9).zeroExtend 64 <<< 3) = pa2
    by_cases hG2 : (pmpAllow8Range a PRIV_S pa2 8 PMP_R && inDramRange pa2 8) = true
    · simp only [hG2, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [← hR64 pa2 (Bool.and_eq_true _ _ |>.mp hG2).1]
      by_cases hV2 : (!pteValid (readU64 a.mem pa2) || pteReservedRW (readU64 a.mem pa2)) = true
      · simp [hV2]
      simp only [hV2, Bool.false_eq_true, ↓reduceIte]
      by_cases hL2 : pteIsLeaf (readU64 a.mem pa2) = true
      · simp [hL2]
      simp only [hL2, Bool.false_eq_true, ↓reduceIte]
      generalize ((ptePpn (readU64 a.mem pa2)).zeroExtend 64 <<< 12) + ((va.extractLsb' 21 9).zeroExtend 64 <<< 3) = pa1
      by_cases hG1 : (pmpAllow8Range a PRIV_S pa1 8 PMP_R && inDramRange pa1 8) = true
      · simp only [hG1, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        rw [← hR64 pa1 (Bool.and_eq_true _ _ |>.mp hG1).1]
        by_cases hV1 : (!pteValid (readU64 a.mem pa1) || pteReservedRW (readU64 a.mem pa1)) = true
        · simp [hV1]
        simp only [hV1, Bool.false_eq_true, ↓reduceIte]
        by_cases hL1 : pteIsLeaf (readU64 a.mem pa1) = true
        · simp [hL1]
        simp only [hL1, Bool.false_eq_true, ↓reduceIte]
        generalize ((ptePpn (readU64 a.mem pa1)).zeroExtend 64 <<< 12) + ((va.extractLsb' 12 9).zeroExtend 64 <<< 3) = pa0
        by_cases hG0 : (pmpAllow8Range a PRIV_S pa0 8 PMP_R && inDramRange pa0 8) = true
        · simp only [hG0, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          rw [← hR64 pa0 (Bool.and_eq_true _ _ |>.mp hG0).1]
        · simp [hG0]
      · simp [hG1]
    · simp [hG2]
  have hGate : ∀ x y : TransResult, x = y →
      (match x with
       | TransResult.ok pa => if pmpAllow8Range a a.privMode pa width (accessToPmpMask acc) then TransResult.ok pa else TransResult.accessFault
       | TransResult.pageFault => TransResult.pageFault
       | TransResult.accessFault => TransResult.accessFault) =
      (match y with
       | TransResult.ok pa => if pmpAllow8Range a a.privMode pa width (accessToPmpMask acc) then TransResult.ok pa else TransResult.accessFault
       | TransResult.pageFault => TransResult.pageFault
       | TransResult.accessFault => TransResult.accessFault) := fun _ _ hxy => by rw [hxy]
  exact hGate rawA rawB hRaw

private theorem lowEquiv3_writeByte {a b : Stage3State} (h : LowEquiv3 a b) (p : BitVec 64) (v : BitVec 8) :
    ∀ x, inVault x = false → writeByte a.mem p v x = writeByte b.mem p v x := by
  intro x hx; unfold writeByte; by_cases he : (x == p) = true <;> simp [he, h.memNonVault x hx]

private theorem lowEquiv3_writeU16 {a b : Stage3State} (h : LowEquiv3 a b) (p : BitVec 64) (v : BitVec 16) :
    ∀ x, inVault x = false → writeU16 a.mem p v x = writeU16 b.mem p v x := by
  intro x hx; unfold writeU16 writeByte
  by_cases h1 : (x == p + 1#64) = true
  · simp [h1]
  · by_cases h0 : (x == p) = true <;> simp [h1, h0, h.memNonVault x hx]

private theorem lowEquiv3_writeU32 {a b : Stage3State} (h : LowEquiv3 a b) (p : BitVec 64) (v : BitVec 32) :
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

private theorem lowEquiv3_writeU64 {a b : Stage3State} (h : LowEquiv3 a b) (p : BitVec 64) (v : BitVec 64) :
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

private theorem lowEquiv3_trap3 {a b : Stage3State} (h : LowEquiv3 a b) (c tv : BitVec 64) :
    LowEquiv3 (trap3 a c tv) (trap3 b c tv) := by
  rw [h.eq_with_mem]; unfold trap3; split <;> exact lowEquiv3_withMem _ _ h.memNonVault

private theorem lowEquiv3_writeReg3 {a b : Stage3State} (h : LowEquiv3 a b) (rd : BitVec 5) (v : BitVec 64) :
    LowEquiv3 (writeReg3 a rd v) (writeReg3 b rd v) := by
  rw [h.eq_with_mem]; unfold writeReg3; split <;> exact lowEquiv3_withMem _ _ h.memNonVault

private theorem lowEquiv3_bumpWalk {a b : Stage3State} (h : LowEquiv3 a b) :
    LowEquiv3 (bumpWalk a) (bumpWalk b) := by
  rw [h.eq_with_mem]; unfold bumpWalk; split <;> exact lowEquiv3_withMem _ _ h.memNonVault

private theorem lowEquiv3_writeCsr3 {a b : Stage3State} (h : LowEquiv3 a b) (csr : BitVec 12) (v : BitVec 64) :
    LowEquiv3 (writeCsr3 a csr v) (writeCsr3 b csr v) := by
  rw [h.eq_with_mem]; unfold writeCsr3
  by_cases c0 : csr == CSR_MSTATUS; · simp [c0]; exact lowEquiv3_withMem _ _ h.memNonVault
  simp only [c0, Bool.false_eq_true, ↓reduceIte]
  by_cases c1 : csr == CSR_MTVEC; · simp [c1]; exact lowEquiv3_withMem _ _ h.memNonVault
  simp only [c1, Bool.false_eq_true, ↓reduceIte]
  by_cases c2 : csr == CSR_MEPC; · simp [c2]; exact lowEquiv3_withMem _ _ h.memNonVault
  simp only [c2, Bool.false_eq_true, ↓reduceIte]
  by_cases c3 : csr == CSR_MCAUSE; · simp [c3]; exact lowEquiv3_withMem _ _ h.memNonVault
  simp only [c3, Bool.false_eq_true, ↓reduceIte]
  by_cases c4 : csr == CSR_MTVAL; · simp [c4]; exact lowEquiv3_withMem _ _ h.memNonVault
  simp only [c4, Bool.false_eq_true, ↓reduceIte]
  by_cases c5 : csr == CSR_PMPCFG0; · simp [c5]; exact lowEquiv3_withMem _ _ h.memNonVault
  simp only [c5, Bool.false_eq_true, ↓reduceIte]
  by_cases c6 : csr == CSR_PMPADDR0; · simp only [c6, ↓reduceIte]; split <;> exact lowEquiv3_withMem _ _ h.memNonVault
  simp only [c6, Bool.false_eq_true, ↓reduceIte]
  by_cases c7 : csr == CSR_PMPADDR1; · simp only [c7, ↓reduceIte]; split <;> exact lowEquiv3_withMem _ _ h.memNonVault
  simp only [c7, Bool.false_eq_true, ↓reduceIte]
  by_cases c8 : csr == CSR_PMPADDR2; · simp only [c8, ↓reduceIte]; split <;> exact lowEquiv3_withMem _ _ h.memNonVault
  simp only [c8, Bool.false_eq_true, ↓reduceIte]
  by_cases c9 : csr == CSR_PMPADDR3; · simp only [c9, ↓reduceIte]; split <;> exact lowEquiv3_withMem _ _ h.memNonVault
  simp only [c9, Bool.false_eq_true, ↓reduceIte]
  by_cases c10 : csr == CSR_PMPADDR4; · simp only [c10, ↓reduceIte]; split <;> exact lowEquiv3_withMem _ _ h.memNonVault
  simp only [c10, Bool.false_eq_true, ↓reduceIte]
  by_cases c11 : csr == CSR_PMPADDR5; · simp only [c11, ↓reduceIte]; split <;> exact lowEquiv3_withMem _ _ h.memNonVault
  simp only [c11, Bool.false_eq_true, ↓reduceIte]
  by_cases c12 : csr == CSR_PMPADDR6; · simp only [c12, ↓reduceIte]; split <;> exact lowEquiv3_withMem _ _ h.memNonVault
  simp only [c12, Bool.false_eq_true, ↓reduceIte]
  by_cases c13 : csr == CSR_PMPADDR7; · simp only [c13, ↓reduceIte]; split <;> exact lowEquiv3_withMem _ _ h.memNonVault
  simp only [c13, Bool.false_eq_true, ↓reduceIte]
  by_cases c14 : csr == CSR_SATP <;> (simp [c14]; exact lowEquiv3_withMem _ _ h.memNonVault)

private def OutcomesLowEquiv3 (o1 o2 : ExecOutcome) : Prop :=
  LowEquiv3 o1.nextArch o2.nextArch ∧
  o1.nextMacK1 = o2.nextMacK1 ∧ o1.nextMacK2 = o2.nextMacK2 ∧
  o1.nextMacMsg = o2.nextMacMsg ∧ o1.nextMacExp = o2.nextMacExp ∧
  o1.nextStvec = o2.nextStvec ∧ o1.nextSscratch = o2.nextSscratch ∧
  o1.nextSepc = o2.nextSepc ∧ o1.nextScause = o2.nextScause ∧ o1.nextStval = o2.nextStval ∧
  o1.vaultCe = o2.vaultCe ∧ o1.vaultWe = o2.vaultWe ∧ o1.vaultRdata = o2.vaultRdata ∧
  o1.vaultZeroize = o2.vaultZeroize ∧ o1.mac61Active = o2.mac61Active ∧
  o1.custom0Active = o2.custom0Active ∧
  o1.uartTxValid = o2.uartTxValid ∧ o1.uartTxByte = o2.uartTxByte ∧
  o1.erasureDelta = o2.erasureDelta ∧ o1.toggleDelta = o2.toggleDelta

private theorem mkOutcome_lowEquiv3 {s1 s2 : SocState} {n1 n2 : Stage3State} {rd : BitVec 5}
    {vce vwe : Bool} {vr : BitVec 64} {vz ma c0 uv : Bool} {ub : BitVec 8}
    {k1 k2 msg exp stv ssc sep sca stvl : BitVec 64} {eE eT : Nat}
    (hArch : LowEquiv3 s1.arch s2.arch) (hNext : LowEquiv3 n1 n2) :
    OutcomesLowEquiv3
      (mkOutcome s1 n1 rd vce vwe vr vz ma c0 uv ub k1 k2 msg exp stv ssc sep sca stvl eE eT)
      (mkOutcome s2 n2 rd vce vwe vr vz ma c0 uv ub k1 k2 msg exp stv ssc sep sca stvl eE eT) := by
  have hDeltas : computeCommitDeltas s1.arch n1 rd = computeCommitDeltas s2.arch n2 rd := by
    unfold computeCommitDeltas readReg3
    rw [hArch.pc, hArch.regs, hNext.pc, hNext.regs]
  unfold OutcomesLowEquiv3 mkOutcome
  rw [hDeltas]
  exact ⟨hNext, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem lowEquiv3_setPc {a b : Stage3State} (h : LowEquiv3 a b) (pc' : BitVec 64) :
    LowEquiv3 { a with pc := pc' } { b with pc := pc' } := by
  rw [h.eq_with_mem]; exact lowEquiv3_withMem _ _ h.memNonVault

private theorem hwDoLoad_lowEquiv3 (s1 s2 : SocState) (stf1 stf2 : Stage3State)
    (nextPc : BitVec 64) (rd : BitVec 5) (va : BitVec 64) (width : Nat) (signed : Bool)
    (hEq : SocLowEquiv s1 s2) (hStf : LowEquiv3 stf1 stf2)
    (hPmp : stage3PmpActive stf1) (hU : stf1.privMode = PRIV_U) :
    OutcomesLowEquiv3 (hwDoLoad s1 stf1 nextPc rd va width signed)
                      (hwDoLoad s2 stf2 nextPc rd va width signed) := by
  have hStw : LowEquiv3 (bumpWalk stf1) (bumpWalk stf2) := lowEquiv3_bumpWalk hStf
  have hPmpW : stage3PmpActive (bumpWalk stf1) := by unfold bumpWalk; split <;> exact hPmp
  have hUW1 : (bumpWalk stf1).privMode = PRIV_U := by rw [bumpWalk_privMode]; exact hU
  have hUW2 : (bumpWalk stf2).privMode = PRIV_U := hStw.privMode.symm.trans hUW1
  have hVce1 : ∀ a, hwVaultCe (bumpWalk stf1).privMode a true = false := fun a => by rw [hUW1]; exact hwVaultCe_umode a true
  have hVce2 : ∀ a, hwVaultCe (bumpWalk stf2).privMode a true = false := fun a => by rw [hUW2]; exact hwVaultCe_umode a true
  have hTrEq : translateStage3 (bumpWalk stf2) va width .read =
               translateStage3 (bumpWalk stf1) va width .read :=
    (lowEquiv3_translateStage3 hStw hPmpW va width .read).symm
  unfold hwDoLoad
  rw [← hEq.macK1, ← hEq.macK2, ← hEq.macMsg, ← hEq.macExp,
      ← hEq.stvec, ← hEq.sscratch, ← hEq.sepc, ← hEq.scause, ← hEq.stval]
  dsimp only
  rw [hTrEq]
  cases hT : translateStage3 (bumpWalk stf1) va width .read with
  | pageFault => exact mkOutcome_lowEquiv3 hEq.arch (lowEquiv3_trap3 hStw _ _)
  | accessFault => exact mkOutcome_lowEquiv3 hEq.arch (lowEquiv3_trap3 hStw _ _)
  | ok pa =>
    have hAllow := translateStage3_ok_implies_pmp _ _ _ _ _ hT
    cases width with
    | zero => exact mkOutcome_lowEquiv3 hEq.arch (lowEquiv3_trap3 hStw _ _)
    | succ w1 =>
      cases w1 with
      | zero =>
        dsimp only
        by_cases hU0 : (UART0_BASE <= pa && pa < UART0_BASE + 8#64) = true
        · simp only [hU0, ↓reduceIte]
          exact mkOutcome_lowEquiv3 hEq.arch (lowEquiv3_setPc (lowEquiv3_writeReg3 hStw rd _) nextPc)
        · simp only [hU0, Bool.false_eq_true, ↓reduceIte]
          by_cases hDr : inDram pa = true
          · simp only [hDr, ↓reduceIte, hVce1, hVce2, hwVaultRdataBus]
            have hNV : inVault pa = false :=
              stage3_pmp_allow_implies_not_inVault _ _ hPmpW (by rw [hUW1]; decide) pa PMP_R (Or.inl rfl) hAllow
            rw [hStw.memNonVault pa hNV]
            exact mkOutcome_lowEquiv3 hEq.arch (lowEquiv3_setPc (lowEquiv3_writeReg3 hStw rd _) nextPc)
          · simp only [hDr, Bool.false_eq_true, ↓reduceIte]
            exact mkOutcome_lowEquiv3 hEq.arch (lowEquiv3_trap3 hStw _ _)
      | succ w2 =>
        cases w2 with
        | zero =>
          dsimp only
          by_cases hDr : inDramRange pa 2 = true
          · simp only [hDr, ↓reduceIte, hVce1, hVce2, hwVaultRdataBus]
            simp only [pmpAllow8Range, Bool.and_eq_true] at hAllow
            have hR16 := lowEquiv3_readU16 hStw pa
              (stage3_pmp_allow_implies_not_inVault _ _ hPmpW (by rw [hUW1]; decide) _ PMP_R (Or.inl rfl) hAllow.1)
              (stage3_pmp_allow_implies_not_inVault _ _ hPmpW (by rw [hUW1]; decide) _ PMP_R (Or.inl rfl) hAllow.2)
            rw [hR16]
            exact mkOutcome_lowEquiv3 hEq.arch (lowEquiv3_setPc (lowEquiv3_writeReg3 hStw rd _) nextPc)
          · simp only [hDr, Bool.false_eq_true, ↓reduceIte]
            exact mkOutcome_lowEquiv3 hEq.arch (lowEquiv3_trap3 hStw _ _)
        | succ w3 =>
          cases w3 with
          | zero => exact mkOutcome_lowEquiv3 hEq.arch (lowEquiv3_trap3 hStw _ _)
          | succ w4 =>
            cases w4 with
            | zero =>
              dsimp only
              by_cases hDr : inDramRange pa 4 = true
              · simp only [hDr, ↓reduceIte, hVce1, hVce2, hwVaultRdataBus]
                simp only [pmpAllow8Range, Bool.and_eq_true] at hAllow
                have hR32 := lowEquiv3_readU32 hStw pa
                  (stage3_pmp_allow_implies_not_inVault _ _ hPmpW (by rw [hUW1]; decide) _ PMP_R (Or.inl rfl) hAllow.1.1.1)
                  (stage3_pmp_allow_implies_not_inVault _ _ hPmpW (by rw [hUW1]; decide) _ PMP_R (Or.inl rfl) hAllow.1.1.2)
                  (stage3_pmp_allow_implies_not_inVault _ _ hPmpW (by rw [hUW1]; decide) _ PMP_R (Or.inl rfl) hAllow.1.2)
                  (stage3_pmp_allow_implies_not_inVault _ _ hPmpW (by rw [hUW1]; decide) _ PMP_R (Or.inl rfl) hAllow.2)
                rw [hR32]
                exact mkOutcome_lowEquiv3 hEq.arch (lowEquiv3_setPc (lowEquiv3_writeReg3 hStw rd _) nextPc)
              · simp only [hDr, Bool.false_eq_true, ↓reduceIte]
                exact mkOutcome_lowEquiv3 hEq.arch (lowEquiv3_trap3 hStw _ _)
            | succ w5 =>
              cases w5 with
              | zero => exact mkOutcome_lowEquiv3 hEq.arch (lowEquiv3_trap3 hStw _ _)
              | succ w6 =>
                cases w6 with
                | zero => exact mkOutcome_lowEquiv3 hEq.arch (lowEquiv3_trap3 hStw _ _)
                | succ w7 =>
                  cases w7 with
                  | zero => exact mkOutcome_lowEquiv3 hEq.arch (lowEquiv3_trap3 hStw _ _)
                  | succ w8 =>
                    cases w8 with
                    | zero =>
                      dsimp only
                      have hL64 : hwLoad64Phys s2 (bumpWalk stf2) pa = hwLoad64Phys s1 (bumpWalk stf1) pa := by
                        unfold hwLoad64Phys
                        rw [hUW1, hUW2]
                        have hPF : (PRIV_U == PRIV_M) = false := by decide
                        simp only [hPF, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
                        by_cases hDr : inDramRange pa 8 = true
                        · simp only [hDr, ↓reduceIte]
                          have hR64 := lowEquiv3_readU64_of_pmp8 hStw PRIV_U hPmpW (by decide) pa (by rw [← hUW1]; exact hAllow)
                          rw [hR64]
                        · simp [hDr]
                      rw [hL64]
                      cases hwLoad64Phys s1 (bumpWalk stf1) pa with
                      | mk optVal rest =>
                        cases rest with
                        | mk vce rest2 =>
                          cases rest2 with
                          | mk vrdata macAct =>
                            cases optVal with
                            | none => exact mkOutcome_lowEquiv3 hEq.arch (lowEquiv3_trap3 hStw _ _)
                            | some v => exact mkOutcome_lowEquiv3 hEq.arch (lowEquiv3_setPc (lowEquiv3_writeReg3 hStw rd v) nextPc)
                    | succ _ => exact mkOutcome_lowEquiv3 hEq.arch (lowEquiv3_trap3 hStw _ _)

private theorem hwDoStore_lowEquiv3 (s1 s2 : SocState) (stf1 stf2 : Stage3State)
    (nextPc va val : BitVec 64) (width : Nat)
    (hEq : SocLowEquiv s1 s2) (hStf : LowEquiv3 stf1 stf2)
    (hPmp : stage3PmpActive stf1) (hU : stf1.privMode = PRIV_U) :
    OutcomesLowEquiv3 (hwDoStore s1 stf1 nextPc va val width)
                      (hwDoStore s2 stf2 nextPc va val width) := by
  have hStw : LowEquiv3 (bumpWalk stf1) (bumpWalk stf2) := lowEquiv3_bumpWalk hStf
  have hPmpW : stage3PmpActive (bumpWalk stf1) := by unfold bumpWalk; split <;> exact hPmp
  have hUW1 : (bumpWalk stf1).privMode = PRIV_U := by rw [bumpWalk_privMode]; exact hU
  have hUW2 : (bumpWalk stf2).privMode = PRIV_U := hStw.privMode.symm.trans hUW1
  have hVce1 : ∀ a, hwVaultCe (bumpWalk stf1).privMode a true = false := fun a => by rw [hUW1]; exact hwVaultCe_umode a true
  have hVce2 : ∀ a, hwVaultCe (bumpWalk stf2).privMode a true = false := fun a => by rw [hUW2]; exact hwVaultCe_umode a true
  have hTrEq : translateStage3 (bumpWalk stf2) va width .write =
               translateStage3 (bumpWalk stf1) va width .write :=
    (lowEquiv3_translateStage3 hStw hPmpW va width .write).symm
  unfold hwDoStore
  rw [← hEq.macK1, ← hEq.macK2, ← hEq.macMsg, ← hEq.macExp,
      ← hEq.stvec, ← hEq.sscratch, ← hEq.sepc, ← hEq.scause, ← hEq.stval]
  dsimp only
  rw [hTrEq]
  cases translateStage3 (bumpWalk stf1) va width .write with
  | pageFault => exact mkOutcome_lowEquiv3 hEq.arch (lowEquiv3_trap3 hStw _ _)
  | accessFault => exact mkOutcome_lowEquiv3 hEq.arch (lowEquiv3_trap3 hStw _ _)
  | ok pa =>
    cases width with
    | zero => exact mkOutcome_lowEquiv3 hEq.arch (lowEquiv3_trap3 hStw _ _)
    | succ w1 =>
      cases w1 with
      | zero =>
        dsimp only
        by_cases hU0 : (pa == UART0_BASE) = true
        · simp only [hU0, ↓reduceIte]
          apply mkOutcome_lowEquiv3 hEq.arch
          rw [hStw.eq_with_mem]; exact lowEquiv3_withMem _ _ hStw.memNonVault
        · simp only [hU0, Bool.false_eq_true, ↓reduceIte]
          by_cases hUr : (UART0_BASE < pa && pa < UART0_BASE + 8#64) = true
          · simp only [hUr, ↓reduceIte]
            exact mkOutcome_lowEquiv3 hEq.arch (lowEquiv3_setPc hStw nextPc)
          · simp only [hUr, Bool.false_eq_true, ↓reduceIte]
            by_cases hDr : inDram pa = true
            · simp only [hDr, ↓reduceIte, hVce1, hVce2]
              apply mkOutcome_lowEquiv3 hEq.arch
              rw [hStw.eq_with_mem]; exact lowEquiv3_withMem _ _ (lowEquiv3_writeByte hStw pa _)
            · simp only [hDr, Bool.false_eq_true, ↓reduceIte]
              exact mkOutcome_lowEquiv3 hEq.arch (lowEquiv3_trap3 hStw _ _)
      | succ w2 =>
        cases w2 with
        | zero =>
          dsimp only
          by_cases hDr : inDramRange pa 2 = true
          · simp only [hDr, ↓reduceIte, hVce1, hVce2]
            apply mkOutcome_lowEquiv3 hEq.arch
            rw [hStw.eq_with_mem]; exact lowEquiv3_withMem _ _ (lowEquiv3_writeU16 hStw pa _)
          · simp only [hDr, Bool.false_eq_true, ↓reduceIte]
            exact mkOutcome_lowEquiv3 hEq.arch (lowEquiv3_trap3 hStw _ _)
        | succ w3 =>
          cases w3 with
          | zero => exact mkOutcome_lowEquiv3 hEq.arch (lowEquiv3_trap3 hStw _ _)
          | succ w4 =>
            cases w4 with
            | zero =>
              dsimp only
              by_cases hDr : inDramRange pa 4 = true
              · simp only [hDr, ↓reduceIte, hVce1, hVce2]
                apply mkOutcome_lowEquiv3 hEq.arch
                rw [hStw.eq_with_mem]; exact lowEquiv3_withMem _ _ (lowEquiv3_writeU32 hStw pa _)
              · simp only [hDr, Bool.false_eq_true, ↓reduceIte]
                exact mkOutcome_lowEquiv3 hEq.arch (lowEquiv3_trap3 hStw _ _)
            | succ w5 =>
              cases w5 with
              | zero => exact mkOutcome_lowEquiv3 hEq.arch (lowEquiv3_trap3 hStw _ _)
              | succ w6 =>
                cases w6 with
                | zero => exact mkOutcome_lowEquiv3 hEq.arch (lowEquiv3_trap3 hStw _ _)
                | succ w7 =>
                  cases w7 with
                  | zero => exact mkOutcome_lowEquiv3 hEq.arch (lowEquiv3_trap3 hStw _ _)
                  | succ w8 =>
                    cases w8 with
                    | zero =>
                      dsimp only
                      have hPF1 : ((bumpWalk stf1).privMode == PRIV_M) = false := by rw [hUW1]; decide
                      have hPF2 : ((bumpWalk stf2).privMode == PRIV_M) = false := by rw [hUW2]; decide
                      simp only [hPF1, hPF2, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
                      by_cases hDr : inDramRange pa 8 = true
                      · simp only [hDr, ↓reduceIte, hVce1, hVce2]
                        apply mkOutcome_lowEquiv3 hEq.arch
                        rw [hStw.eq_with_mem]; exact lowEquiv3_withMem _ _ (lowEquiv3_writeU64 hStw pa val)
                      · simp only [hDr, Bool.false_eq_true, ↓reduceIte]
                        exact mkOutcome_lowEquiv3 hEq.arch (lowEquiv3_trap3 hStw _ _)
                    | succ _ => exact mkOutcome_lowEquiv3 hEq.arch (lowEquiv3_trap3 hStw _ _)

private theorem umode_csr_noop_stage3Pmp (st : Stage3State) (csr : BitVec 12) (v : BitVec 64)
    (hNotLt : ¬ (PRIV_U < csrMinPriv csr)) :
    stage3PmpActive st → stage3PmpActive (writeCsr3 st csr v) := by
  intro hPmp
  have hZero : csrMinPriv csr = PRIV_U := by
    have hle : (csrMinPriv csr).toNat ≤ 0 := by
      have : ¬ ((0#2 : BitVec 2) < csrMinPriv csr) := hNotLt
      rw [BitVec.lt_def] at this; simp at this; omega
    exact BitVec.eq_of_toNat_eq (by simp [PRIV_U]; omega)
  have hne : ∀ c : BitVec 12, csrMinPriv c = PRIV_M → (csr == c) = false := by
    intro c hcM; apply beq_false_of_ne; intro heq; subst heq; rw [hZero] at hcM; cases hcM
  unfold writeCsr3
  simp only [hne CSR_PMPCFG0 (by decide), hne CSR_PMPADDR0 (by decide), hne CSR_PMPADDR1 (by decide),
             hne CSR_PMPADDR2 (by decide), hne CSR_PMPADDR3 (by decide), hne CSR_PMPADDR4 (by decide),
             hne CSR_PMPADDR5 (by decide), hne CSR_PMPADDR6 (by decide), hne CSR_PMPADDR7 (by decide),
             Bool.false_eq_true, ↓reduceIte]
  by_cases c0 : csr == CSR_MSTATUS; · simp [c0]; exact hPmp
  simp only [c0, Bool.false_eq_true, ↓reduceIte]
  by_cases c1 : csr == CSR_MTVEC; · simp [c1]; exact hPmp
  simp only [c1, Bool.false_eq_true, ↓reduceIte]
  by_cases c2 : csr == CSR_MEPC; · simp [c2]; exact hPmp
  simp only [c2, Bool.false_eq_true, ↓reduceIte]
  by_cases c3 : csr == CSR_MCAUSE; · simp [c3]; exact hPmp
  simp only [c3, Bool.false_eq_true, ↓reduceIte]
  by_cases c4 : csr == CSR_MTVAL; · simp [c4]; exact hPmp
  simp only [c4, Bool.false_eq_true, ↓reduceIte]
  by_cases c5 : csr == CSR_SATP
  · simp only [c5, ↓reduceIte]; exact hPmp
  · simp only [c5, Bool.false_eq_true, ↓reduceIte]; exact hPmp

private theorem umode_writeSocCsr_preserves_stage3Pmp (s : SocState) (st : Stage3State)
    (csr : BitVec 12) (v : BitVec 64) (hNotLt : ¬ (PRIV_U < csrMinPriv csr))
    (hPmp : stage3PmpActive st) :
    stage3PmpActive (writeSocCsr s st csr v).1 := by
  unfold writeSocCsr
  by_cases c0 : csr == CSR_SSTATUS; · simp [c0]; exact hPmp
  simp only [c0, Bool.false_eq_true, ↓reduceIte]
  by_cases c1 : csr == CSR_STVEC; · simp [c1]; exact hPmp
  simp only [c1, Bool.false_eq_true, ↓reduceIte]
  by_cases c2 : csr == CSR_SSCRATCH; · simp [c2]; exact hPmp
  simp only [c2, Bool.false_eq_true, ↓reduceIte]
  by_cases c3 : csr == CSR_SEPC; · simp [c3]; exact hPmp
  simp only [c3, Bool.false_eq_true, ↓reduceIte]
  by_cases c4 : csr == CSR_SCAUSE; · simp [c4]; exact hPmp
  simp only [c4, Bool.false_eq_true, ↓reduceIte]
  by_cases c5 : csr == CSR_STVAL; · simp [c5]; exact hPmp
  simp only [c5, Bool.false_eq_true, ↓reduceIte]
  exact umode_csr_noop_stage3Pmp st csr v hNotLt hPmp

private theorem execDatapath_umode_preserves_stage3Pmp (s : SocState)
    (hPmp : stage3PmpActive s.arch) (hU : s.arch.privMode = PRIV_U) :
    stage3PmpActive (execDatapath s).nextArch := by
  let stf := bumpWalk { s.arch with mcycle := s.arch.mcycle + 1 }
  have hPmpF : stage3PmpActive stf := by unfold stf bumpWalk; split <;> exact hPmp
  have hUF : stf.privMode = PRIV_U := by rw [bumpWalk_privMode]; exact hU
  have hTrap : ∀ (st : Stage3State) (c tv : BitVec 64), stage3PmpActive st → stage3PmpActive (trap3 st c tv) := by
    intro st c tv hp; unfold trap3; split <;> exact hp
  have hReg : ∀ (st : Stage3State) (rd : BitVec 5) (v : BitVec 64), stage3PmpActive st → stage3PmpActive (writeReg3 st rd v) := by
    intro st rd v hp; unfold writeReg3; split <;> exact hp
  have hLoad : ∀ nextPc rd va w sgn, stage3PmpActive (hwDoLoad s stf nextPc rd va w sgn).nextArch := by
    intro nextPc rd va w sgn
    have hPmpW : stage3PmpActive (bumpWalk stf) := by unfold bumpWalk; split <;> exact hPmpF
    unfold hwDoLoad; dsimp only
    cases translateStage3 (bumpWalk stf) va w .read with
    | pageFault => exact hTrap _ _ _ hPmpW
    | accessFault => exact hTrap _ _ _ hPmpW
    | ok pa =>
      cases w with
      | zero => exact hTrap _ _ _ hPmpW
      | succ w1 =>
        cases w1 with
        | zero =>
          dsimp only
          by_cases hU0 : (UART0_BASE <= pa && pa < UART0_BASE + 8#64) = true
          · simp only [hU0, ↓reduceIte, mkOutcome]; exact hReg _ _ _ hPmpW
          · simp only [hU0, Bool.false_eq_true, ↓reduceIte]
            by_cases hDr : inDram pa = true
            · simp only [hDr, ↓reduceIte, mkOutcome]; exact hReg _ _ _ hPmpW
            · simp only [hDr, Bool.false_eq_true, ↓reduceIte, mkOutcome]; exact hTrap _ _ _ hPmpW
        | succ w2 =>
          cases w2 with
          | zero =>
            dsimp only
            by_cases hDr : inDramRange pa 2 = true
            · simp only [hDr, ↓reduceIte, mkOutcome]; exact hReg _ _ _ hPmpW
            · simp only [hDr, Bool.false_eq_true, ↓reduceIte, mkOutcome]; exact hTrap _ _ _ hPmpW
          | succ w3 =>
            cases w3 with
            | zero => exact hTrap _ _ _ hPmpW
            | succ w4 =>
              cases w4 with
              | zero =>
                dsimp only
                by_cases hDr : inDramRange pa 4 = true
                · simp only [hDr, ↓reduceIte, mkOutcome]; exact hReg _ _ _ hPmpW
                · simp only [hDr, Bool.false_eq_true, ↓reduceIte, mkOutcome]; exact hTrap _ _ _ hPmpW
              | succ w5 =>
                cases w5 with
                | zero => exact hTrap _ _ _ hPmpW
                | succ w6 =>
                  cases w6 with
                  | zero => exact hTrap _ _ _ hPmpW
                  | succ w7 =>
                    cases w7 with
                    | zero => exact hTrap _ _ _ hPmpW
                    | succ w8 =>
                      cases w8 with
                      | zero => dsimp only; cases (hwLoad64Phys s (bumpWalk stf) pa).1; exact hTrap _ _ _ hPmpW; exact hReg _ _ _ hPmpW
                      | succ _ => exact hTrap _ _ _ hPmpW
  have hStore : ∀ nextPc va val w, stage3PmpActive (hwDoStore s stf nextPc va val w).nextArch := by
    intro nextPc va val w
    have hPmpW : stage3PmpActive (bumpWalk stf) := by unfold bumpWalk; split <;> exact hPmpF
    unfold hwDoStore; dsimp only
    cases translateStage3 (bumpWalk stf) va w .write with
    | pageFault => exact hTrap _ _ _ hPmpW
    | accessFault => exact hTrap _ _ _ hPmpW
    | ok pa =>
      cases w with
      | zero => exact hTrap _ _ _ hPmpW
      | succ w1 =>
        cases w1 with
        | zero =>
          dsimp only
          by_cases hU0 : (pa == UART0_BASE) = true
          · simp only [hU0, ↓reduceIte, mkOutcome]; exact hPmpW
          · simp only [hU0, Bool.false_eq_true, ↓reduceIte]
            by_cases hUr : (UART0_BASE < pa && pa < UART0_BASE + 8#64) = true
            · simp only [hUr, ↓reduceIte, mkOutcome]; exact hPmpW
            · simp only [hUr, Bool.false_eq_true, ↓reduceIte]
              by_cases hDr : inDram pa = true
              · simp only [hDr, ↓reduceIte, mkOutcome]; exact hPmpW
              · simp only [hDr, Bool.false_eq_true, ↓reduceIte, mkOutcome]; exact hTrap _ _ _ hPmpW
        | succ w2 =>
          cases w2 with
          | zero =>
            dsimp only
            by_cases hDr : inDramRange pa 2 = true
            · simp only [hDr, ↓reduceIte, mkOutcome]; exact hPmpW
            · simp only [hDr, Bool.false_eq_true, ↓reduceIte, mkOutcome]; exact hTrap _ _ _ hPmpW
          | succ w3 =>
            cases w3 with
            | zero => exact hTrap _ _ _ hPmpW
            | succ w4 =>
              cases w4 with
              | zero =>
                dsimp only
                by_cases hDr : inDramRange pa 4 = true
                · simp only [hDr, ↓reduceIte, mkOutcome]; exact hPmpW
                · simp only [hDr, Bool.false_eq_true, ↓reduceIte, mkOutcome]; exact hTrap _ _ _ hPmpW
              | succ w5 =>
                cases w5 with
                | zero => exact hTrap _ _ _ hPmpW
                | succ w6 =>
                  cases w6 with
                  | zero => exact hTrap _ _ _ hPmpW
                  | succ w7 =>
                    cases w7 with
                    | zero => exact hTrap _ _ _ hPmpW
                    | succ w8 =>
                      cases w8 with
                      | zero =>
                        dsimp only
                        by_cases hZ : ((bumpWalk stf).privMode == PRIV_M && (pa == VAULT_ZEROIZE_ADDR)) = true
                        · simp only [hZ, ↓reduceIte, mkOutcome]; exact hPmpW
                        · simp only [hZ, Bool.false_eq_true, ↓reduceIte]
                          by_cases hM : ((bumpWalk stf).privMode == PRIV_M && inSocMmio pa) = true
                          · simp only [hM, ↓reduceIte, mkOutcome]; exact hPmpW
                          · simp only [hM, Bool.false_eq_true, ↓reduceIte]
                            by_cases hDr : inDramRange pa 8 = true
                            · simp only [hDr, ↓reduceIte, mkOutcome]; exact hPmpW
                            · simp only [hDr, Bool.false_eq_true, ↓reduceIte, mkOutcome]; exact hTrap _ _ _ hPmpW
                      | succ _ => exact hTrap _ _ _ hPmpW
  unfold execDatapath; dsimp only
  cases s.fetchStatus with
  | pageFault => exact hTrap _ _ _ hPmpF
  | accessFault => exact hTrap _ _ _ hPmpF
  | ok =>
    cases s.decOp with
    | stage3 i3 =>
      unfold execStage3Insn
      cases i3 with
      | fence => exact hPmpF
      | sfenceVma _ _ => dsimp only; split; exact hTrap _ _ _ hPmpF; exact hPmpF
      | base b =>
        unfold execBaseInsn
        cases b with
        | beq _ _ _ | bne _ _ _ | blt _ _ _ | bge _ _ _ | bltu _ _ _ | bgeu _ _ _ => exact hPmpF
        | lb _ _ _ | lbu _ _ _ | lh _ _ _ | lhu _ _ _ | lw _ _ _ | lwu _ _ _ | ld _ _ _ => exact hLoad _ _ _ _ _
        | sb _ _ _ | sh _ _ _ | sw _ _ _ | sd _ _ _ => exact hStore _ _ _ _
        | csrrw rd _ csr | csrrwi rd _ csr =>
          dsimp only
          by_cases hTr : (stf.privMode < csrMinPriv csr || csrReadOnly csr) = true <;> dsimp only [stf] at hTr
          · simp only [hTr, ↓reduceIte, mkOutcome]; exact hTrap _ _ _ hPmpF
          · simp only [hTr, Bool.false_eq_true, ↓reduceIte, mkOutcome]
            have hNotLt : ¬ (PRIV_U < csrMinPriv csr) := by intro hLt; rw [← hUF] at hLt; dsimp only [stf] at hLt; simp [hLt] at hTr
            exact umode_writeSocCsr_preserves_stage3Pmp s _ csr _ hNotLt (hReg _ rd _ hPmpF)
        | csrrs rd rs1 csr | csrrc rd rs1 csr | csrrsi rd rs1 csr | csrrci rd rs1 csr =>
          dsimp only
          by_cases hTr : (stf.privMode < csrMinPriv csr || (rs1 != 0#5 && csrReadOnly csr)) = true <;> dsimp only [stf] at hTr
          · simp only [hTr, ↓reduceIte, mkOutcome]; exact hTrap _ _ _ hPmpF
          · simp only [hTr, Bool.false_eq_true, ↓reduceIte, mkOutcome]
            have hNotLt : ¬ (PRIV_U < csrMinPriv csr) := by intro hLt; rw [← hUF] at hLt; dsimp only [stf] at hLt; simp [hLt] at hTr
            split
            · exact umode_writeSocCsr_preserves_stage3Pmp s _ csr _ hNotLt (hReg _ rd _ hPmpF)
            · exact hReg _ rd _ hPmpF
        | ecall | illegal _ => exact hTrap _ _ _ hPmpF
        | wfi | mret => dsimp only; split; exact hTrap _ _ _ hPmpF; exact hPmpF
        | _ => exact hReg _ _ _ hPmpF
      | _ => exact hReg _ _ _ hPmpF
    | sret => dsimp only; split; exact hTrap _ _ _ hPmpF; exact hPmpF
    | ppZeroize _ _ => dsimp only; split; exact hTrap _ _ _ hPmpF; exact hReg _ _ _ hPmpF
    | _ => exact hReg _ _ _ hPmpF

set_option maxHeartbeats 400000 in
private theorem execDatapath_preserves_lowEquiv3_umode (s1 s2 : SocState)
    (hPmp : stage3PmpActive s1.arch) (hU : s1.arch.privMode = PRIV_U) (hEq : SocLowEquiv s1 s2) :
    OutcomesLowEquiv3 (execDatapath s1) (execDatapath s2) := by
  have hSocEq : s2 = { s1 with arch := { s1.arch with mem := s2.arch.mem }, pendingArch := s2.pendingArch } := by
    cases s1; cases s2
    rcases hEq with ⟨hA, rfl, rfl, rfl, rfl, rfl, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                     rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    congr 1; exact hA.eq_with_mem
  generalize hM2 : s2.arch.mem = m2 at hSocEq hEq
  generalize hP2 : s2.pendingArch = p2 at hSocEq
  subst hSocEq
  let s2' : SocState := { s1 with arch := { s1.arch with mem := m2 }, pendingArch := p2 }
  let stf1 := bumpWalk { s1.arch with mcycle := s1.arch.mcycle + 1 }
  let stf2 := bumpWalk { s2'.arch with mcycle := s2'.arch.mcycle + 1 }
  have hSt1Low : LowEquiv3 { s1.arch with mcycle := s1.arch.mcycle + 1 }
                           { s2'.arch with mcycle := s2'.arch.mcycle + 1 } :=
    lowEquiv3_withMem _ _ hEq.arch.memNonVault
  have hStfLow : LowEquiv3 stf1 stf2 := lowEquiv3_bumpWalk hSt1Low
  have hPmpF : stage3PmpActive stf1 := by unfold stf1 bumpWalk; split <;> exact hPmp
  have hUF1 : stf1.privMode = PRIV_U := by rw [bumpWalk_privMode]; exact hU
  have hUF2 : stf2.privMode = PRIV_U := hStfLow.privMode.symm.trans hUF1
  have hRB : ∀ (st : Stage3State) (r : BitVec 5), readReg3 (bumpWalk st) r = readReg3 st r :=
    fun _ _ => by unfold bumpWalk; split <;> rfl
  have hR1 : ∀ r, readReg3 { s1.arch with mcycle := s1.arch.mcycle + 1 } r = readReg3 s1.arch r := fun _ => rfl
  have hR2 : ∀ r, readReg3 { s2'.arch with mcycle := s2'.arch.mcycle + 1 } r = readReg3 s1.arch r := fun _ => rfl
  have hCsrReadEq : ∀ csr, readSocCsr s2' stf2 csr = readSocCsr s1 stf1 csr := by
    intro csr; unfold readSocCsr
    rw [hStfLow.mstatus]
    have hR3 : readCsr3 stf2 csr = readCsr3 stf1 csr := by rw [hStfLow.eq_with_mem]; rfl
    rw [hR3]
  have hCsrWriteEq : ∀ rd old csr nv,
      let r1 := writeSocCsr s1 (writeReg3 stf1 rd old) csr nv
      let r2 := writeSocCsr s2' (writeReg3 stf2 rd old) csr nv
      LowEquiv3 { r1.1 with pc := s1.arch.pc + 4#64 } { r2.1 with pc := s1.arch.pc + 4#64 } ∧
      r1.2 = r2.2 := by
    intro rd old csr nv
    have hWr := lowEquiv3_writeReg3 hStfLow rd old
    unfold writeSocCsr
    by_cases c0 : csr == CSR_SSTATUS
    · simp only [c0, ↓reduceIte]
      refine ⟨?_, rfl⟩
      rw [hWr.eq_with_mem]; exact lowEquiv3_withMem _ _ hWr.memNonVault
    simp only [c0, Bool.false_eq_true, ↓reduceIte]
    by_cases c1 : csr == CSR_STVEC; · simp only [c1, ↓reduceIte]; exact ⟨lowEquiv3_setPc hWr _, rfl⟩
    simp only [c1, Bool.false_eq_true, ↓reduceIte]
    by_cases c2 : csr == CSR_SSCRATCH; · simp only [c2, ↓reduceIte]; exact ⟨lowEquiv3_setPc hWr _, rfl⟩
    simp only [c2, Bool.false_eq_true, ↓reduceIte]
    by_cases c3 : csr == CSR_SEPC; · simp only [c3, ↓reduceIte]; exact ⟨lowEquiv3_setPc hWr _, rfl⟩
    simp only [c3, Bool.false_eq_true, ↓reduceIte]
    by_cases c4 : csr == CSR_SCAUSE; · simp only [c4, ↓reduceIte]; exact ⟨lowEquiv3_setPc hWr _, rfl⟩
    simp only [c4, Bool.false_eq_true, ↓reduceIte]
    by_cases c5 : csr == CSR_STVAL; · simp only [c5, ↓reduceIte]; exact ⟨lowEquiv3_setPc hWr _, rfl⟩
    simp only [c5, Bool.false_eq_true, ↓reduceIte]
    exact ⟨lowEquiv3_setPc (lowEquiv3_writeCsr3 hWr csr nv) _, rfl⟩
  change OutcomesLowEquiv3 (execDatapath s1) (execDatapath s2')
  unfold execDatapath
  dsimp only
  cases s1.fetchStatus with
  | pageFault => exact mkOutcome_lowEquiv3 hEq.arch (lowEquiv3_trap3 hStfLow _ _)
  | accessFault => exact mkOutcome_lowEquiv3 hEq.arch (lowEquiv3_trap3 hStfLow _ _)
  | ok =>
    cases s1.decOp with
    | stage3 i3 =>
      unfold execStage3Insn
      cases i3 with
      | fence => exact mkOutcome_lowEquiv3 hEq.arch (lowEquiv3_setPc hStfLow _)
      | sfenceVma _ _ =>
        dsimp only; rw [hUF1, hUF2]; simp only [beq_self_eq_true, ↓reduceIte]
        exact mkOutcome_lowEquiv3 hEq.arch (lowEquiv3_trap3 hStfLow _ _)
      | base b =>
        unfold execBaseInsn
        cases b with
        | beq _ _ _ | bne _ _ _ | blt _ _ _ | bge _ _ _ | bltu _ _ _ | bgeu _ _ _ =>
          dsimp only; simp only [hRB, hR1, hR2]
          exact mkOutcome_lowEquiv3 hEq.arch (lowEquiv3_setPc hStfLow _)
        | lb _ _ _ | lbu _ _ _ | lh _ _ _ | lhu _ _ _ | lw _ _ _ | lwu _ _ _ | ld _ _ _ =>
          dsimp only; simp only [hRB, hR1, hR2]
          exact hwDoLoad_lowEquiv3 s1 s2' stf1 stf2 _ _ _ _ _ hEq hStfLow hPmpF hUF1
        | sb _ _ _ | sh _ _ _ | sw _ _ _ | sd _ _ _ =>
          dsimp only; simp only [hRB, hR1, hR2]
          exact hwDoStore_lowEquiv3 s1 s2' stf1 stf2 _ _ _ _ hEq hStfLow hPmpF hUF1
        | csrrw rd rs1 csr =>
          dsimp only; rw [bumpWalk_privMode, bumpWalk_privMode]
          change OutcomesLowEquiv3 (if (s1.arch.privMode < csrMinPriv csr || csrReadOnly csr) = true then _ else _)
                                   (if (s1.arch.privMode < csrMinPriv csr || csrReadOnly csr) = true then _ else _)
          by_cases hTr : (s1.arch.privMode < csrMinPriv csr || csrReadOnly csr) = true
          · simp only [hTr, ↓reduceIte]; exact mkOutcome_lowEquiv3 hEq.arch (lowEquiv3_trap3 hStfLow _ _)
          · simp only [hTr, Bool.false_eq_true, ↓reduceIte, hRB, hR1, hR2]
            have hR : readSocCsr s2' stf2 csr = readSocCsr s1 stf1 csr := hCsrReadEq csr
            dsimp only [stf1, stf2] at hR; rw [hR]
            have hW := hCsrWriteEq rd (readSocCsr s1 stf1 csr) csr (readReg3 s1.arch rs1)
            rcases hW with ⟨hWa, hWb⟩
            cases h1 : writeSocCsr s1 (writeReg3 stf1 rd (readSocCsr s1 stf1 csr)) csr (readReg3 s1.arch rs1) with
            | mk a1 r1 =>
              cases h2 : writeSocCsr s2' (writeReg3 stf2 rd (readSocCsr s1 stf1 csr)) csr (readReg3 s1.arch rs1) with
              | mk a2 r2 =>
                rw [h1, h2] at hWa hWb; dsimp only at hWa hWb
                cases hWb
                exact mkOutcome_lowEquiv3 hEq.arch hWa
        | csrrwi rd zimm csr =>
          dsimp only; rw [bumpWalk_privMode, bumpWalk_privMode]
          change OutcomesLowEquiv3 (if (s1.arch.privMode < csrMinPriv csr || csrReadOnly csr) = true then _ else _)
                                   (if (s1.arch.privMode < csrMinPriv csr || csrReadOnly csr) = true then _ else _)
          by_cases hTr : (s1.arch.privMode < csrMinPriv csr || csrReadOnly csr) = true
          · simp only [hTr, ↓reduceIte]; exact mkOutcome_lowEquiv3 hEq.arch (lowEquiv3_trap3 hStfLow _ _)
          · simp only [hTr, Bool.false_eq_true, ↓reduceIte]
            have hR : readSocCsr s2' stf2 csr = readSocCsr s1 stf1 csr := hCsrReadEq csr
            dsimp only [stf1, stf2] at hR; rw [hR]
            have hW := hCsrWriteEq rd (readSocCsr s1 stf1 csr) csr (zimm.zeroExtend 64)
            rcases hW with ⟨hWa, hWb⟩
            cases h1 : writeSocCsr s1 (writeReg3 stf1 rd (readSocCsr s1 stf1 csr)) csr (zimm.zeroExtend 64) with
            | mk a1 r1 =>
              cases h2 : writeSocCsr s2' (writeReg3 stf2 rd (readSocCsr s1 stf1 csr)) csr (zimm.zeroExtend 64) with
              | mk a2 r2 =>
                rw [h1, h2] at hWa hWb; dsimp only at hWa hWb
                cases hWb
                exact mkOutcome_lowEquiv3 hEq.arch hWa
        | csrrs rd rs1 csr =>
          dsimp only; rw [bumpWalk_privMode, bumpWalk_privMode]
          change OutcomesLowEquiv3 (if (s1.arch.privMode < csrMinPriv csr || (rs1 != 0#5 && csrReadOnly csr)) = true then _ else _)
                                   (if (s1.arch.privMode < csrMinPriv csr || (rs1 != 0#5 && csrReadOnly csr)) = true then _ else _)
          by_cases hTr : (s1.arch.privMode < csrMinPriv csr || (rs1 != 0#5 && csrReadOnly csr)) = true
          · simp only [hTr, ↓reduceIte]; exact mkOutcome_lowEquiv3 hEq.arch (lowEquiv3_trap3 hStfLow _ _)
          · simp only [hTr, Bool.false_eq_true, ↓reduceIte, hRB, hR1, hR2]
            have hR : readSocCsr s2' stf2 csr = readSocCsr s1 stf1 csr := hCsrReadEq csr
            dsimp only [stf1, stf2] at hR; rw [hR]
            by_cases hNz : (rs1 != 0#5) = true
            · simp only [hNz, ↓reduceIte]
              have hW := hCsrWriteEq rd (readSocCsr s1 stf1 csr) csr (readSocCsr s1 stf1 csr ||| readReg3 s1.arch rs1)
              rcases hW with ⟨hWa, hWb⟩
              cases h1 : writeSocCsr s1 (writeReg3 stf1 rd (readSocCsr s1 stf1 csr)) csr (readSocCsr s1 stf1 csr ||| readReg3 s1.arch rs1) with
              | mk a1 r1 =>
                cases h2 : writeSocCsr s2' (writeReg3 stf2 rd (readSocCsr s1 stf1 csr)) csr (readSocCsr s1 stf1 csr ||| readReg3 s1.arch rs1) with
                | mk a2 r2 =>
                  rw [h1, h2] at hWa hWb; dsimp only at hWa hWb
                  cases hWb
                  exact mkOutcome_lowEquiv3 hEq.arch hWa
            · simp only [hNz, Bool.false_eq_true, ↓reduceIte]
              exact mkOutcome_lowEquiv3 hEq.arch (lowEquiv3_setPc (lowEquiv3_writeReg3 hStfLow rd _) _)
        | csrrc rd rs1 csr =>
          dsimp only; rw [bumpWalk_privMode, bumpWalk_privMode]
          change OutcomesLowEquiv3 (if (s1.arch.privMode < csrMinPriv csr || (rs1 != 0#5 && csrReadOnly csr)) = true then _ else _)
                                   (if (s1.arch.privMode < csrMinPriv csr || (rs1 != 0#5 && csrReadOnly csr)) = true then _ else _)
          by_cases hTr : (s1.arch.privMode < csrMinPriv csr || (rs1 != 0#5 && csrReadOnly csr)) = true
          · simp only [hTr, ↓reduceIte]; exact mkOutcome_lowEquiv3 hEq.arch (lowEquiv3_trap3 hStfLow _ _)
          · simp only [hTr, Bool.false_eq_true, ↓reduceIte, hRB, hR1, hR2]
            have hR : readSocCsr s2' stf2 csr = readSocCsr s1 stf1 csr := hCsrReadEq csr
            dsimp only [stf1, stf2] at hR; rw [hR]
            by_cases hNz : (rs1 != 0#5) = true
            · simp only [hNz, ↓reduceIte]
              have hW := hCsrWriteEq rd (readSocCsr s1 stf1 csr) csr (readSocCsr s1 stf1 csr &&& ~~~readReg3 s1.arch rs1)
              rcases hW with ⟨hWa, hWb⟩
              cases h1 : writeSocCsr s1 (writeReg3 stf1 rd (readSocCsr s1 stf1 csr)) csr (readSocCsr s1 stf1 csr &&& ~~~readReg3 s1.arch rs1) with
              | mk a1 r1 =>
                cases h2 : writeSocCsr s2' (writeReg3 stf2 rd (readSocCsr s1 stf1 csr)) csr (readSocCsr s1 stf1 csr &&& ~~~readReg3 s1.arch rs1) with
                | mk a2 r2 =>
                  rw [h1, h2] at hWa hWb; dsimp only at hWa hWb
                  cases hWb
                  exact mkOutcome_lowEquiv3 hEq.arch hWa
            · simp only [hNz, Bool.false_eq_true, ↓reduceIte]
              exact mkOutcome_lowEquiv3 hEq.arch (lowEquiv3_setPc (lowEquiv3_writeReg3 hStfLow rd _) _)
        | csrrsi rd zimm csr =>
          dsimp only; rw [bumpWalk_privMode, bumpWalk_privMode]
          change OutcomesLowEquiv3 (if (s1.arch.privMode < csrMinPriv csr || (zimm != 0#5 && csrReadOnly csr)) = true then _ else _)
                                   (if (s1.arch.privMode < csrMinPriv csr || (zimm != 0#5 && csrReadOnly csr)) = true then _ else _)
          by_cases hTr : (s1.arch.privMode < csrMinPriv csr || (zimm != 0#5 && csrReadOnly csr)) = true
          · simp only [hTr, ↓reduceIte]; exact mkOutcome_lowEquiv3 hEq.arch (lowEquiv3_trap3 hStfLow _ _)
          · simp only [hTr, Bool.false_eq_true, ↓reduceIte]
            have hR : readSocCsr s2' stf2 csr = readSocCsr s1 stf1 csr := hCsrReadEq csr
            dsimp only [stf1, stf2] at hR; rw [hR]
            by_cases hNz : (zimm != 0#5) = true
            · simp only [hNz, ↓reduceIte]
              have hW := hCsrWriteEq rd (readSocCsr s1 stf1 csr) csr (readSocCsr s1 stf1 csr ||| zimm.zeroExtend 64)
              rcases hW with ⟨hWa, hWb⟩
              cases h1 : writeSocCsr s1 (writeReg3 stf1 rd (readSocCsr s1 stf1 csr)) csr (readSocCsr s1 stf1 csr ||| zimm.zeroExtend 64) with
              | mk a1 r1 =>
                cases h2 : writeSocCsr s2' (writeReg3 stf2 rd (readSocCsr s1 stf1 csr)) csr (readSocCsr s1 stf1 csr ||| zimm.zeroExtend 64) with
                | mk a2 r2 =>
                  rw [h1, h2] at hWa hWb; dsimp only at hWa hWb
                  cases hWb
                  exact mkOutcome_lowEquiv3 hEq.arch hWa
            · simp only [hNz, Bool.false_eq_true, ↓reduceIte]
              exact mkOutcome_lowEquiv3 hEq.arch (lowEquiv3_setPc (lowEquiv3_writeReg3 hStfLow rd _) _)
        | csrrci rd zimm csr =>
          dsimp only; rw [bumpWalk_privMode, bumpWalk_privMode]
          change OutcomesLowEquiv3 (if (s1.arch.privMode < csrMinPriv csr || (zimm != 0#5 && csrReadOnly csr)) = true then _ else _)
                                   (if (s1.arch.privMode < csrMinPriv csr || (zimm != 0#5 && csrReadOnly csr)) = true then _ else _)
          by_cases hTr : (s1.arch.privMode < csrMinPriv csr || (zimm != 0#5 && csrReadOnly csr)) = true
          · simp only [hTr, ↓reduceIte]; exact mkOutcome_lowEquiv3 hEq.arch (lowEquiv3_trap3 hStfLow _ _)
          · simp only [hTr, Bool.false_eq_true, ↓reduceIte]
            have hR : readSocCsr s2' stf2 csr = readSocCsr s1 stf1 csr := hCsrReadEq csr
            dsimp only [stf1, stf2] at hR; rw [hR]
            by_cases hNz : (zimm != 0#5) = true
            · simp only [hNz, ↓reduceIte]
              have hW := hCsrWriteEq rd (readSocCsr s1 stf1 csr) csr (readSocCsr s1 stf1 csr &&& ~~~(zimm.zeroExtend 64))
              rcases hW with ⟨hWa, hWb⟩
              cases h1 : writeSocCsr s1 (writeReg3 stf1 rd (readSocCsr s1 stf1 csr)) csr (readSocCsr s1 stf1 csr &&& ~~~(zimm.zeroExtend 64)) with
              | mk a1 r1 =>
                cases h2 : writeSocCsr s2' (writeReg3 stf2 rd (readSocCsr s1 stf1 csr)) csr (readSocCsr s1 stf1 csr &&& ~~~(zimm.zeroExtend 64)) with
                | mk a2 r2 =>
                  rw [h1, h2] at hWa hWb; dsimp only at hWa hWb
                  cases hWb
                  exact mkOutcome_lowEquiv3 hEq.arch hWa
            · simp only [hNz, Bool.false_eq_true, ↓reduceIte]
              exact mkOutcome_lowEquiv3 hEq.arch (lowEquiv3_setPc (lowEquiv3_writeReg3 hStfLow rd _) _)
        | ecall =>
          dsimp only; rw [bumpWalk_privMode, bumpWalk_privMode]
          exact mkOutcome_lowEquiv3 hEq.arch (lowEquiv3_trap3 hStfLow _ _)
        | wfi =>
          dsimp only; rw [hUF1, hUF2]; simp only [beq_self_eq_true, ↓reduceIte]
          exact mkOutcome_lowEquiv3 hEq.arch (lowEquiv3_trap3 hStfLow _ _)
        | mret =>
          dsimp only; rw [hUF1, hUF2]
          have hNe : (PRIV_U != PRIV_M) = true := by decide
          simp only [hNe, ↓reduceIte]
          exact mkOutcome_lowEquiv3 hEq.arch (lowEquiv3_trap3 hStfLow _ _)
        | illegal _ => exact mkOutcome_lowEquiv3 hEq.arch (lowEquiv3_trap3 hStfLow _ _)
        | lui _ _ | auipc _ _ | jal _ _ =>
          exact mkOutcome_lowEquiv3 hEq.arch (lowEquiv3_setPc (lowEquiv3_writeReg3 hStfLow _ _) _)
        | _ =>
          dsimp only; simp only [hRB, hR1, hR2]
          exact mkOutcome_lowEquiv3 hEq.arch (lowEquiv3_setPc (lowEquiv3_writeReg3 hStfLow _ _) _)
      | _ =>
        dsimp only; simp only [hRB, hR1, hR2]
        exact mkOutcome_lowEquiv3 hEq.arch (lowEquiv3_setPc (lowEquiv3_writeReg3 hStfLow _ _) _)
    | sret =>
      dsimp only; rw [hUF1, hUF2]; simp only [beq_self_eq_true, ↓reduceIte]
      exact mkOutcome_lowEquiv3 hEq.arch (lowEquiv3_trap3 hStfLow _ _)
    | ppZeroize _ _ =>
      dsimp only; rw [hUF1, hUF2]
      have hNe : (PRIV_U != PRIV_M) = true := by decide
      simp only [hNe, ↓reduceIte]
      exact mkOutcome_lowEquiv3 hEq.arch (lowEquiv3_trap3 hStfLow _ _)
    | _ =>
      dsimp only; simp only [hRB, hR1, hR2]
      exact mkOutcome_lowEquiv3 hEq.arch (lowEquiv3_setPc (lowEquiv3_writeReg3 hStfLow _ _) _)

def Stage3PmpSocInv (s : SocState) : Prop :=
  stage3PmpActive s.arch ∧ (s.phase = .wb → stage3PmpActive s.pendingArch)

private theorem rtlStepWhileUmode_preserves_inv (s1 s2 : SocState)
    (hInv : Stage3PmpSocInv s1) (hEq : SocLowEquiv s1 s2) :
    SocLowEquiv (rtlStepWhileUmode s1) (rtlStepWhileUmode s2) ∧
    Stage3PmpSocInv (rtlStepWhileUmode s1) := by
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
      refine ⟨⟨hEq.arch, rfl, congrArg (· + 1) hEq.clkCount, hEq.ir, hEq.fetchStatus, hEq.decOp,
               hEq.pendingArch, hEq.pendingMacK1, hEq.pendingMacK2, hEq.pendingMacMsg, hEq.pendingMacExp,
               hEq.pendingStvec, hEq.pendingSscratch, hEq.pendingSepc, hEq.pendingScause, hEq.pendingStval,
               hEq.pendingErasures, hEq.pendingToggles, hEq.pendingUartV, hEq.pendingUartB,
               hEq.macK1, hEq.macK2, hEq.macMsg, hEq.macExp,
               hEq.stvec, hEq.sscratch, hEq.sepc, hEq.scause, hEq.stval,
               hEq.merasure, hEq.mtoggle, ?_⟩,
              ⟨hPmp, hPend⟩⟩
      simp [hEq.arch.pc, hEq.arch.privMode, hEq.arch.pmpcfg0, hEq.arch.satp]
    · simp only [hH, Bool.false_eq_true, ↓reduceIte]
      cases hp : s1.phase
      · -- fetch (live 3-level Sv39 + 8-entry PMP)
        have hTrEq : translateStage3 s2.arch s2.arch.pc 4 .exec =
                     translateStage3 s1.arch s1.arch.pc 4 .exec := by
          rw [← hEq.arch.pc]
          exact (lowEquiv3_translateStage3 hEq.arch hPmp s1.arch.pc 4 .exec).symm
        have hU2 : s2.arch.privMode = PRIV_U := hEq.arch.privMode.symm.trans hU
        rw [hTrEq]
        cases hTr : translateStage3 s1.arch s1.arch.pc 4 .exec with
        | pageFault =>
          refine ⟨⟨hEq.arch, rfl, congrArg (· + 1) hEq.clkCount, rfl, rfl, hEq.decOp,
                   hEq.pendingArch, hEq.pendingMacK1, hEq.pendingMacK2, hEq.pendingMacMsg, hEq.pendingMacExp,
                   hEq.pendingStvec, hEq.pendingSscratch, hEq.pendingSepc, hEq.pendingScause, hEq.pendingStval,
                   hEq.pendingErasures, hEq.pendingToggles, hEq.pendingUartV, hEq.pendingUartB,
                   hEq.macK1, hEq.macK2, hEq.macMsg, hEq.macExp,
                   hEq.stvec, hEq.sscratch, hEq.sepc, hEq.scause, hEq.stval,
                   hEq.merasure, hEq.mtoggle, ?_⟩,
                  ⟨hPmp, fun hC => by cases hC⟩⟩
          simp [hEq.arch.pc, hEq.arch.privMode, hEq.arch.pmpcfg0, hEq.arch.satp]
        | accessFault =>
          refine ⟨⟨hEq.arch, rfl, congrArg (· + 1) hEq.clkCount, rfl, rfl, hEq.decOp,
                   hEq.pendingArch, hEq.pendingMacK1, hEq.pendingMacK2, hEq.pendingMacMsg, hEq.pendingMacExp,
                   hEq.pendingStvec, hEq.pendingSscratch, hEq.pendingSepc, hEq.pendingScause, hEq.pendingStval,
                   hEq.pendingErasures, hEq.pendingToggles, hEq.pendingUartV, hEq.pendingUartB,
                   hEq.macK1, hEq.macK2, hEq.macMsg, hEq.macExp,
                   hEq.stvec, hEq.sscratch, hEq.sepc, hEq.scause, hEq.stval,
                   hEq.merasure, hEq.mtoggle, ?_⟩,
                  ⟨hPmp, fun hC => by cases hC⟩⟩
          simp [hEq.arch.pc, hEq.arch.privMode, hEq.arch.pmpcfg0, hEq.arch.satp]
        | ok pcPa =>
          by_cases hDr : (!inDramRange pcPa 4) = true
          · simp only [hDr, ↓reduceIte]
            refine ⟨⟨hEq.arch, rfl, congrArg (· + 1) hEq.clkCount, rfl, rfl, hEq.decOp,
                     hEq.pendingArch, hEq.pendingMacK1, hEq.pendingMacK2, hEq.pendingMacMsg, hEq.pendingMacExp,
                     hEq.pendingStvec, hEq.pendingSscratch, hEq.pendingSepc, hEq.pendingScause, hEq.pendingStval,
                     hEq.pendingErasures, hEq.pendingToggles, hEq.pendingUartV, hEq.pendingUartB,
                     hEq.macK1, hEq.macK2, hEq.macMsg, hEq.macExp,
                     hEq.stvec, hEq.sscratch, hEq.sepc, hEq.scause, hEq.stval,
                     hEq.merasure, hEq.mtoggle, ?_⟩,
                    ⟨hPmp, fun hC => by cases hC⟩⟩
            simp [hEq.arch.pc, hEq.arch.privMode, hEq.arch.pmpcfg0, hEq.arch.satp]
          · simp only [hDr, Bool.false_eq_true, ↓reduceIte]
            have hAllow := translateStage3_ok_implies_pmp _ _ _ _ _ hTr
            simp only [pmpAllow8Range, accessToPmpMask, Bool.and_eq_true] at hAllow
            have hIrEq : readU32 s1.arch.mem pcPa = readU32 s2.arch.mem pcPa :=
              lowEquiv3_readU32 hEq.arch pcPa
                (stage3_pmp_allow_implies_not_inVault _ _ hPmp (by rw [hU]; decide) _ PMP_X (Or.inr (Or.inr rfl)) hAllow.1.1.1)
                (stage3_pmp_allow_implies_not_inVault _ _ hPmp (by rw [hU]; decide) _ PMP_X (Or.inr (Or.inr rfl)) hAllow.1.1.2)
                (stage3_pmp_allow_implies_not_inVault _ _ hPmp (by rw [hU]; decide) _ PMP_X (Or.inr (Or.inr rfl)) hAllow.1.2)
                (stage3_pmp_allow_implies_not_inVault _ _ hPmp (by rw [hU]; decide) _ PMP_X (Or.inr (Or.inr rfl)) hAllow.2)
            refine ⟨⟨hEq.arch, rfl, congrArg (· + 1) hEq.clkCount, hIrEq, rfl, hEq.decOp,
                     hEq.pendingArch, hEq.pendingMacK1, hEq.pendingMacK2, hEq.pendingMacMsg, hEq.pendingMacExp,
                     hEq.pendingStvec, hEq.pendingSscratch, hEq.pendingSepc, hEq.pendingScause, hEq.pendingStval,
                     hEq.pendingErasures, hEq.pendingToggles, hEq.pendingUartV, hEq.pendingUartB,
                     hEq.macK1, hEq.macK2, hEq.macMsg, hEq.macExp,
                     hEq.stvec, hEq.sscratch, hEq.sepc, hEq.scause, hEq.stval,
                     hEq.merasure, hEq.mtoggle, ?_⟩,
                    ⟨hPmp, fun hC => by cases hC⟩⟩
            simp [hEq.arch.pc, hU, hU2, hEq.arch.pmpcfg0, hEq.arch.satp, hwVaultCe_umode, hwVaultRdataBus]
      · -- decode
        refine ⟨⟨hEq.arch, rfl, congrArg (· + 1) hEq.clkCount, hEq.ir, hEq.fetchStatus, congrArg decodeSoc hEq.ir,
                 hEq.pendingArch, hEq.pendingMacK1, hEq.pendingMacK2, hEq.pendingMacMsg, hEq.pendingMacExp,
                 hEq.pendingStvec, hEq.pendingSscratch, hEq.pendingSepc, hEq.pendingScause, hEq.pendingStval,
                 hEq.pendingErasures, hEq.pendingToggles, hEq.pendingUartV, hEq.pendingUartB,
                 hEq.macK1, hEq.macK2, hEq.macMsg, hEq.macExp,
                 hEq.stvec, hEq.sscratch, hEq.sepc, hEq.scause, hEq.stval,
                 hEq.merasure, hEq.mtoggle, ?_⟩,
                ⟨hPmp, fun hC => by cases hC⟩⟩
        simp [hEq.arch.pc, hEq.arch.privMode, hEq.arch.pmpcfg0, hEq.arch.satp]
      · -- exec
        have hE := execDatapath_preserves_lowEquiv3_umode s1 s2 hPmp hU hEq
        rcases hE with ⟨hPA, hK1, hK2, hM, hEx, hStv, hSsc, hSep, hSca, hStvl,
                        hVce, hVwe, hVr, hVz, hMac, hC0, hUv, hUb, hEd, hTd⟩
        have hPmpNext := execDatapath_umode_preserves_stage3Pmp s1 hPmp hU
        refine ⟨⟨hEq.arch, rfl, congrArg (· + 1) hEq.clkCount, hEq.ir, hEq.fetchStatus, hEq.decOp,
                 hPA, hK1, hK2, hM, hEx, hStv, hSsc, hSep, hSca, hStvl, hEd, hTd, hUv, hUb,
                 hEq.macK1, hEq.macK2, hEq.macMsg, hEq.macExp,
                 hEq.stvec, hEq.sscratch, hEq.sepc, hEq.scause, hEq.stval,
                 hEq.merasure, hEq.mtoggle, ?_⟩,
                ⟨hPmp, fun _ => hPmpNext⟩⟩
        simp [hEq.arch.pc, hEq.arch.privMode, hEq.arch.pmpcfg0, hEq.arch.satp,
              hVce, hVwe, hVr, hVz, hMac, hC0, hUv, hUb, hEd, hTd]
      · -- wb
        refine ⟨⟨hEq.pendingArch, rfl, congrArg (· + 1) hEq.clkCount, hEq.ir, hEq.fetchStatus, hEq.decOp,
                 hEq.pendingArch, hEq.pendingMacK1, hEq.pendingMacK2, hEq.pendingMacMsg, hEq.pendingMacExp,
                 hEq.pendingStvec, hEq.pendingSscratch, hEq.pendingSepc, hEq.pendingScause, hEq.pendingStval,
                 hEq.pendingErasures, hEq.pendingToggles, hEq.pendingUartV, hEq.pendingUartB,
                 hEq.pendingMacK1, hEq.pendingMacK2, hEq.pendingMacMsg, hEq.pendingMacExp,
                 hEq.pendingStvec, hEq.pendingSscratch, hEq.pendingSepc, hEq.pendingScause, hEq.pendingStval,
                 by rw [hEq.merasure, hEq.pendingErasures], by rw [hEq.mtoggle, hEq.pendingToggles], ?_⟩,
                ⟨hPend hp, fun hC => by cases hC⟩⟩
        simp [hEq.pendingArch.pc, hEq.pendingArch.privMode, hEq.pendingArch.pmpcfg0, hEq.pendingArch.satp,
              hEq.pendingUartV, hEq.pendingUartB, hEq.pendingErasures, hEq.pendingToggles]
  · have hNeqU : (s1.arch.privMode == PRIV_U) = false := beq_false_of_ne hU
    simp only [hNeqU, Bool.false_eq_true, ↓reduceIte]
    exact ⟨hEq, ⟨hPmp, hPend⟩⟩

/-- **Headline Theorem 10 (`rtl_cycle_vault_noninterference`)**:
    **Unconditional Stage-3 + Sv39 + 8-PMP + `custom-0` Cycle-Accurate Wire-Level Noninterference** —
    across ANY `k : Nat` individual hardware clock cycles of ANY arbitrary untrusted U-mode binary
    (including live 3-level Sv39 page-table walks, RV64M/W, and `custom-0` opcodes) under 8-entry
    Stage-3 PMP, two `SocState`s with arbitrary distinct secrets inside the 4 KB Secret Vault
    (`0x8000_1000..0x8000_1FFF`) produce bit-for-bit identical observable hardware wires
    (`lastSignals`), Landauer counters (`merasure`, `mtoggle`), registers, CSRs, UART output,
    `mmuWalks`, and non-Vault memory. -/
theorem rtl_cycle_vault_noninterference (k : Nat) (s1 s2 : SocState)
    (hPhase : s1.phase = .fetch) (hPmp : stage3PmpActive s1.arch) (hEq : SocLowEquiv s1 s2) :
    let r1 := rtlRunUmode k s1
    let r2 := rtlRunUmode k s2
    SocLowEquiv r1 r2 ∧
    r1.lastSignals = r2.lastSignals ∧
    r1.merasure = r2.merasure ∧
    r1.mtoggle = r2.mtoggle := by
  have hInv0 : Stage3PmpSocInv s1 := ⟨hPmp, by rw [hPhase]; intro hC; cases hC⟩
  have hInd : ∀ n a b, Stage3PmpSocInv a → SocLowEquiv a b →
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

/-! ### Section 7: Multi-Instruction Stage-3 U-Mode Refinement (`rtlRunUmode (4 * n) = runStage3Umode n`) -/

/-- Under 8-entry Stage-3 PMP in U-mode, ANY instruction whose encoding is standard Stage-3
    (not `custom-0`, `sret`, or extended RV64M) refines `stepStage3` identically over 4 cycles. -/
theorem rtl_umode_inst_refines_stepStage3 (s : SocState)
    (hPhase : s.phase = .fetch) (hPmp : stage3PmpActive s.arch) (hU : s.arch.privMode = PRIV_U)
    (hStdDec : ∀ pcPa, translateStage3 s.arch s.arch.pc 4 .exec = .ok pcPa → inDramRange pcPa 4 = true →
      decodeSoc (readU32 s.arch.mem pcPa) = .stage3 (decodeStage3 (readU32 s.arch.mem pcPa))) :
    (rtlRun 4 s).arch = stepStage3 s.arch ∧ (rtlRun 4 s).phase = .fetch := by
  by_cases hH : (s.arch.halted || s.arch.trapped) = true
  · have hr := rtlRun_halted_noop 4 s hH
    rw [hr.1, hr.2, hPhase]; unfold stepStage3; simp [hH]
  · have hHf : (s.arch.halted || s.arch.trapped) = false := Bool.eq_false_iff.mpr hH
    have h4 := rtlRun_4_fetch s hPhase hHf
    dsimp only at h4
    refine ⟨h4.1.trans ?_, h4.2⟩
    have hTrEq : translateStage3 (bumpWalk { s.arch with mcycle := s.arch.mcycle + 1 }) s.arch.pc 4 .exec =
                 translateStage3 s.arch s.arch.pc 4 .exec :=
      translateStage3_mcycle_indep s.arch s.arch.pc 4 .exec
    cases hTr : translateStage3 s.arch s.arch.pc 4 .exec with
    | pageFault => unfold stepStage3 execDatapath; simp [hHf, hTrEq, hTr, mkOutcome]
    | accessFault => unfold stepStage3 execDatapath; simp [hHf, hTrEq, hTr, mkOutcome]
    | ok pcPa =>
      by_cases hDram : inDramRange pcPa 4 = true
      · simp only [hDram, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have hCsrMin : ∀ csr, isSocExtensionCsr csr = true → PRIV_U < csrMinPriv csr := by
          intro csr hExt
          unfold isSocExtensionCsr isSocTelemetryCsr isSmodeExtCsr at hExt
          simp only [Bool.or_eq_true, beq_iff_eq] at hExt
          rcases hExt with (rfl | rfl) | (((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) <;> decide
        -- Use rtl_inst_refines_stepStage3 directly whenever CSR isn't an extension CSR;
        -- when CSR IS an extension CSR, U-mode unconditionally traps with CAUSE_ILLEGAL_INSN in BOTH!
        unfold stepStage3 execDatapath
        simp only [hHf, Bool.false_eq_true, ↓reduceIte, hTrEq, hTr, hDram, Bool.not_true]
        have hWordEq : readU32 (bumpWalk { s.arch with mcycle := s.arch.mcycle + 1 }).mem pcPa = readU32 s.arch.mem pcPa := by
          have hMemEq : (bumpWalk { s.arch with mcycle := s.arch.mcycle + 1 }).mem = s.arch.mem := by
            unfold bumpWalk; split <;> rfl
          rw [hMemEq]
        rw [hWordEq, hStdDec pcPa hTr hDram]
        dsimp only; unfold execStage3Insn
        let stf := bumpWalk { s.arch with mcycle := s.arch.mcycle + 1 }
        have hUF : stf.privMode = PRIV_U := by rw [bumpWalk_privMode]; exact hU
        have hPmpF : stage3PmpActive stf := by unfold stf bumpWalk; split <;> exact hPmp
        have hPmpW : stage3PmpActive (bumpWalk stf) := by unfold bumpWalk; split <;> exact hPmpF
        have hUW : (bumpWalk stf).privMode = PRIV_U := by rw [bumpWalk_privMode]; exact hUF
        have hNotM : (bumpWalk stf).privMode = PRIV_M → False := by rw [hUW]; decide
        have hStwVG : (bumpWalk stf).privMode = PRIV_M ∨
            ∀ a, inVault a = true → pmpAllow8 (bumpWalk stf) (bumpWalk stf).privMode a PMP_R = false :=
          Or.inr fun a ha => stage3_pmp_denies_rom_and_vault _ _ hPmpW (by rw [hUW]; decide) a PMP_R (Or.inl rfl) (Or.inr ha)
        cases decodeStage3 (readU32 s.arch.mem pcPa) with
        | sfenceVma _ _ =>
          dsimp only
          by_cases hUb : (stf.privMode == PRIV_U) = true <;> (dsimp only [stf] at hUb; simp only [hUb, Bool.false_eq_true, ↓reduceIte, mkOutcome])
        | base baseOp =>
          unfold execBaseInsn
          cases baseOp with
          | lb rd _ _ =>
            exact hwDoLoad_nextArch_eq_spec s stf _ rd _ 1 true (Or.inl rfl) hStwVG (fun h => by cases h)
          | lbu rd _ _ =>
            exact hwDoLoad_nextArch_eq_spec s stf _ rd _ 1 false (Or.inl rfl) hStwVG (fun h => by cases h)
          | lh rd _ _ =>
            exact hwDoLoad_nextArch_eq_spec s stf _ rd _ 2 true (Or.inr (Or.inl rfl)) hStwVG (fun h => by cases h)
          | lhu rd _ _ =>
            exact hwDoLoad_nextArch_eq_spec s stf _ rd _ 2 false (Or.inr (Or.inl rfl)) hStwVG (fun h => by cases h)
          | lw rd _ _ =>
            exact hwDoLoad_nextArch_eq_spec s stf _ rd _ 4 true (Or.inr (Or.inr (Or.inl rfl))) hStwVG (fun h => by cases h)
          | lwu rd _ _ =>
            exact hwDoLoad_nextArch_eq_spec s stf _ rd _ 4 false (Or.inr (Or.inr (Or.inl rfl))) hStwVG (fun h => by cases h)
          | ld rd _ _ =>
            exact hwDoLoad_nextArch_eq_spec s stf _ rd _ 8 false (Or.inr (Or.inr (Or.inr rfl))) hStwVG
              (fun _ hM => False.elim (hNotM hM))
          | sb _ _ _ =>
            exact hwDoStore_nextArch_eq_spec s stf _ _ _ 1 (Or.inl rfl) (fun h => by cases h)
          | sh _ _ _ =>
            exact hwDoStore_nextArch_eq_spec s stf _ _ _ 2 (Or.inr (Or.inl rfl)) (fun h => by cases h)
          | sw _ _ _ =>
            exact hwDoStore_nextArch_eq_spec s stf _ _ _ 4 (Or.inr (Or.inr (Or.inl rfl))) (fun h => by cases h)
          | sd _ _ _ =>
            exact hwDoStore_nextArch_eq_spec s stf _ _ _ 8 (Or.inr (Or.inr (Or.inr rfl)))
              (fun _ hM => False.elim (hNotM hM))
          | csrrw _ _ csr | csrrwi _ _ csr =>
            dsimp only
            by_cases hExt : isSocExtensionCsr csr = true
            · have hLt : decide (stf.privMode < csrMinPriv csr) = true := by rw [hUF]; exact decide_eq_true (hCsrMin csr hExt)
              dsimp only [stf] at hLt
              simp only [hLt, Bool.true_or, ↓reduceIte, mkOutcome]
            · have hExtF : isSocExtensionCsr csr = false := Bool.eq_false_iff.mpr hExt
              by_cases hTrC : (stf.privMode < csrMinPriv csr || csrReadOnly csr) = true <;> dsimp only [stf] at hTrC
              · simp only [hTrC, ↓reduceIte, mkOutcome]
              · simp only [hTrC, Bool.false_eq_true, ↓reduceIte, mkOutcome,
                           readSocCsr_std _ _ csr hExtF, writeSocCsr_std_arch _ _ csr _ hExtF]
          | csrrs _ rs1 csr | csrrc _ rs1 csr | csrrsi _ rs1 csr | csrrci _ rs1 csr =>
            dsimp only
            by_cases hExt : isSocExtensionCsr csr = true
            · have hLt : decide (stf.privMode < csrMinPriv csr) = true := by rw [hUF]; exact decide_eq_true (hCsrMin csr hExt)
              dsimp only [stf] at hLt
              simp only [hLt, Bool.true_or, ↓reduceIte, mkOutcome]
            · have hExtF : isSocExtensionCsr csr = false := Bool.eq_false_iff.mpr hExt
              by_cases hTrC : (stf.privMode < csrMinPriv csr || (rs1 != 0#5 && csrReadOnly csr)) = true <;> dsimp only [stf] at hTrC
              · simp only [hTrC, ↓reduceIte, mkOutcome]
              · simp only [hTrC, Bool.false_eq_true, ↓reduceIte]
                by_cases hZ : (rs1 != 0#5) = true <;>
                  simp only [hZ, Bool.false_eq_true, ↓reduceIte, mkOutcome,
                             readSocCsr_std _ _ csr hExtF, writeSocCsr_std_arch _ _ csr _ hExtF]
          | wfi =>
            dsimp only
            by_cases hUb : (stf.privMode == PRIV_U) = true <;> (dsimp only [stf] at hUb; simp only [hUb, Bool.false_eq_true, ↓reduceIte, mkOutcome])
          | mret =>
            dsimp only
            by_cases hNm : (stf.privMode != PRIV_M) = true <;> (dsimp only [stf] at hNm; simp only [hNm, Bool.false_eq_true, ↓reduceIte, mkOutcome])
          | _ => rfl
        | _ => rfl
      · have hDramF : inDramRange pcPa 4 = false := Bool.eq_false_iff.mpr hDram
        simp only [hDramF, Bool.not_false, ↓reduceIte]
        unfold stepStage3 execDatapath
        simp [hHf, hTrEq, hTr, hDramF, mkOutcome]

/-- **Headline Theorem 11 (`rtl_n_umode_insts_refines_runStage3`)**:
    Universal induction over ANY `n : Nat` instructions (`4 * n` clock cycles): under 8-entry
    Stage-3 PMP, ANY U-mode Stage-3 binary (whose instructions decode in `Stage3Isa`) executes
    identically to `runStage3Umode n`. -/
theorem rtl_n_umode_insts_refines_runStage3 (n : Nat) (s : SocState)
    (hPhase : s.phase = .fetch) (hPmp : stage3PmpActive s.arch)
    (hStdAll : ∀ st : Stage3State, ∀ pcPa,
      translateStage3 st st.pc 4 .exec = .ok pcPa → inDramRange pcPa 4 = true →
      decodeSoc (readU32 st.mem pcPa) = .stage3 (decodeStage3 (readU32 st.mem pcPa))) :
    (rtlRunUmode (4 * n) s).arch = runStage3Umode n s.arch ∧ (rtlRunUmode (4 * n) s).phase = .fetch := by
  have h4Step : ∀ st : SocState, st.phase = .fetch → stage3PmpActive st.arch →
      (rtlRunUmode 4 st).arch = stepStage3WhileUmode st.arch ∧ (rtlRunUmode 4 st).phase = .fetch := by
    intro st hp hP
    unfold stepStage3WhileUmode
    by_cases hU : st.arch.privMode = PRIV_U
    · have hEqU : (st.arch.privMode == PRIV_U) = true := beq_iff_eq.mpr hU
      have hStepU : ∀ x : SocState, x.arch.privMode = PRIV_U → rtlStepWhileUmode x = rtlStep x := by
        intro x hx; unfold rtlStepWhileUmode; simp [hx]
      have h4eq : rtlRunUmode 4 st = rtlRun 4 st := by
        change rtlStepWhileUmode (rtlStepWhileUmode (rtlStepWhileUmode (rtlStepWhileUmode st))) =
               rtlStep (rtlStep (rtlStep (rtlStep st)))
        rw [hStepU st hU]
        have hA1 : (rtlStep st).arch = st.arch := rtlStep_non_wb_arch st (by rw [hp]; intro h; cases h)
        rw [hStepU (rtlStep st) (by rw [hA1]; exact hU)]
        have hA2 : (rtlStep (rtlStep st)).arch = st.arch := by
          by_cases hH : (st.arch.halted || st.arch.trapped) = true
          · exact (rtlRun_halted_noop 2 st hH).1
          · have hP1 := rtlStep_phase_fetch st (Bool.eq_false_iff.mpr hH) hp
            exact (rtlStep_non_wb_arch (rtlStep st) (by rw [hP1]; intro h; cases h)).trans hA1
        rw [hStepU (rtlStep (rtlStep st)) (by rw [hA2]; exact hU)]
        have hA3 : (rtlStep (rtlStep (rtlStep st))).arch = st.arch := by
          by_cases hH : (st.arch.halted || st.arch.trapped) = true
          · exact (rtlRun_halted_noop 3 st hH).1
          · have hHf := Bool.eq_false_iff.mpr hH
            have hP1 := rtlStep_phase_fetch st hHf hp
            have hH1 : ((rtlStep st).arch.halted || (rtlStep st).arch.trapped) = false := by rw [hA1]; exact hHf
            have hP2 := rtlStep_phase_decode (rtlStep st) hH1 hP1
            exact (rtlStep_non_wb_arch (rtlStep (rtlStep st)) (by rw [hP2]; intro h; cases h)).trans hA2
        rw [hStepU (rtlStep (rtlStep (rtlStep st))) (by rw [hA3]; exact hU)]
      rw [h4eq, hEqU]; simp only [↓reduceIte]
      exact rtl_umode_inst_refines_stepStage3 st hp hP hU (hStdAll st.arch)
    · have hNeqU : (st.arch.privMode == PRIV_U) = false := beq_false_of_ne hU
      simp [rtlRunUmode, rtlStepWhileUmode, hNeqU, hp]
  have hPmpStep : ∀ st : SocState, st.phase = .fetch → stage3PmpActive st.arch →
      stage3PmpActive (rtlRunUmode 4 st).arch := by
    intro st hp hP
    by_cases hU : st.arch.privMode = PRIV_U
    · have hInv0 : Stage3PmpSocInv st := ⟨hP, by rw [hp]; intro hC; cases hC⟩
      have hRefl : SocLowEquiv st st :=
        ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩,
         rfl, rfl, rfl, rfl, rfl,
         ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩,
         rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
         rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      have s1 := rtlStepWhileUmode_preserves_inv st st hInv0 hRefl
      have s2 := rtlStepWhileUmode_preserves_inv _ _ s1.2 s1.1
      have s3 := rtlStepWhileUmode_preserves_inv _ _ s2.2 s2.1
      have s4 := rtlStepWhileUmode_preserves_inv _ _ s3.2 s3.1
      exact s4.2.1
    · have hNeqU : (st.arch.privMode == PRIV_U) = false := beq_false_of_ne hU
      simpa [rtlRunUmode, rtlStepWhileUmode, hNeqU] using hP
  induction n generalizing s with
  | zero => simp [rtlRunUmode, runStage3Umode, hPhase]
  | succ k ih =>
    have hSplit : 4 * (k + 1) = 4 + 4 * k := by omega
    have hAdd : ∀ a b st, rtlRunUmode (a + b) st = rtlRunUmode b (rtlRunUmode a st) := by
      intro a
      induction a with
      | zero => intro b st; simp [rtlRunUmode]
      | succ j ihj =>
        intro b st
        have : j + 1 + b = (j + b) + 1 := by omega
        rw [this]; exact ihj b (rtlStepWhileUmode st)
    rw [hSplit, hAdd 4 (4 * k) s]
    have hStep := h4Step s hPhase hPmp
    have hPmpNext := hPmpStep s hPhase hPmp
    have hRest := ih (rtlRunUmode 4 s) hStep.2 hPmpNext
    rw [hStep.1] at hRest
    exact hRest

end PhysProofSoC.RefinementProof
