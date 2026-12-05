/-!
# PhysProofSoC.LandauerTile — Verified Hardware Bit-Erasure & Switching Telemetry

Implements exact hardware popcount-based thermodynamic & dynamic-switching counters:
- `bitErasures old new` (`popcount(old &&& ~~~new)`): exact count of irreversible `1 → 0`
  bit erasures in a 64-bit flip-flop bank (hardware witness for Landauer's principle
  $E \ge N_{\text{erase}} k_B T \ln 2$, mirroring `PhysProof.Foundations.InformationThermodynamics`).
- `bitToggles old new` (`popcount(old ^^^ new)`): exact Hamming transitions (CMOS dynamic
  switching proxy $E_{\text{dyn}} \propto C V^2 \alpha$).

Strict kernel bar: **0 `sorryAx`**, **0 `Lean.ofReduceBool`**, **0 custom axioms**
(`⊆ [propext, Classical.choice, Quot.sound]`).
-/

namespace PhysProofSoC.LandauerTile

/-- Structurally recursive hardware bit-population count over indices `0 .. k-1` of `x`. -/
def popcountPrefix (k : Nat) (x : BitVec 64) : Nat :=
  match k with
  | 0 => 0
  | j + 1 => popcountPrefix j x + (if x.getLsbD j then 1 else 0)

/-- Exact 64-bit Hamming weight (`popcount64 x ∈ [0, 64]`). -/
def popcount64 (x : BitVec 64) : Nat :=
  popcountPrefix 64 x

/-- Exact irreversible `1 → 0` bit erasures when a 64-bit register transitions `old ↦ new`. -/
def bitErasures (old new : BitVec 64) : Nat :=
  popcount64 (old &&& ~~~new)

/-- Exact Hamming bit toggles (`0 ↔ 1`) when a 64-bit register transitions `old ↦ new`. -/
def bitToggles (old new : BitVec 64) : Nat :=
  popcount64 (old ^^^ new)

/-! ### Pure Kernel Thermodynamic & Switching Bounds -/

theorem popcountPrefix_le (k : Nat) (x : BitVec 64) :
    popcountPrefix k x ≤ k := by
  induction k with
  | zero => exact Nat.le_refl 0
  | succ j ih =>
    unfold popcountPrefix
    cases x.getLsbD j <;> simp <;> omega

theorem popcount64_le_64 (x : BitVec 64) : popcount64 x ≤ 64 :=
  popcountPrefix_le 64 x

theorem popcountPrefix_zero (k : Nat) : popcountPrefix k 0#64 = 0 := by
  induction k with
  | zero => rfl
  | succ j ih =>
    simp [popcountPrefix, ih]

theorem popcount64_zero : popcount64 0#64 = 0 :=
  popcountPrefix_zero 64

private theorem popcountPrefix_mono (k : Nat) (a b : BitVec 64)
    (hle : ∀ i < k, a.getLsbD i = true → b.getLsbD i = true) :
    popcountPrefix k a ≤ popcountPrefix k b := by
  induction k with
  | zero => exact Nat.le_refl 0
  | succ j ih =>
    unfold popcountPrefix
    have ih' := ih (fun i hi => hle i (Nat.lt_succ_of_lt hi))
    cases ha : a.getLsbD j
    · cases hb : b.getLsbD j <;> simp <;> omega
    · have hb : b.getLsbD j = true := hle j (Nat.lt_succ_self j) ha
      simp [hb]
      omega

/-- **Landauer vs. CMOS Switching Bound (`bitErasures_le_bitToggles`)**:
    Irreversible bit erasures are always bounded above by total Hamming bit toggles
    (which are in turn bounded by register width `64`). -/
theorem bitErasures_le_bitToggles (old new : BitVec 64) :
    bitErasures old new ≤ bitToggles old new := by
  unfold bitErasures bitToggles popcount64
  apply popcountPrefix_mono
  intro i hi h
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_xor, hi,
             decide_true, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true'] at h ⊢
  simp [h.1, h.2]

theorem bitToggles_le_64 (old new : BitVec 64) :
    bitToggles old new ≤ 64 :=
  popcount64_le_64 _

theorem bitErasures_le_64 (old new : BitVec 64) :
    bitErasures old new ≤ 64 :=
  Nat.le_trans (bitErasures_le_bitToggles old new) (bitToggles_le_64 old new)

/-- **Zero-Erasure Idle Invariant (`bitErasures_self`)**:
    Preserving a register value erases strictly `0` bits (zero Landauer dissipation floor). -/
theorem bitErasures_self (x : BitVec 64) : bitErasures x x = 0 := by
  unfold bitErasures
  have h : x &&& ~~~x = 0#64 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [hi]
  rw [h, popcount64_zero]

theorem bitToggles_self (x : BitVec 64) : bitToggles x x = 0 := by
  unfold bitToggles
  rw [BitVec.xor_self, popcount64_zero]

/-- **Exact Hardware Zeroization Accounting (`bitErasures_zeroize_exact`)**:
    Clearing a 64-bit secret slot to `0#64` erases its exact Hamming weight `popcount64 secret`. -/
theorem bitErasures_zeroize_exact (secret : BitVec 64) :
    bitErasures secret 0#64 = popcount64 secret := by
  unfold bitErasures
  have h : secret &&& ~~~0#64 = secret := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true,
               BitVec.getLsbD_zero, Bool.not_false, Bool.and_true]
  rw [h]

theorem bitToggles_symm (a b : BitVec 64) :
    bitToggles a b = bitToggles b a := by
  unfold bitToggles
  rw [BitVec.xor_comm]

end PhysProofSoC.LandauerTile
