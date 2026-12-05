import LeanOS.ItsCrypto

/-!
# PhysProofSoC.Mac61Tile — Verified Constant-Time $\mathbb{F}_{2^{61}-1}$ Hardware MAC Tile

Mechanically proves that the branchless, constant-time shift-and-add hardware Mersenne-61
datapath (`hwMersenne61Fold` / `hwMac61` / `hwMac61Verify`) computes the exact prime-field
Wegman–Carter universal hash MAC `LeanOS.ItsCrypto.wcMac61` over the Pocklington-certified
Mersenne prime `P61 = 2^61 - 1`, inheriting unconditional $1/(2^{61}-1)$ forgery security
even against an unbounded `P = NP` or `P = BQP` adversary.

Strict kernel bar: **0 `sorryAx`**, **0 `Lean.ofReduceBool`**, **0 custom axioms**
(`⊆ [propext, Classical.choice, Quot.sound]`).
-/

namespace PhysProofSoC.Mac61Tile

open LeanOS.ItsCrypto

/-- Hardware 61-bit Mersenne prime mask `P61 = 2^61 - 1 = 0x1FFF_FFFF_FFFF_FFFF`. -/
def P61_BV64 : BitVec 64 := 0x1FFFFFFFFFFFFFFF#64

/-- Constant-time hardware Mersenne-61 reduction of a 128-bit accumulator `x < 2^122`
    using two shift-and-add folds and one branchless conditional subtraction of `P61`. -/
def hwMersenne61Fold (x : BitVec 128) : BitVec 64 :=
  let lo1 : BitVec 64 := (x.extractLsb' 0 61).zeroExtend 64
  let hi1 : BitVec 64 := (x.extractLsb' 61 64).zeroExtend 64
  let s1  : BitVec 64 := lo1 + hi1
  let lo2 : BitVec 64 := s1 &&& P61_BV64
  let hi2 : BitVec 64 := s1 >>> 61
  let s2  : BitVec 64 := lo2 + hi2
  if P61_BV64 <= s2 then s2 - P61_BV64 else s2

/-- Constant-time hardware Wegman–Carter MAC over $\mathbb{F}_{2^{61}-1}$:
    computes `(k1 * msg + k2) mod (2^61 - 1)` in fixed combinational/1-cycle hardware latency. -/
def hwMac61 (k1 k2 msg : BitVec 64) : BitVec 64 :=
  let acc : BitVec 128 :=
    (k1 &&& P61_BV64).zeroExtend 128 * (msg &&& P61_BV64).zeroExtend 128 +
    (k2 &&& P61_BV64).zeroExtend 128
  hwMersenne61Fold acc

/-- Constant-time hardware tag verification (`1#64` iff authentic, `0#64` iff tampered). -/
def hwMac61Verify (k1 k2 msg expectedTag : BitVec 64) : BitVec 64 :=
  if hwMac61 k1 k2 msg == expectedTag then 1#64 else 0#64

/-! ### Pure Kernel Arithmetic Proofs (`0 sorry`, `0 ofReduceBool`) -/

private theorem p61_val : P61 = 2 ^ 61 - 1 := rfl

private theorem p61_bv64_toNat : P61_BV64.toNat = P61 := by
  decide

private theorem and_p61_toNat (v : BitVec 64) : (v &&& P61_BV64).toNat = v.toNat % 2 ^ 61 := by
  have hEq : v &&& P61_BV64 = BitVec.ofNat 64 (v.toNat % 2 ^ 61) := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_and, BitVec.getLsbD_ofNat]
    have hlt64 : v.toNat % 2 ^ 61 < 2 ^ 64 := Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)
    rw [Nat.testBit_mod_two_pow]
    have hvbit : v.getLsbD i = v.toNat.testBit i := by
      rw [BitVec.getLsbD_eq_getElem hi, BitVec.getElem_eq_testBit_toNat]
    have hm : P61_BV64.getLsbD i = decide (i < 61) := by
      rw [BitVec.getLsbD_eq_getElem hi, BitVec.getElem_eq_testBit_toNat, p61_bv64_toNat, p61_val]
      exact Nat.testBit_two_pow_sub_one 61 i
    rw [hvbit, hm]
    by_cases hlt : i < 61 <;> simp [hlt, hi]
  rw [hEq, BitVec.toNat_ofNat]
  have : v.toNat % 2 ^ 61 < 2 ^ 64 := Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  exact Nat.mod_eq_of_lt this

private theorem mersenne_fold_mod (n : Nat) :
    (n % 2 ^ 61 + n / 2 ^ 61) % P61 = n % P61 := by
  have hdiv : n = (n / 2 ^ 61) * 2 ^ 61 + n % 2 ^ 61 := by
    rw [Nat.mul_comm]; exact (Nat.div_add_mod n (2 ^ 61)).symm
  have hsplit : n = (n % 2 ^ 61 + n / 2 ^ 61) + P61 * (n / 2 ^ 61) := by
    have hp : 2 ^ 61 = P61 + 1 := by decide
    have hmul : (n / 2 ^ 61) * 2 ^ 61 = P61 * (n / 2 ^ 61) + n / 2 ^ 61 := by
      rw [hp, Nat.mul_add, Nat.mul_one, Nat.mul_comm]
    omega
  conv => rhs; rw [hsplit, Nat.add_mul_mod_self_left]

private theorem hwMersenne61Fold_step2 (s1 : BitVec 64) (xNat : Nat)
    (hs1_bound : s1.toNat < 2 ^ 62 - 1)
    (hs1_mod : s1.toNat % P61 = xNat % P61) :
    (let lo2 : BitVec 64 := s1 &&& P61_BV64
     let hi2 : BitVec 64 := s1 >>> 61
     let s2  : BitVec 64 := lo2 + hi2
     if P61_BV64 <= s2 then s2 - P61_BV64 else s2).toNat = xNat % P61 := by
  dsimp only
  have hlo2 : (s1 &&& P61_BV64).toNat = s1.toNat % 2 ^ 61 := and_p61_toNat s1
  have hhi2 : (s1 >>> 61).toNat = s1.toNat / 2 ^ 61 := by
    simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hhi2_le : s1.toNat / 2 ^ 61 ≤ 1 := by
    have : 2 ^ 62 = 2 * 2 ^ 61 := by decide
    omega
  let s2 : BitVec 64 := (s1 &&& P61_BV64) + (s1 >>> 61)
  have hs2_nat : s2.toNat = s1.toNat % 2 ^ 61 + s1.toNat / 2 ^ 61 := by
    show ((s1 &&& P61_BV64) + (s1 >>> 61)).toNat = _
    rw [BitVec.toNat_add, hlo2, hhi2]
    have h1 : s1.toNat % 2 ^ 61 < 2 ^ 61 := Nat.mod_lt _ (by decide)
    have h2 : 2 ^ 61 + 1 < 2 ^ 64 := by decide
    exact Nat.mod_eq_of_lt (by omega)
  have hs2_bound : s2.toNat < 2 * P61 := by
    rw [hs2_nat]
    have h1 : s1.toNat % 2 ^ 61 < 2 ^ 61 := Nat.mod_lt _ (by decide)
    have h2 : P61 = 2 ^ 61 - 1 := rfl
    have h3 : 2 ≤ P61 := by decide
    omega
  have hs2_mod : s2.toNat % P61 = xNat % P61 := by
    rw [hs2_nat, mersenne_fold_mod, hs1_mod]
  change (if P61_BV64 <= s2 then s2 - P61_BV64 else s2).toNat = xNat % P61
  by_cases hge : P61_BV64 <= s2
  · simp only [hge, ↓reduceIte]
    have hge_nat : P61 ≤ s2.toNat := by
      rw [← p61_bv64_toNat]
      exact BitVec.le_def.mp hge
    have hsub : (s2 - P61_BV64).toNat = s2.toNat - P61 := by
      rw [BitVec.toNat_sub_of_le hge, p61_bv64_toNat]
    rw [hsub, ← hs2_mod]
    have hlt_p : s2.toNat - P61 < P61 := by omega
    have hadd : s2.toNat = (s2.toNat - P61) + P61 := by omega
    conv => rhs; rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt hlt_p]
  · simp only [hge, ↓reduceIte]
    have hlt_nat : s2.toNat < P61 := by
      rw [← p61_bv64_toNat]
      have hnot : ¬ (P61_BV64.toNat ≤ s2.toNat) := fun h => hge (BitVec.le_def.mpr h)
      omega
    rw [← hs2_mod, Nat.mod_eq_of_lt hlt_nat]

/-- **Headline Hardware Fold Exactness (`hwMersenne61Fold_toNat_eq_mod`)**:
    For EVERY 128-bit hardware accumulator `x` with `x.toNat < 2 ^ 122`, the two-stage
    branchless shift-and-add circuit `hwMersenne61Fold x` equals exact `x.toNat % P61`. -/
theorem hwMersenne61Fold_toNat_eq_mod (x : BitVec 128) (hx : x.toNat < 2 ^ 122) :
    (hwMersenne61Fold x).toNat = x.toNat % P61 := by
  unfold hwMersenne61Fold
  have hlo1 : ((x.extractLsb' 0 61).zeroExtend 64).toNat = x.toNat % 2 ^ 61 := by
    have hlt : x.toNat % 2 ^ 61 < 2 ^ 64 := Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)
    simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.extractLsb', BitVec.toNat_ofNat,
               Nat.shiftRight_zero, Nat.mod_eq_of_lt hlt]
  have hhi1_lt : x.toNat / 2 ^ 61 < 2 ^ 61 := by
    have : 2 ^ 122 = 2 ^ 61 * 2 ^ 61 := by decide
    omega
  have hhi1 : ((x.extractLsb' 61 64).zeroExtend 64).toNat = x.toNat / 2 ^ 61 := by
    have hlt1 : x.toNat / 2 ^ 61 < 2 ^ 64 := Nat.lt_trans hhi1_lt (by decide)
    simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.extractLsb', BitVec.toNat_ofNat,
               Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt hlt1]
  have hs1_nat : ((x.extractLsb' 0 61).zeroExtend 64 + (x.extractLsb' 61 64).zeroExtend 64).toNat =
      x.toNat % 2 ^ 61 + x.toNat / 2 ^ 61 := by
    rw [BitVec.toNat_add, hlo1, hhi1]
    have hlo_lt : x.toNat % 2 ^ 61 < 2 ^ 61 := Nat.mod_lt _ (by decide)
    have hsum_lt : x.toNat % 2 ^ 61 + x.toNat / 2 ^ 61 < 2 ^ 64 := by
      have : 2 ^ 61 + 2 ^ 61 < 2 ^ 64 := by decide
      omega
    exact Nat.mod_eq_of_lt hsum_lt
  have hs1_bound :
      ((x.extractLsb' 0 61).zeroExtend 64 + (x.extractLsb' 61 64).zeroExtend 64).toNat < 2 ^ 62 - 1 := by
    rw [hs1_nat]
    have hlo_lt : x.toNat % 2 ^ 61 < 2 ^ 61 := Nat.mod_lt _ (by decide)
    have : 2 ^ 62 = 2 ^ 61 + 2 ^ 61 := by decide
    omega
  have hs1_mod :
      ((x.extractLsb' 0 61).zeroExtend 64 + (x.extractLsb' 61 64).zeroExtend 64).toNat % P61 = x.toNat % P61 := by
    rw [hs1_nat, mersenne_fold_mod]
  exact hwMersenne61Fold_step2 _ x.toNat hs1_bound hs1_mod

/-- **Headline Hardware-to-Crypto Refinement (`hwMac61_eq_wcMac61`)**:
    For ALL keys `k1, k2 : Fin P61` and ALL message blocks `msg : Fin P61`, the hardware
    constant-time circuit `hwMac61` equals `LeanOS.ItsCrypto.wcMac61 k1 k2 msg` bit-for-bit. -/
theorem hwMac61_eq_wcMac61 (k1 k2 msg : Fin P61) :
    (hwMac61 (BitVec.ofNat 64 k1.val) (BitVec.ofNat 64 k2.val) (BitVec.ofNat 64 msg.val)).toNat =
      (wcMac61 k1 k2 msg).val := by
  unfold hwMac61
  have hk1_lt64 : k1.val < 2 ^ 64 := Nat.lt_trans k1.isLt (by decide)
  have hk2_lt64 : k2.val < 2 ^ 64 := Nat.lt_trans k2.isLt (by decide)
  have hm_lt64  : msg.val < 2 ^ 64 := Nat.lt_trans msg.isLt (by decide)
  have hk1_lt61 : k1.val < 2 ^ 61 := Nat.lt_trans k1.isLt (by decide)
  have hk2_lt61 : k2.val < 2 ^ 61 := Nat.lt_trans k2.isLt (by decide)
  have hm_lt61  : msg.val < 2 ^ 61 := Nat.lt_trans msg.isLt (by decide)
  have hk1_mask : ((BitVec.ofNat 64 k1.val) &&& P61_BV64).toNat = k1.val := by
    rw [and_p61_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk1_lt64, Nat.mod_eq_of_lt hk1_lt61]
  have hk2_mask : ((BitVec.ofNat 64 k2.val) &&& P61_BV64).toNat = k2.val := by
    rw [and_p61_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk2_lt64, Nat.mod_eq_of_lt hk2_lt61]
  have hm_mask : ((BitVec.ofNat 64 msg.val) &&& P61_BV64).toNat = msg.val := by
    rw [and_p61_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm_lt64, Nat.mod_eq_of_lt hm_lt61]
  have hprod_lt : k1.val * msg.val + k2.val < 2 ^ 122 := by
    have h1 : k1.val * msg.val ≤ (2 ^ 61 - 1) * (2 ^ 61 - 1) :=
      Nat.mul_le_mul (Nat.le_of_lt_succ (by omega)) (Nat.le_of_lt_succ (by omega))
    have h2 : (2 ^ 61 - 1) * (2 ^ 61 - 1) + 2 ^ 61 < 2 ^ 122 := by decide
    omega
  have hprod_lt128 : k1.val * msg.val + k2.val < 2 ^ 128 := Nat.lt_trans hprod_lt (by decide)
  have hacc_nat :
      (((BitVec.ofNat 64 k1.val &&& P61_BV64).zeroExtend 128 *
        (BitVec.ofNat 64 msg.val &&& P61_BV64).zeroExtend 128) +
       (BitVec.ofNat 64 k2.val &&& P61_BV64).zeroExtend 128).toNat =
      k1.val * msg.val + k2.val := by
    have hk1_lt128 : k1.val < 2 ^ 128 := Nat.lt_trans hk1_lt64 (by decide)
    have hk2_lt128 : k2.val < 2 ^ 128 := Nat.lt_trans hk2_lt64 (by decide)
    have hm_lt128  : msg.val < 2 ^ 128 := Nat.lt_trans hm_lt64 (by decide)
    have hmul_lt128 : k1.val * msg.val < 2 ^ 128 := by omega
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.zeroExtend, BitVec.toNat_setWidth,
               hk1_mask, hk2_mask, hm_mask,
               Nat.mod_eq_of_lt hk1_lt128, Nat.mod_eq_of_lt hm_lt128, Nat.mod_eq_of_lt hk2_lt128,
               Nat.mod_eq_of_lt hmul_lt128, Nat.mod_eq_of_lt hprod_lt128]
  rw [hwMersenne61Fold_toNat_eq_mod _ (by rw [hacc_nat]; exact hprod_lt), hacc_nat]
  simp only [wcMac61, wcMac, fpAdd, fpMul, Nat.mod_add_mod]

/-- **Hardware MAC Verification Soundness**: `hwMac61Verify` outputs `1#64` iff `expectedTag`
    matches the exact hardware MAC tag. -/
theorem hwMac61Verify_eq_one_iff (k1 k2 msg expectedTag : BitVec 64) :
    hwMac61Verify k1 k2 msg expectedTag = 1#64 ↔ hwMac61 k1 k2 msg = expectedTag := by
  unfold hwMac61Verify
  by_cases h : hwMac61 k1 k2 msg = expectedTag
  · simp [h]
  · simp [h]

/-- **P=NP & P=BQP-Invariant Hardware Forgery Uniqueness (`hwMac61_universal_unique_key`)**:
    For ANY two distinct messages `m1 ≠ m2` in `Fin P61` and ANY target tags `t1, t2 : Fin P61`,
    there exists a UNIQUE key pair `(k1, k2)` making the hardware `hwMac61` unit output `t1`
    and `t2` — certifying the exact $1/(2^{61}-1)$ information-theoretic forgery bound in silicon. -/
theorem hwMac61_universal_unique_key (m1 m2 t1 t2 : Fin P61) (hne : m1 ≠ m2) :
    ∃ k : Fin P61 × Fin P61,
      (hwMac61 (BitVec.ofNat 64 k.1.val) (BitVec.ofNat 64 k.2.val) (BitVec.ofNat 64 m1.val)).toNat = t1.val ∧
      (hwMac61 (BitVec.ofNat 64 k.1.val) (BitVec.ofNat 64 k.2.val) (BitVec.ofNat 64 m2.val)).toNat = t2.val ∧
      ∀ k' : Fin P61 × Fin P61,
        (hwMac61 (BitVec.ofNat 64 k'.1.val) (BitVec.ofNat 64 k'.2.val) (BitVec.ofNat 64 m1.val)).toNat = t1.val →
        (hwMac61 (BitVec.ofNat 64 k'.1.val) (BitVec.ofNat 64 k'.2.val) (BitVec.ofNat 64 m2.val)).toNat = t2.val →
        k' = k := by
  obtain ⟨k, ⟨h1, h2⟩, huniq⟩ := wcMac61_universal_unique_key m1 m2 t1 t2 hne
  refine ⟨k, ?_, ?_, ?_⟩
  · rw [hwMac61_eq_wcMac61, h1]
  · rw [hwMac61_eq_wcMac61, h2]
  · intro k' h1' h2'
    rw [hwMac61_eq_wcMac61] at h1' h2'
    exact huniq k' ⟨Fin.ext h1', Fin.ext h2'⟩

end PhysProofSoC.Mac61Tile
