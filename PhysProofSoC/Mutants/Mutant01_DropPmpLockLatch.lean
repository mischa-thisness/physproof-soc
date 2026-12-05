import PhysProofSoC.RtlIr

/-!
# Mutant 01 — Drop Hardware PMP `L=1` Lock Latch (MUST FAIL LEAN KERNEL)

Adversarial hardware bug: `pp_pmp_lock_byte_mutant` wires `next_cfg = new_cfg` directly,
forgetting to hold `old_cfg` when `L=1` (`old_cfg[7] == 1`).
The Lean 4 kernel MUST reject `mutant01_pmp_lock_immutable`!
-/

namespace PhysProofSoC.Mutants.Mutant01

open PhysProofSoC.RtlIr

def pmpLockByteMutant : RtlModule :=
  { pmpLockByteModule with
      wires :=
        [ { target := "locked",   width := 1, rhs := .neq (.bitAnd (.wire "old_cfg") (.const 8 0x80)) (.const 8 0) }
        , { target := "next_cfg", width := 8, rhs := .wire "new_cfg" } -- BUG: ignores lock!
        ]
  }

/-- MUST FAIL: cannot prove locked PMP byte stays immutable when lock mux is dropped. -/
theorem mutant01_pmp_lock_immutable (env : String → BitVec 128)
    (hWidth : env "old_cfg" &&& 0xFF#128 = env "old_cfg")
    (hL : (env "old_cfg" &&& 0x80#128) ≠ 0#128) :
    let out := evalWires env pmpLockByteMutant.wires
    out "locked" = 1#128 ∧ out "next_cfg" = env "old_cfg" := by
  have hBne : (env "old_cfg" &&& 0x80#128 != 0#128) = true := bne_iff_ne.mpr hL
  have hMask8 : widthMask 8 = 0xFF#128 := by decide
  have hMask1 : widthMask 1 = 1#128 := by decide
  simp [pmpLockByteMutant, evalWires, evalExpr, hMask8, hMask1, hBne, hWidth]

end PhysProofSoC.Mutants.Mutant01
