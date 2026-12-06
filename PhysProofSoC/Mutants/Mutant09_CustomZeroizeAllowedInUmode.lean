import PhysProofSoC.RtlIr

/-!
# Mutant 09 — Allow `custom-0` `pp.zeroize` in U/S-Mode (MUST FAIL LEAN KERNEL)

Adversarial hardware bug: `pp_custom0_dec_mutant` wires `zeroize_en = is_pp_zeroize` directly,
omitting the `is_mmode` privilege gate so untrusted U/S-mode software can trigger Secret Vault
SRAM zeroize.
The Lean 4 kernel MUST reject `mutant09_custom0_zeroize_traps_non_mmode`!
-/

namespace PhysProofSoC.Mutants.Mutant09

open PhysProofSoC.RtlIr

def custom0DecoderMutant : RtlModule :=
  { custom0DecoderModule with
      wires :=
        [ { target := "opcode", width := 7, rhs := .bitAnd (.wire "insn") (.const 32 0x7F) }
        , { target := "funct3", width := 3, rhs := .bitAnd (.shr (.wire "insn") 12) (.const 32 0x7) }
        , { target := "rs2",    width := 5, rhs := .bitAnd (.shr (.wire "insn") 20) (.const 32 0x1F) }
        , { target := "fmt",    width := 2, rhs := .bitAnd (.shr (.wire "insn") 25) (.const 32 0x3) }
        , { target := "funct7", width := 7, rhs := .bitAnd (.shr (.wire "insn") 25) (.const 32 0x7F) }
        , { target := "is_custom0", width := 1, rhs := .eq (.wire "opcode") (.const 7 0x0B) }
        , { target := "is_mmode",   width := 1, rhs := .eq (.wire "priv_mode") (.const 2 3) }
        , { target := "mac61_en",   width := 1
          , rhs := .bitAnd (.wire "is_custom0")
                           (.bitAnd (.eq (.wire "funct3") (.const 3 0))
                                    (.eq (.wire "fmt") (.const 2 0))) }
        , { target := "is_pp_zeroize", width := 1
          , rhs := .bitAnd (.wire "is_custom0")
                           (.bitAnd (.eq (.wire "funct3") (.const 3 1))
                                    (.bitAnd (.eq (.wire "funct7") (.const 7 0))
                                             (.eq (.wire "rs2") (.const 5 0)))) }
        , { target := "zeroize_en", width := 1
          , rhs := .wire "is_pp_zeroize" } -- BUG: missing is_mmode gate!
        , { target := "illegal_custom0", width := 1
          , rhs := .bitAnd (.wire "is_custom0")
                           (.bitAnd (.eq (.wire "mac61_en") (.const 1 0))
                                    (.eq (.wire "zeroize_en") (.const 1 0))) }
        ]
  }

/-- MUST FAIL: U/S-mode executing `pp.zeroize` drives `zeroize_en = 1` when `is_mmode` is omitted. -/
theorem mutant09_custom0_zeroize_traps_non_mmode (env : String → BitVec 128)
    (hNonM : env "priv_mode" ≠ 3#128) :
    let out := evalWires env custom0DecoderMutant.wires
    out "zeroize_en" = 0#128 := by
  have hNeq : (env "priv_mode" == 3#128) = false := beq_false_of_ne hNonM
  simp [custom0DecoderMutant, evalWires, evalExpr, widthMask, hNeq, BitVec.and_assoc, BitVec.and_self]

end PhysProofSoC.Mutants.Mutant09
