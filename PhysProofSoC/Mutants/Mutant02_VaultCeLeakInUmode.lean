import PhysProofSoC.RtlIr

/-!
# Mutant 02 — Omit `priv_mode == M` From Physical Vault `CE` Gate (MUST FAIL LEAN KERNEL)

Adversarial hardware bug: `vault_ce` checks only `in_vault & pmp_allow`, omitting `is_mmode`.
If PMP is ever misconfigured or bypassed in U-mode, Vault SRAM chip-enable asserts!
The Lean 4 kernel MUST reject `mutant02_vault_gate_blocks_non_mmode`!
-/

namespace PhysProofSoC.Mutants.Mutant02

open PhysProofSoC.RtlIr

def vaultGateMutant : RtlModule :=
  { pmpVaultGateModule with
      wires :=
        [ { target := "is_mmode", width := 1, rhs := .eq (.wire "priv_mode") (.const 2 3) }
        , { target := "in_vault", width := 1
          , rhs := .bitAnd (.uge (.wire "addr") (.const 64 0x80001000))
                           (.ule (.wire "addr") (.const 64 0x80001FFF)) }
        , { target := "vault_ce", width := 1
          , rhs := .bitAnd (.wire "in_vault") (.wire "pmp_allow") } -- BUG: missing is_mmode!
        , { target := "vault_we", width := 1, rhs := .bitAnd (.wire "vault_ce") (.wire "is_write") }
        , { target := "vault_rdata_bus", width := 64
          , rhs := .mux (.wire "vault_ce") (.wire "vault_raw_rdata") (.const 64 0) }
        , { target := "vault_zeroize_en", width := 1, rhs := .bitAnd (.wire "is_mmode") (.wire "zeroize_req") }
        ]
  }

/-- MUST FAIL: non-M-mode can drive `vault_ce = 1` when `is_mmode` is omitted. -/
theorem mutant02_vault_gate_blocks_non_mmode (env : String → BitVec 128)
    (hNonM : env "priv_mode" ≠ 3#128) :
    let out := evalWires env vaultGateMutant.wires
    out "vault_ce" = 0#128 ∧ out "vault_we" = 0#128 ∧
    out "vault_rdata_bus" = 0#128 ∧ out "vault_zeroize_en" = 0#128 := by
  have hNeq : (env "priv_mode" == 3#128) = false := beq_false_of_ne hNonM
  simp [vaultGateMutant, evalWires, evalExpr, widthMask, hNeq]

end PhysProofSoC.Mutants.Mutant02
