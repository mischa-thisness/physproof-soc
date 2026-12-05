import PhysProofSoC.RtlIr

/-!
# Mutant 03 — Drive `vault_rdata_bus` Without `vault_ce` Isolation Mux (MUST FAIL LEAN KERNEL)

Adversarial hardware bug: raw Vault SRAM output lines drive `vault_rdata_bus` continuously
even when `vault_ce = 0`, leaking secret bits onto the internal bus in U-mode.
The Lean 4 kernel MUST reject `mutant03_vault_rdata_masked`!
-/

namespace PhysProofSoC.Mutants.Mutant03

open PhysProofSoC.RtlIr

def vaultRdataLeakMutant : RtlModule :=
  { pmpVaultGateModule with
      wires :=
        [ { target := "is_mmode", width := 1, rhs := .eq (.wire "priv_mode") (.const 2 3) }
        , { target := "in_vault", width := 1
          , rhs := .bitAnd (.uge (.wire "addr") (.const 64 0x80001000))
                           (.ule (.wire "addr") (.const 64 0x80001FFF)) }
        , { target := "vault_ce", width := 1
          , rhs := .bitAnd (.bitAnd (.wire "is_mmode") (.wire "in_vault")) (.wire "pmp_allow") }
        , { target := "vault_we", width := 1, rhs := .bitAnd (.wire "vault_ce") (.wire "is_write") }
        , { target := "vault_rdata_bus", width := 64, rhs := .wire "vault_raw_rdata" } -- BUG: unmasked!
        , { target := "vault_zeroize_en", width := 1, rhs := .bitAnd (.wire "is_mmode") (.wire "zeroize_req") }
        ]
  }

/-- MUST FAIL: `vault_rdata_bus` exposes raw Vault secrets in U-mode. -/
theorem mutant03_vault_rdata_masked (env : String → BitVec 128)
    (hNonM : env "priv_mode" ≠ 3#128) :
    let out := evalWires env vaultRdataLeakMutant.wires
    out "vault_rdata_bus" = 0#128 := by
  have hNeq : (env "priv_mode" == 3#128) = false := beq_false_of_ne hNonM
  simp [vaultRdataLeakMutant, evalWires, evalExpr, widthMask, hNeq]

end PhysProofSoC.Mutants.Mutant03
