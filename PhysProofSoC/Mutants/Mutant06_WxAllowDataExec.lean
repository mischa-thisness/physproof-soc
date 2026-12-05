import PhysProofSoC.SocCore

/-!
# Mutant 06 — Break Hardware W^X by Allowing U-Mode Exec from U-Data (MUST FAIL LEAN KERNEL)

Adversarial hardware bug: fetch stage accepts `PMP_R` instead of `PMP_X`, letting untrusted
U-mode execute shellcode directly out of the writable U-Data sandbox (`0x8000_3000..0x8000_3FFF`).
The Lean 4 kernel MUST reject `mutant06_wx_enforced`!
-/

namespace PhysProofSoC.Mutants.Mutant06

open LeanOS.Rv64
open PhysProofSoC.SocCore

def mutantFetchAllowed (st : SecureState) : Bool :=
  pmpAllowRange st st.pc 4 PMP_R && inDramRange st.pc 4 -- BUG: checks R instead of X!

/-- MUST FAIL: under Stage-1 PMP, U-mode fetch at `0x8000_3000` (U-Data) must be denied. -/
theorem mutant06_wx_enforced :
    let st : SecureState :=
      { pc := UDATA_BASE, privMode := PRIV_U
      , pmpcfg0 := STAGE1_PMPCFG0, pmpaddr0 := STAGE1_PMPADDR0
      , pmpaddr1 := STAGE1_PMPADDR1, pmpaddr2 := STAGE1_PMPADDR2, pmpaddr3 := STAGE1_PMPADDR3 }
    mutantFetchAllowed st = false := by
  decide

end PhysProofSoC.Mutants.Mutant06
