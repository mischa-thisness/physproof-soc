import PhysProofSoC.SocCore

/-!
# Mutant 07 — Drop `L=1` Lock Latch on Upper PMP Entries 4..7 (MUST FAIL LEAN KERNEL)

Adversarial hardware bug: when expanding PMP from 4 to 8 entries (`pmp0..pmp7`),
`writePmpCfg0LockedMutant` preserves the `L=1` lock bit on bytes `0..3` (`pmp0..pmp3`),
but forgets to guard upper bytes `4..7` (`pmp4..pmp7`, including `pmp6` read-only Sv39 PT arena).
The Lean 4 kernel MUST reject `mutant07_pmp8_high_lock_immutable`!
-/

namespace PhysProofSoC.Mutants.Mutant07

open LeanOS.Rv64
open LeanOS.Stage3Isa
open PhysProofSoC.SocCore

def writePmpCfg0LockedMutant (oldCfg newCfg : BitVec 64) : BitVec 64 :=
  let b0 := mergePmpCfgByte (oldCfg.extractLsb' 0 8)  (newCfg.extractLsb' 0 8)
  let b1 := mergePmpCfgByte (oldCfg.extractLsb' 8 8)  (newCfg.extractLsb' 8 8)
  let b2 := mergePmpCfgByte (oldCfg.extractLsb' 16 8) (newCfg.extractLsb' 16 8)
  let b3 := mergePmpCfgByte (oldCfg.extractLsb' 24 8) (newCfg.extractLsb' 24 8)
  -- BUG: upper entries 4..7 ignore L=1 lock bit and overwrite directly with newCfg!
  let b4 := newCfg.extractLsb' 32 8
  let b5 := newCfg.extractLsb' 40 8
  let b6 := newCfg.extractLsb' 48 8
  let b7 := newCfg.extractLsb' 56 8
  b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0

/-- MUST FAIL: locked upper entry `pmp6` (`0x99`, read-only Sv39 PT arena) gets wiped to `0x00`
    when an attacker writes `0#64` to `pmpcfg0`. -/
theorem mutant07_pmp8_high_lock_immutable :
    pmpCfgByte8 (writePmpCfg0LockedMutant STAGE3_PMPCFG0 0#64) ⟨6, by decide⟩ =
    pmpCfgByte8 STAGE3_PMPCFG0 ⟨6, by decide⟩ := by
  decide

end PhysProofSoC.Mutants.Mutant07
