import PhysProofSoC.SocCore

/-!
# Mutant 04 — Skip Hardware Vault Zeroizer Clear (MUST FAIL LEAN KERNEL)

Adversarial hardware bug: zeroizer reports erasure telemetry without actually writing `0#64`
to the Secret Vault SRAM slot.
The Lean 4 kernel MUST reject `mutant04_zeroize_clears_slot`!
-/

namespace PhysProofSoC.Mutants.Mutant04

open LeanOS.Rv64
open PhysProofSoC.LandauerTile
open PhysProofSoC.SocCore

def hwZeroizeMutant (mem : BitVec 64 → BitVec 8) (off : BitVec 64) :
    (BitVec 64 → BitVec 8) × Nat × Nat :=
  let slotAddr : BitVec 64 := VAULT_BASE + (off &&& 0xFF8#64)
  let oldWord  : BitVec 64 := readU64 mem slotAddr
  (mem, bitErasures oldWord 0#64, bitToggles oldWord 0#64) -- BUG: forgot writeU64 0#64!

/-- MUST FAIL: Secret Vault slot retains previous plaintext secret after zeroize strobe. -/
theorem mutant04_zeroize_clears_slot (mem : BitVec 64 → BitVec 8) (off : BitVec 64) :
    let slot := VAULT_BASE + (off &&& 0xFF8#64)
    readU64 (hwZeroizeMutant mem off).1 slot = 0#64 := by
  simp [hwZeroizeMutant, readU64]

end PhysProofSoC.Mutants.Mutant04
