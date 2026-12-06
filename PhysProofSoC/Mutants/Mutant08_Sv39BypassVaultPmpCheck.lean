import PhysProofSoC.SocCore
import LeanOS.Stage3Sv39Ipc

/-!
# Mutant 08 — Bypass Physical PMP Gate After Sv39 Translation (MUST FAIL LEAN KERNEL)

Adversarial hardware bug: after the 3-level Sv39 page-table walk resolves a leaf PTE
(`VA 0x1000 → PA 0x8000_1000`, the adversarial Vault alias PTE in Domain B's page table),
`translateStage3Mutant` returns `.ok pa` directly without invoking the 8-entry physical PMP gate.
The Lean 4 kernel MUST reject `mutant08_sv39_blocks_vault_pte`!
-/

namespace PhysProofSoC.Mutants.Mutant08

open LeanOS.Rv64
open LeanOS.Sv39Mmu
open LeanOS.Stage3Isa
open LeanOS.Stage3Sv39Ipc
open PhysProofSoC.SocCore

/-- Buggy Sv39 translator: returns physical address straight from the leaf PTE without final PMP check. -/
def translateStage3Mutant (st : Stage3State) (va : BitVec 64) (acc : MemAccess) : TransResult :=
  if st.privMode == PRIV_M || satpMode st.satp == SATP_MODE_BARE then
    .ok va
  else if satpMode st.satp != SATP_MODE_SV39 then
    .accessFault
  else if !isCanonicalSv39 va then
    .pageFault
  else
    let mstatusSum := st.mstatus.getLsbD 18
    let l2Base   : BitVec 64 := (satpPpn st.satp).zeroExtend 64 <<< 12
    let pteAddr2 : BitVec 64 := l2Base + ((va.extractLsb' 30 9).zeroExtend 64 <<< 3)
    let pte2     := readU64 st.mem pteAddr2
    if !pteValid pte2 || pteReservedRW pte2 || pteIsLeaf pte2 then .pageFault
    else
      let l1Base   : BitVec 64 := (ptePpn pte2).zeroExtend 64 <<< 12
      let pteAddr1 : BitVec 64 := l1Base + ((va.extractLsb' 21 9).zeroExtend 64 <<< 3)
      let pte1     := readU64 st.mem pteAddr1
      if !pteValid pte1 || pteReservedRW pte1 || pteIsLeaf pte1 then .pageFault
      else
        let l0Base   : BitVec 64 := (ptePpn pte1).zeroExtend 64 <<< 12
        let pteAddr0 : BitVec 64 := l0Base + ((va.extractLsb' 12 9).zeroExtend 64 <<< 3)
        let pte0     := readU64 st.mem pteAddr0
        if !pteValid pte0 || pteReservedRW pte0 || !pteIsLeaf pte0 then .pageFault
        else if !pteAllowsHw st.privMode mstatusSum pte0 acc then .pageFault
        else
          -- BUG: returns Vault PA 0x8000_1000 directly without final 8-entry PMP gate!
          .ok ((((ptePpn pte0).zeroExtend 64 <<< 12) &&& ~~~0xFFF#64) ||| (va &&& 0xFFF#64))

/-- Concrete valid Domain-B Sv39 page table with adversarial leaf PTE `VA 0x1000 -> PA 0x8000_1000`. -/
def domBAdversarialMem : BitVec 64 → BitVec 8 :=
  let m0 : BitVec 64 → BitVec 8 := fun _ => 0#8
  let m1 := writeU64 m0 DOMB_L2_ADDR PTE_DOMB_L2
  let m2 := writeU64 m1 DOMB_L1_ADDR PTE_DOMB_L1
  writeU64 m2 (DOMB_L0_ADDR + 8#64) PTE_DOMB_ADV_VAULT

/-- MUST FAIL: buggy translator allows U-mode Sv39 load via VA `0x1000` into Vault PA `0x8000_1000`. -/
theorem mutant08_sv39_blocks_vault_pte :
    let st : Stage3State :=
      { mem := domBAdversarialMem, privMode := PRIV_U, satp := SATP_DOMB
      , pmpcfg0 := STAGE3_PMPCFG0
      , pmpaddr0 := STAGE3_PMPADDR0, pmpaddr1 := STAGE3_PMPADDR1
      , pmpaddr2 := STAGE3_PMPADDR2, pmpaddr3 := STAGE3_PMPADDR3
      , pmpaddr4 := STAGE3_PMPADDR4, pmpaddr5 := STAGE3_PMPADDR5
      , pmpaddr6 := STAGE3_PMPADDR6, pmpaddr7 := STAGE3_PMPADDR7 }
    translateStage3Mutant st 0x1000#64 .read = .accessFault := by
  decide

end PhysProofSoC.Mutants.Mutant08
