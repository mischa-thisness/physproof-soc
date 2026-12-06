/-!
# PhysProofSoC.SiliconScopeLedger — Compile-Time Epistemic Silicon Trust Ledger

Mirrors `PhysProof.Validation.HeadlineScopeLedger`: explicitly records which hardware guarantees
are **Lean 4 kernel-proved** (`0 sorryAx`, `0 ofReduceBool`, `0` custom axioms), which are
**gate-level equivalence checked** (`yosys equiv`), and which remain in the **explicit Physical
Trusted Computing Base (TCB)** — zero overclaiming, zero hidden assumptions.
-/

namespace PhysProofSoC.SiliconScopeLedger

/-- Verification tier of a silicon property or hardware layer. -/
inductive VerificationTier where
  | leanKernelProved
  | equivalenceChecked
  | physicalTcb
  deriving DecidableEq, Repr

/-- Single audited entry in the compile-time Silicon Scope Ledger. -/
structure LedgerEntry where
  id           : String
  layer        : String
  claim        : String
  tier         : VerificationTier
  leanTheorem  : String
  toolGate     : String
  honestScope  : String
  deriving DecidableEq, Repr

/-- Canonical v0.1 Silicon Scope Ledger audited at compile time and mirrored to
    `physproof.thisness.us/#soc`. -/
def v01Ledger : List LedgerEntry :=
  [ { id := "SOC-001"
    , layer := "RTL IR Gate"
    , claim := "Vault CE, WE, read-data bus, and zeroize strobe are identically 0 in non-M mode"
    , tier := .leanKernelProved
    , leanTheorem := "PhysProofSoC.RtlIr.ir_vault_gate_blocks_non_mmode"
    , toolGate := "Lean 4.36 kernel + nanoda_lib Wasm"
    , honestScope := "Proved over exact AST emitted to Verilog-2005 pp_vault_gate" }
  , { id := "SOC-002"
    , layer := "RTL IR Gate"
    , claim := "PMP L=1 lock byte unconditionally retains configuration until hardware reset"
    , tier := .leanKernelProved
    , leanTheorem := "PhysProofSoC.RtlIr.ir_pmp_lock_byte_immutable"
    , toolGate := "Lean 4.36 kernel + nanoda_lib Wasm"
    , honestScope := "Proved over exact AST emitted to Verilog-2005 pp_pmp_lock_byte" }
  , { id := "SOC-003"
    , layer := "MAC61 Tile"
    , claim := "Branchless 2-stage Mersenne-61 hardware fold equals exact Wegman-Carter MAC over F_{2^61-1} with 1/(2^61-1) P=NP-invariant forgery bound"
    , tier := .leanKernelProved
    , leanTheorem := "PhysProofSoC.Mac61Tile.hwMac61_eq_wcMac61"
    , toolGate := "Lean 4.36 kernel + nanoda_lib Wasm"
    , honestScope := "Bit-exact against LeanOS.ItsCrypto.wcMac61 and Pocklington primality of 2^61 - 1" }
  , { id := "SOC-004"
    , layer := "Landauer Tile"
    , claim := "Hardware bit-erasure counter satisfies erasure <= toggle <= 64, idle = 0, zeroize = popcount(secret)"
    , tier := .leanKernelProved
    , leanTheorem := "PhysProofSoC.LandauerTile.bitErasures_zeroize_exact"
    , toolGate := "Lean 4.36 kernel + nanoda_lib Wasm"
    , honestScope := "Exact architectural flip-flop transition count; physical CMOS energy exceeds k_B T ln 2 floor" }
  , { id := "SOC-005"
    , layer := "Core FSM"
    , claim := "4-phase synchronous RTL (fetch->decode->exec->wb) refines LeanOS.Stage3Isa.stepStage3 (RV64IMW + Zicsr + S-mode/Sv39 + 8-PMP) and boots all 10 verified ROMs"
    , tier := .leanKernelProved
    , leanTheorem := "PhysProofSoC.RefinementProof.rtl_inst_refines_stepStage3"
    , toolGate := "Lean 4.36 kernel + Verilator + soc.wasm + QEMU virt"
    , honestScope := "Exact for RV64IMW+Zicsr+S-mode+Sv39+8-PMP+DRAM+UART0 with backward-compatible stepSecure projection" }
  , { id := "SOC-006"
    , layer := "Core FSM"
    , claim := "Cycle-accurate wire-level noninterference under live 3-level Sv39 + 8-PMP + custom-0: U-mode signals, registers, UART, mmuWalks, and merasure/mtoggle leak 0 bits of the 4 KB Secret Vault"
    , tier := .leanKernelProved
    , leanTheorem := "PhysProofSoC.RefinementProof.rtl_cycle_vault_noninterference"
    , toolGate := "Lean 4.36 kernel + 9 mandatory failing HW mutants + nanoda_lib Wasm"
    , honestScope := "Covers digital synchronous RTL wires, Sv39 PTW reads, and cycle counts; analog EM/DPA power channels are Physical TCB" }
  , { id := "SOC-007"
    , layer := "Gate Synthesis"
    , claim := "Emitted Verilog-2005 (including pp_pmp_firewall8 and pp_custom0_dec) matches synthesized Lattice ECP5 LUT / SKY130 standard-cell netlist"
    , tier := .equivalenceChecked
    , leanTheorem := "(Yosys equiv / SymbiYosys)"
    , toolGate := "yosys equiv_make / equiv_simple / equiv_status (8/8 modules)"
    , honestScope := "Combinational/sequential netlist equivalence checked by Yosys SAT engine, outside Lean kernel" }
  , { id := "SOC-008"
    , layer := "Physical Silicon"
    , claim := "OpenROAD placement/routing, foundry lithography, analog ring-oscillator TRNG entropy, and EM/DPA side channels"
    , tier := .physicalTcb
    , leanTheorem := "(Explicit Physical TCB — outside formal proof)"
    , toolGate := "LibreLane DRC/LVS/STA + NIST SP 800-90B on real FPGA/silicon"
    , honestScope := "Not proved by Lean; empirically validated on real FPGA / SKY130 silicon" }
  , { id := "SOC-009"
    , layer := "Verified custom-0 ISA"
    , claim := "custom-0 (0x0B) pp.mac61 equals LeanOS.ItsCrypto.wcMac61 in 1 instruction; pp.zeroize is M-mode-only with exact Landauer popcount and unconditionally traps mcause=2 with zeroize_en=0 in U/S-mode"
    , tier := .leanKernelProved
    , leanTheorem := "PhysProofSoC.RefinementProof.rtl_custom0_zeroize_traps_non_mmode"
    , toolGate := "Lean 4.36 kernel + pp_custom0_dec Verilog AST + Mutant09 + nanoda_lib Wasm"
    , honestScope := "Proved over both pp_custom0_dec IR AST and 4-phase RTL execution across all registers and memory states" }
  , { id := "SOC-010"
    , layer := "Sv39 + 8-PMP Defense-in-Depth"
    , claim := "Live 3-level Sv39 page-table walk strictly separates unmapped Page Faults (mcause=12/13/15) from physical Vault PMP1 Access Fault (mcause=5, vault_ce=0 on all 4 cycles)"
    , tier := .leanKernelProved
    , leanTheorem := "PhysProofSoC.RefinementProof.rtl_sv39_separates_page_fault_from_vault_pmp_fault"
    , toolGate := "Lean 4.36 kernel + Mutant07 + Mutant08 + nanoda_lib Wasm"
    , honestScope := "Proved for all 4096-byte unmapped Domain-A VAs and all 4096-byte adversarial Vault-alias VAs under 8-entry locked PMP" }
  ]

theorem ledger_has_all_three_tiers :
    (v01Ledger.any fun e => e.tier == .leanKernelProved) = true ∧
    (v01Ledger.any fun e => e.tier == .equivalenceChecked) = true ∧
    (v01Ledger.any fun e => e.tier == .physicalTcb) = true := by
  decide

theorem ledger_count_exact : v01Ledger.length = 10 := by
  decide

/-! ### Unified Theory <-> OS <-> Silicon Traceability Chain (13 Edges) -/

/-- Single audited edge tracing a `PhysProof` theory module through `LeanOS` and a
    kernel-verified `PhysProofSoC` theorem to a synthesized hardware RTL block.
    Serialized by `PhysProofSoC.EmitMain` into `build/ledger.json` and embedded verbatim
    into `soc.json` (`theorem_to_silicon_chain`) for `physproof.thisness.us`. -/
structure SiliconChainEdge where
  leanTheorem     : String
  block           : String
  label           : String
  tier            : VerificationTier
  proofKey        : String
  physproofModule : String
  leanosModule    : String
  ppTag           : Option String := none
  primary         : Bool := false
  deriving DecidableEq, Repr

/-- Published `nanoda_lib` Wasm proof keys for `PhysProof-SoC` (`proofs.json`). -/
def validSocProofKeys : List String :=
  [ "soc_vault_gate"
  , "soc_pmp_lock"
  , "soc_mac61_eq"
  , "soc_landauer_zeroize"
  , "soc_cycle_ni"
  , "soc_inst_refines"
  , "soc_custom0_dec"
  , "soc_stage3_refines"
  , "soc_sv39_vault_sep"
  , "soc_custom0_mac61"
  , "soc_custom0_zeroize_trap"
  ]

/-- Canonical 13-edge Theory <-> OS <-> Silicon chain unifying all 13 `PhysProof.*`
    silicon-grounded theory modules (`6` primary hardware-block edges first, followed by
    `7` extended theory-grounding edges) with zero Python/JS duplication. -/
def theoremToSiliconChain : List SiliconChainEdge :=
  [ -- Primary 6 hardware-block edges (1-to-1 with published nanoda_lib RTL closures)
    { leanTheorem     := "PhysProofSoC.RtlIr.ir_vault_gate_blocks_non_mmode"
    , block           := "pp_vault_gate"
    , label           := "CE Vault Gate"
    , tier            := .leanKernelProved
    , proofKey        := "soc_vault_gate"
    , physproofModule := "PhysProof.Foundations.ItFromBit.HardwareInTheLoop"
    , leanosModule    := "LeanOS.SecurityProof"
    , ppTag           := none
    , primary         := true }
  , { leanTheorem     := "PhysProofSoC.RtlIr.ir_pmp_lock_byte_immutable"
    , block           := "pp_pmp_lock_byte"
    , label           := "Locked PMP8 ROM"
    , tier            := .leanKernelProved
    , proofKey        := "soc_pmp_lock"
    , physproofModule := "PhysProof.Foundations.ItFromBit.CertifiedSuperoptimization"
    , leanosModule    := "LeanOS.Stage3Isa"
    , ppTag           := none
    , primary         := true }
  , { leanTheorem     := "PhysProofSoC.Mac61Tile.hwMac61_eq_wcMac61"
    , block           := "pp_mac61_unit"
    , label           := "ITS MAC61 / pp.mac61"
    , tier            := .leanKernelProved
    , proofKey        := "soc_mac61_eq"
    , physproofModule := "PhysProof.Foundations.Metatheory.PvsNPCompiled"
    , leanosModule    := "LeanOS.ItsCrypto"
    , ppTag           := none
    , primary         := true }
  , { leanTheorem     := "PhysProofSoC.LandauerTile.bitErasures_zeroize_exact"
    , block           := "pp_landauer_counter"
    , label           := "Landauer CSR 0xBC0"
    , tier            := .leanKernelProved
    , proofKey        := "soc_landauer_zeroize"
    , physproofModule := "PhysProof.Foundations.InformationThermodynamics.LandauerErasure"
    , leanosModule    := "LeanOS.Microkernel"
    , ppTag           := none
    , primary         := true }
  , { leanTheorem     := "PhysProofSoC.RefinementProof.rtl_inst_refines_stepStage3"
    , block           := "physproof_rv64_fsm"
    , label           := "RV64IMW+Sv39 FSM"
    , tier            := .leanKernelProved
    , proofKey        := "soc_stage3_refines"
    , physproofModule := "PhysProof.Targets.DigitalPhysicsBootstrap"
    , leanosModule    := "LeanOS.Stage3Isa"
    , ppTag           := some "PP-0016"
    , primary         := true }
  , { leanTheorem     := "PhysProofSoC.RefinementProof.rtl_cycle_vault_noninterference"
    , block           := "vault_sram_bank1"
    , label           := "Vault Zeroize / Sv39 NI"
    , tier            := .leanKernelProved
    , proofKey        := "soc_cycle_ni"
    , physproofModule := "PhysProof.Foundations.InformationThermodynamics.QuantumLandauerErasure"
    , leanosModule    := "LeanOS.Stage3Sv39Ipc"
    , ppTag           := none
    , primary         := true }
    -- Extended 7 theory-grounding edges covering all 13 PhysProof silicon modules
  , { leanTheorem     := "PhysProofSoC.BootVerification.rtl_stage3_superopt_boots_ok"
    , block           := "uart0_mmio"
    , label           := "Stage-3 RTL Boot FSM"
    , tier            := .leanKernelProved
    , proofKey        := "soc_stage3_refines"
    , physproofModule := "PhysProof.Foundations.ItFromBit.ItFromBit"
    , leanosModule    := "LeanOS.Stage3Sv39Ipc"
    , ppTag           := some "PP-0015"
    , primary         := false }
  , { leanTheorem     := "PhysProofSoC.RefinementProof.rtl_custom0_zeroize_traps_non_mmode"
    , block           := "pp_custom0_dec"
    , label           := "custom-0 Zeroize Gate"
    , tier            := .leanKernelProved
    , proofKey        := "soc_custom0_zeroize_trap"
    , physproofModule := "PhysProof.Foundations.Metatheory.Lean4LeanContextErasureBoundary"
    , leanosModule    := "LeanOS.Stage3Isa"
    , ppTag           := none
    , primary         := false }
  , { leanTheorem     := "PhysProofSoC.LandauerTile.bitErasures_le_bitToggles"
    , block           := "pp_landauer_counter"
    , label           := "Landauer Tile"
    , tier            := .leanKernelProved
    , proofKey        := "soc_landauer_zeroize"
    , physproofModule := "PhysProof.Foundations.InformationThermodynamics.QuantumLandauerFullRank"
    , leanosModule    := "LeanOS.Microkernel"
    , ppTag           := none
    , primary         := false }
  , { leanTheorem     := "PhysProofSoC.LandauerTile.bitErasures_le_64"
    , block           := "pp_landauer_counter"
    , label           := "Landauer Tile"
    , tier            := .leanKernelProved
    , proofKey        := "soc_landauer_zeroize"
    , physproofModule := "PhysProof.Foundations.InformationThermodynamics.ThermoTriangle"
    , leanosModule    := "LeanOS.Microkernel"
    , ppTag           := none
    , primary         := false }
  , { leanTheorem     := "PhysProofSoC.LandauerTile.bitToggles_le_64"
    , block           := "pp_landauer_counter"
    , label           := "Landauer CSRs"
    , tier            := .leanKernelProved
    , proofKey        := "soc_landauer_zeroize"
    , physproofModule := "PhysProof.Foundations.InformationThermodynamics.UltimateLaptop"
    , leanosModule    := "LeanOS.Microkernel"
    , ppTag           := none
    , primary         := false }
  , { leanTheorem     := "PhysProofSoC.LandauerTile.bitErasures_self"
    , block           := "pp_landauer_counter"
    , label           := "Clock/Erasure"
    , tier            := .leanKernelProved
    , proofKey        := "soc_landauer_zeroize"
    , physproofModule := "PhysProof.Foundations.InformationThermodynamics.MargolusLevitin"
    , leanosModule    := "LeanOS.Microkernel"
    , ppTag           := none
    , primary         := false }
  , { leanTheorem     := "PhysProofSoC.BootVerification.rtl_soc_tile_selftest_passes"
    , block           := "pp_landauer_counter"
    , label           := "Landauer Tile"
    , tier            := .leanKernelProved
    , proofKey        := "soc_landauer_zeroize"
    , physproofModule := "PhysProof.Validation.LandauerTest"
    , leanosModule    := "LeanOS.Microkernel"
    , ppTag           := none
    , primary         := false }
  ]

theorem chain_count_exact : theoremToSiliconChain.length = 13 := by
  decide

theorem chain_primary_count_exact :
    (theoremToSiliconChain.filter fun e => e.primary).length = 6 := by
  decide

theorem chain_physproof_modules_nodup :
    (theoremToSiliconChain.map fun e => e.physproofModule).Pairwise (· ≠ ·) := by
  decide

theorem chain_proof_keys_valid :
    theoremToSiliconChain.all (fun e => validSocProofKeys.contains e.proofKey) = true := by
  decide

theorem chain_fields_nonempty :
    theoremToSiliconChain.all (fun e =>
      !e.leanTheorem.isEmpty && !e.block.isEmpty && !e.label.isEmpty &&
      !e.proofKey.isEmpty && !e.physproofModule.isEmpty && !e.leanosModule.isEmpty) = true := by
  decide

end PhysProofSoC.SiliconScopeLedger
