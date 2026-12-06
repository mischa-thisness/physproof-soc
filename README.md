# physproof-soc

Formally verified **Proof-to-Transistor** RISC-V (`RV64IMW` + `Zicsr` + **S-mode / live 3-level Sv39 MMU** + **8-entry hardware-locked NAPOT PMP** + **verified `custom-0` (`0x0B`) `pp.mac61` & M-mode-only `pp.zeroize` opcodes** + **physically `CE`-gated Secret Vault SRAM** + **constant-time $\mathbb{F}_{2^{61}-1}$ Wegman–Carter MAC** + **Landauer bit-erasure telemetry CSRs**) System-on-Chip built in zero-Mathlib **Lean 4 (`v4.36.0`)**, refined directly against [**mischa-thisness/lean-os**](https://github.com/mischa-thisness/lean-os), emitting synthesizable **Verilog-2005** and `#![no_std]` Rust **`soc.wasm`**, and targeting open-source silicon (**Lattice ECP5** via `Yosys` and **SKY130A** via **LibreLane** + **Tiny Tapeout**).

Live observatory: [**https://physproof.thisness.us/#soc**](https://physproof.thisness.us/#soc) *(via [`mischa-thisness/physproof-live`](https://github.com/mischa-thisness/physproof-live))*

---

## v0.2 Silicon Architecture (Stage-3 ISA + Verified `custom-0`)

```text
+---------------------------------------------------------------------------------+
|  PhysProof-SoC v0.2 — Deterministic 4-Phase FSM (fetch -> decode -> exec -> wb) |
|  Zero speculation · Zero shared caches · 100% P=NP / P=BQP-invariant isolation  |
+---------------------------------------------------------------------------------+
|  RV64IMW + Zicsr + S-Mode Core   |  8-Entry Hardware-Locked PMP Firewall (L=1)  |
|  - 32x64 GPRs, full RV64M/RV64W  |  - PMP0 0x8000_0000 (4 KB)  M-Mode ROM       |
|  - M-CSRs + S-CSRs + satp (Sv39) |  - PMP1 0x8000_1000 (4 KB)  SECRET VAULT     |
|  - Live 3-level Sv39 PTW         |      CE = (priv == M) & in_vault & pmp_allow |
|    Page Fault (12/13/15) vs      |      rdata_bus = CE ? raw : 64'd0            |
|    Vault PMP Access Fault (5)    |  - PMP2 0x8000_2000 (4 KB)  Locked Dom-A X   |
|  - merasure (0xBC0), mtoggle     |  - PMP3 0x8000_3000 (4 KB)  Locked Dom-A RW  |
|                                  |  - PMP4 0x8000_4000 (4 KB)  Locked Dom-B X   |
|  Verified custom-0 (0x0B) ISA    |  - PMP5 0x8000_5000 (4 KB)  Locked Dom-B RW  |
|  - pp.mac61 rd, rs1, rs2, rs3    |  - PMP6 0x8000_8000 (32 KB) Locked Sv39 PTs  |
|    1-insn F_{2^61-1} WC-MAC      |  - PMP7 reserved                             |
|  - pp.zeroize rd, rs1 (M-only)   |                                              |
|    1-cycle Vault wipe + popcount |  SKY130A Silicon (`tt_um_physproof_guard`)   |
|    traps mcause=2 in U/S-mode    |  - Verified pp_vault_gate + pp_pmp_lock_byte |
|                                  |    + constant-time pp_mac61_unit             |
|  M-Mode MMIO Tiles               |  - 5,692 SKY130 std cells · 0 DRC · 0 LVS    |
|  - 0x1000_0000 UART0             |                                              |
|  - 0x1000_1000 F_{2^61-1} MAC61  |  Emitted Stage-3 / custom-0 Verilog Modules  |
|  - 0x1000_1040 1-Cycle Zeroizer  |  - pp_pmp_firewall8 + pp_custom0_dec         |
+---------------------------------------------------------------------------------+
```

---

## Verified Modules & Kernel Gate (`0 sorryAx`, `0 ofReduceBool`, `0` Custom Axioms)

Every Lean 4 theorem (31 headline theorems audited on every CI run) depends strictly on `⊆ [propext, Classical.choice, Quot.sound]`:

| Module | Role | Key Verified Theorems |
|---|---|---|
| `PhysProofSoC/RtlIr.lean` | Zero-Mathlib typed `BitVec` RTL IR + combinational evaluator (`evalExpr`) + Verilog-2005 emitter | `ir_vault_gate_blocks_non_mmode`, `ir_pmp_lock_byte_immutable`, `ir_custom0_zeroize_traps_non_mmode`, `ir_custom0_mac61_decodes_clean` |
| `PhysProofSoC/Mac61Tile.lean` | Constant-time 2-stage shift-and-add Mersenne-61 datapath over $P_{61} = 2^{61}-1$ | `hwMersenne61Fold_toNat_eq_mod`, `hwMac61_eq_wcMac61`, `hwMac61_universal_unique_key` |
| `PhysProofSoC/LandauerTile.lean` | Hardware `1 -> 0` bit-erasure (`merasure`) and Hamming toggle (`mtoggle`) accounting | `bitErasures_le_bitToggles`, `bitErasures_self`, `bitErasures_zeroize_exact` |
| `PhysProofSoC/SocCore.lean` | Cycle-accurate 4-phase Stage-3 RV64IMW + Sv39 + 8-PMP + `custom-0` synchronous FSM (`rtlStep`) + `RtlSignals` bus wires | Physical Vault `CE`/`WE`/`rdata_bus` gates, `pp.mac61`, `pp.zeroize`, Sv39 PTW, MAC61/Zeroizer MMIO |
| `PhysProofSoC/RefinementProof.lean` | End-to-end Stage-3 hardware-to-ISA refinement, Sv39/PMP fault separation, `custom-0` proofs & wire noninterference | `rtl_vault_ce_low_in_non_mmode`, `rtl_inst_refines_stepStage3`, `rtl_inst_refines_stepSecure`, `rtl_sv39_separates_page_fault_from_vault_pmp_fault`, `writePmpCfg0Locked_preserves_locked8`, `rtl_pmp_lock_wire_immutable`, `rtl_custom0_mac61_eq_wcMac61`, `rtl_custom0_zeroize_mmode_exact`, `rtl_custom0_zeroize_traps_non_mmode`, `rtl_cycle_vault_noninterference` |
| `PhysProofSoC/BootVerification.lean` | Full 4-phase RTL boot proofs for all 8 `lean-os` Stage-1/2/3 ROMs + `soc_tile_selftest` + `custom0_selftest` (**10 ROMs**) | `"OK\n"`, `"PMP_OK\n"`, `"SYS_OK\n"`, `"IPC_MAC_REJ_MMU_OK\n"`, `"SOC_OK\n"`, `"C0_OK\n"` verified via pure kernel `decide` |
| `PhysProofSoC/SiliconScopeLedger.lean` | Compile-time epistemic audit ledger (`SOC-001`..`SOC-010`) + unified 13-edge Theory↔OS↔Silicon chain | `ledger_has_all_three_tiers`, `ledger_count_exact`, `chain_count_exact`, `chain_physproof_modules_nodup` |
| `PhysProofSoC/Mutants/` | **9** deliberate adversarial hardware bugs (PMP0–3 & PMP4–7 lock drops, Vault CE leak, unmasked Vault bus, skipped zeroize, broken $P_{61}$ fold, W^X violation, Sv39 Vault PMP bypass, U-mode `pp.zeroize`) | **9/9 rejected** by the Lean 4 kernel on every `soc_loop.py` run |
| `crates/soc-wasm/` | `#![no_std]` Rust → `wasm32-unknown-unknown` cycle-accurate v0.2 RTL twin + 56-byte `WireSample` ring buffer | 6/6 tests booting Stage-1/3 & `custom-0` ROMs with zero Vault wire leakage on every U-mode cycle |

---

## Honest Silicon Trust Boundary (`SiliconScopeLedger`)

- **Lean 4 Kernel Proved (`SOC-001`..`SOC-006`, `SOC-009`..`SOC-010`):** Exact IR gate semantics (`pp_vault_gate`, `pp_pmp_lock_byte`, `pp_custom0_dec`), constant-time $\mathbb{F}_{2^{61}-1}$ Wegman–Carter MAC equivalence to `LeanOS.ItsCrypto.wcMac61` (MMIO and `pp.mac61`), Landauer erasure bounds and `pp.zeroize` trap/popcount semantics, 4-phase RTL-to-`LeanOS.Stage3Isa.stepStage3` refinement, 8-entry PMP lock immutability, live Sv39 Page Fault vs. Vault PMP Access Fault separation, and cycle-accurate wire-level Vault noninterference (including `mmuWalks` and `merasure`/`mtoggle` counters).
- **Gate-Level Equivalence Checked (`SOC-007`, `yosys equiv`):** Emitted Verilog-2005 (`rtl/physproof_soc.v`) vs. Yosys synthesized gate netlists across 8 compositional modules (`pp_vault_gate`, `pp_pmp_lock_byte`, `pp_custom0_dec`, `pp_popcount8`, `pp_landauer_counter`, `pp_pmp_entry`, `pp_pmp_firewall`, `pp_pmp_firewall8`).
- **Explicit Physical TCB (`SOC-008`, Outside Formal Proof):** OpenROAD/LibreLane placement & routing, SKY130A / ECP5 transistor physics, analog ring-oscillator TRNG entropy (must be validated via NIST SP 800-90B on real hardware), and physical analog EM/DPA power side channels.

---

## Reproduce & Run the Gatekeeper Loop

```bash
# 1. Build all Lean 4 proofs & Verilog emitter (zero Mathlib)
lake build

# 2. Emit Verilog-2005 (rtl/physproof_soc.v), 10 verified ROMs & ledger manifest
lake exe emit_soc

# 3. Test & compile #![no_std] Rust -> Wasm cycle-accurate RTL twin
(cd crates/soc-wasm && cargo test && cargo build --target wasm32-unknown-unknown --release)

# 4. Run full deterministic gatekeeper (Lean + 31 #print axioms + 9 failing HW mutants + Wasm + Linux EDA)
python3 scripts/soc_loop.py --out build/soc.json
```

---

## Sibling Repositories

- [**mischa-thisness/PhysProof**](https://github.com/mischa-thisness/PhysProof) — Lean 4 + Mathlib mathematical physics, information thermodynamics, quantum information, and metatheory library.
- [**mischa-thisness/lean-os**](https://github.com/mischa-thisness/lean-os) — Formally verified RV64GC ISA, Stage-1/2/3 microkernel, Sv39 MMU, and multi-block ITS cryptography.
- [**mischa-thisness/physproof-live**](https://github.com/mischa-thisness/physproof-live) — Live bare-metal 240Hz WebGPU + Rust/Wasm observatory at [physproof.thisness.us](https://physproof.thisness.us).

## Metadata, Changelog & License

- Formalization manifest (`v0.4`): [formalization.yaml](formalization.yaml)
- Release history: [CHANGELOG.md](CHANGELOG.md)
- License: [MIT](LICENSE)
