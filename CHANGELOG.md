# Changelog

All notable changes to `physproof-soc` will be documented in this file.

The format is based on [Keep a Changelog](https://keepachangelog.com/en/1.1.0/),
and this project adheres to [Semantic Versioning](https://semver.org/spec/v2.0.0.html).

## [Unreleased]

### Deprecated
- **Archived & Consolidated into `mischa-thisness/physproof-system` (`README.md`):** Added top-of-README archival migration pointer directing users and contributors to `mischa-thisness/physproof-system` (`silicon/`, `integration/`) following completion of the Phase 3 L6 ↔ L2/L3 kernel bridges in `PhysProof` and live verification at `https://physproof.thisness.us/#soc`.

### Fixed
- **Cold CI Lean Build Timeout & Version Sync (`lakefile.toml`, `scripts/soc_loop.py`, `.github/workflows/ci.yml`):** Bumped `lakefile.toml` from `0.1.0` to `0.2.0` to match `build/soc.json`, raised `soc_loop.py` `lake build` timeout from `300s` to `900s`, and added `~/.elan` + `.lake` caching in CI.

### Changed
- **CI Security Hardening & RTL-Gated SKY130A Job (`.github/workflows/ci.yml`):** Added explicit `permissions: contents: read`, `persist-credentials: false`, `concurrency` cancellation for PRs, commit-SHA pinning across all GitHub Actions, normalized `PHYSPROOF_ENDPOINT` trailing slashes, and RTL/EDA path-change gating on the 30-minute Dockerized `sky130-librelane` job (still runnable anytime via `workflow_dispatch`).
- **OLED × Google Neon Visual Rebrand & Technical Copy Polish (`README.md`, `docs/assets/`, `llms.txt`, `SECURITY.md`, `mcp/README.md`, `skills/`):** Regenerated hero banner, GitHub social preview, luminous vector icon, architecture blueprint, and showcase frames in true `#000000` OLED Neon styling, and refined repo descriptions, badges, and docs to focus on concrete engineering specifications and technical differentiators.
## [0.2.0] - 2026-12-05

### Added
- **Stage-3 RV64IMW + S-Mode / Live 3-Level Sv39 MMU + 8-Entry Locked PMP Core (`PhysProofSoC/SocCore.lean`, `PhysProofSoC/RefinementProof.lean`):**
  - Expanded the deterministic 4-phase synchronous RTL FSM (`fetch -> decode -> exec -> wb`) to full **RV64M** (`mul`, `mulh`, `mulhsu`, `mulhu`, `div`, `divu`, `rem`, `remu`, `mulw`, `divw`, `divuw`, `remw`, `remuw`), **RV64W** (`addiw`, `slliw`, `srliw`, `sraiw`, `addw`, `subw`, `sllw`, `srlw`, `sraw`), `fence`, `sfence.vma`, S-mode CSRs (`sstatus`, `stvec`, `sscratch`, `sepc`, `scause`, `stval`, `satp`), `sret`, **8-entry priority hardware-locked PMP** (`pmpaddr0..7` + 8 lock bytes in `pmpcfg0`), and live 3-level **Sv39 page-table translation** (`translateStage3`).
  - Proved end-to-end 4-cycle refinement against `LeanOS.Stage3Isa.stepStage3` (`rtl_inst_refines_stepStage3`, `rtl_umode_inst_refines_stepStage3`, `rtl_n_umode_insts_refines_runStage3`) while preserving backward-compatible `rtl_inst_refines_stepSecure`.
  - Proved cycle-accurate separation of Sv39 Page Faults (`mcause = 12/13/15`) from Physical Vault PMP Access Fault (`mcause = 5`, `vaultCe = false`, `vaultRdataBus = 0` on all 4 cycles) in `rtl_sv39_separates_page_fault_from_vault_pmp_fault`, 8-entry PMP lock immutability (`writePmpCfg0Locked_preserves_locked8`, `rtl_pmp_lock_wire_immutable`), and upgraded `rtl_cycle_vault_noninterference` to cover live Sv39 PTW reads, `mmuWalks`, `custom-0`, and `merasure`/`mtoggle` counters (`0 sorryAx`, `0 ofReduceBool`, strictly `⊆ [propext, Classical.choice, Quot.sound]`).
- **Verified `custom-0` (`0x0B`) Hardware ISA Instructions (`PhysProofSoC/RtlIr.lean`, `PhysProofSoC/SocCore.lean`, `PhysProofSoC/RefinementProof.lean`):**
  - Added `pp.mac61 rd, rs1, rs2, rs3` (R4-type, `funct3 = 0, fmt = 0`) executing `hwMac61` in 1 instruction, proved algebraically equal to `LeanOS.ItsCrypto.wcMac61` (`rtl_custom0_mac61_eq_wcMac61`).
  - Added `pp.zeroize rd, rs1` (R-type, `funct3 = 1, funct7 = 0, rs2 = 0`), M-mode-only 1-cycle Secret Vault SRAM zeroizer returning `popcount64 oldWord` in `rd` with exact Landauer `merasure`/`mtoggle` accounting (`rtl_custom0_zeroize_mmode_exact`) and proved to trap `mcause = 2` with `vaultZeroize = false` in U/S-mode (`rtl_custom0_zeroize_traps_non_mmode`).
  - Added typed IR module `custom0DecoderModule` (`pp_custom0_dec`) with pure-kernel AST proofs (`ir_custom0_zeroize_traps_non_mmode`, `ir_custom0_mac61_decodes_clean`).
- **Expanded Adversarial HW Mutant Suite (`6 -> 9` Mutants, 100% Killed by Lean 4):**
  - Added `Mutant07_DropPmpHighLockLatch.lean` (PMP4–7 lock wipe), `Mutant08_Sv39BypassVaultPmpCheck.lean` (adversarial Vault PTE bypassing PMP1), and `Mutant09_CustomZeroizeAllowedInUmode.lean` (unprivileged `pp.zeroize` decoder bug); all 9/9 fail Lean 4 compilation.
- **Stage-3 & `custom-0` RTL Boot Verification (`PhysProofSoC/BootVerification.lean`, 10 Verified ROMs):**
  - Proved 4-phase RTL boot of `bootStage3BaselineRom` and `bootStage3SuperoptRom` (`"IPC_MAC_REJ_MMU_OK\n"`, 23 Sv39 walks, `mcause = 5` at `VA 0x1000`, `rtl_stage3_superopt_equiv_baseline`) plus new `custom0SelfTestRom` + `umodeCustom0AttackPayload` (`"C0_OK\n"`, 97-bit `pp.mac61`, signed RV64M/W, M-mode `pp.zeroize`, U-mode `pp.zeroize` trap `mcause = 2`).
- **Verilog-2005, Testbench, Compositional `yosys equiv` (8/8) & `soc.wasm` v0.2 Parity:**
  - Emitted `pp_custom0_dec` and `pp_pmp_firewall8` in `rtl/physproof_soc.v`, added Icarus TB Tests 7–8 in `rtl/tb_physproof_soc.v`, expanded Verilator `-Wall`, Yosys ECP5 (9 tiles), and compositional `yosys equiv` (`8/8 proved_equiv`) in `scripts/soc_loop.py`.
  - Upgraded `#![no_std]` `crates/soc-wasm` (`v0.2.0`) to bit-exact Stage-3 + `custom-0` parity (preserving the 56-byte `WireSample` C ABI, adding `soc_satp`, `soc_mmu_walks`, `soc_pmpaddr(0..8)`, and 6/6 unit tests).
- **Ecosystem-Aligned `formalization.yaml` (`v0.4`) & Unified 13-Edge Theory↔OS↔Silicon Chain (`PhysProofSoC/SiliconScopeLedger.lean`, `PhysProofSoC/EmitMain.lean`):**
  - Added `SOC-009` (`custom-0` ISA) and `SOC-010` (Sv39 + 8-PMP defense-in-depth) to `SiliconScopeLedger` (10 entries total), promoted the 13-edge `theoremToSiliconChain` into Lean with compile-time `decide` checks + `chain_theorems_exist_in_env`, and added strictly `mathlib-initiative/formalization.yaml` `v0.4`-valid metadata.
- **Sovereign Studio Documentation, Live Observatory Showcases & Visual Identity (`README.md`, `docs/assets/`):**
  - Added Sovereign Studio visual suite (`docs/assets/icon.png`, `docs/assets/hero-banner.png`, `docs/assets/social-preview.png`, `docs/assets/architecture.png`), plus 2x Retina captures from the live `https://physproof.thisness.us/#soc` observatory (`docs/assets/showcase-verification.png` and `docs/assets/showcase-silicon-die.png`).
  - Expanded `README.md` with the Proof-to-Transistor narrative pitch, complete memory/PMP/CSR map, verified subsystem breakdown, exact Lean 4 theorem/ROM/mutant inventory, real CI-verified SKY130A LibreLane 3.0.17 (`5,692` PPLS cells, `0` DRC, `0` LVS, `28.94 MHz`) and Lattice ECP5 / `yosys equiv` (8/8) PPA tables, `SiliconScopeLedger` 3-tier trust boundary, PhysProof ecosystem links, and `AI Authorship & Provenance`.

## [0.1.2] - 2026-12-05

### Added
- **Real SKY130A Physical Silicon Loop (`eda/sky130_guard.json`, `scripts/extract_sky130_ppls.py`, `.github/workflows/ci.yml`):**
  - Added LibreLane `3.0.17` (`sky130A` / `sky130_fd_sc_hd`, `SYNTH_HIERARCHY_MODE: "deferred_flatten"`, `SYNTH_AUTONAME: true`, 50 MHz target clock) RTL-to-GDSII signoff flow for `tt_um_physproof_guard` (`pp_vault_gate` + `pp_pmp_lock_byte` + `pp_mac61_unit`).
  - Added `scripts/extract_sky130_ppls.py` to parse genuine OpenROAD DEF cell coordinates, exact SKY130 LEF macro dimensions, and OpenSTA/Magic/Netgen signoff metrics into the compact `PPLS` v1 binary (`build/soc-die.bin`) and `build/sky130_metrics.json` (strictly zero synthetic geometry).
  - Wired the `sky130-librelane` CI job (gated behind `verify-soc`) to harden GDSII, publish `soc/soc-die.bin` + SKY130-enriched `soc/manifest.json` to `https://physproof.thisness.us/` R2, and stream signoff telemetry to `room=soc`.

## [0.1.1] - 2026-12-05
### Changed
- **Zero-`.bss` `soc.wasm` Twin (`139,046 B` -> `12,549 B`, `11.1×` smaller):** Switched `GLOBAL_SOC` static initialization in `crates/soc-wasm/src/lib.rs` to zero-initialized `.bss` with lazy reset on first call, enabled Binaryen `wasm-opt -Oz` in `scripts/soc_loop.py`, pinned compile-time `size_of::<WireSample>() == 56`, and added read-only hardware inspection ABI exports (`soc_wire_sample_stride`, `soc_wire_ring_total`, `soc_pmpcfg0`, `soc_pmpaddr`, `soc_mtval`, `soc_mepc`, `soc_priv_mode`, `soc_phase`, `soc_reg`, `soc_mem_read_u64`, `soc_mac61_state`).
- **Enriched `soc.json` Manifest & Live Observatory CI Sync (`PhysProofSoC/EmitMain.lean`, `scripts/soc_loop.py`, `.github/workflows/ci.yml`):** Emitted `build/ledger.json` directly from compile-time `SiliconScopeLedger.v01Ledger`, embedded verified ROMs, real Yosys ECP5 Pareto points, and `nanoda_lib` RTL proof closure keys into `build/soc.json`, separated `PHYSPROOF_LIVE_TOKEN` (live WS stream) from `PHYSPROOF_SYNC_TOKEN` (R2 `PUT /`), and wired GitHub Actions `main` pushes to publish both `soc/manifest.json` and `soc/soc.wasm` to `https://physproof.thisness.us/` R2 while streaming live to `room=soc`.

## [0.1.0] - 2026-12-05
### Added
- **Zero-Mathlib Lean 4 RTL IR & Emitters (`PhysProofSoC/RtlIr.lean`, `PhysProofSoC/EmitMain.lean`)**: Typed synchronous `BitVec` hardware IR with formal bit-vector evaluator (`evalExpr`) and deterministic Verilog-2005 (`rtl/physproof_soc.v`) + `#![no_std]` Rust (`crates/soc-wasm`) emitters.
- **Verified v0.1 RV64I + Zicsr + 4-Entry Locked PMP Core (`PhysProofSoC/SocCore.lean`, `PhysProofSoC/RefinementProof.lean`)**: Deterministic 4-phase (`fetch -> decode -> exec -> wb`) non-speculative, cacheless SoC with physically `CE`-gated Secret Vault SRAM (`0x8000_1000..0x8000_1FFF`) and 1-cycle hardware Vault Zeroizer (`0x1000_1040`).
- **Theorem-Backed Silicon Tiles**:
  - `PhysProofSoC/Mac61Tile.lean`: Constant-time $\mathbb{F}_{2^{61}-1}$ Wegman–Carter MAC datapath (`0x1000_1000..0x1000_1028` M-mode MMIO) proved bit-exact against `LeanOS.ItsCrypto.wcMac61`.
  - `PhysProofSoC/LandauerTile.lean`: Hardware bit-erasure (`merasure`, CSR `0xBC0`) and Hamming toggle (`mtoggle`, CSR `0xBC1`) telemetry proved monotonic and bounded (`erasure <= toggle <= 64`, `zeroize_erasure_exact`).
- **End-to-End Pure Kernel Proofs (`0 sorryAx`, `0 ofReduceBool`, `0` custom axioms)**: `rtl_inst_refines_stepSecure`, `rtl_n_insts_refines_runSecure`, `rtl_pmp_lock_wire_immutable`, `rtl_vault_ce_low_in_umode`, `rtl_vault_zeroize_clears_slot`, `rtl_cycle_vault_noninterference`, and all 6 Stage-1/2 `lean-os` ROM boot verifications (`PhysProofSoC/BootVerification.lean`).
- **Adversarial Hardware Mutant Suite (`PhysProofSoC/Mutants/`)**: 6 deliberate hardware security/correctness bugs verified to fail the Lean 4 kernel gate.
- **Epistemic Trust Ledger (`PhysProofSoC/SiliconScopeLedger.lean`)**: Compile-time registry separating `LeanKernelProved`, `EquivalenceChecked`, and `PhysicalTCB`.
- **Cycle-Accurate Rust/Wasm Twin (`crates/soc-wasm/`)**: `#![no_std]` `wasm32-unknown-unknown` RTL simulator exposing clock-by-clock `RtlSignals` ring buffer for `physproof.thisness.us/#soc`.
- **Autonomous Loop Gatekeeper (`scripts/soc_loop.py`) & Linux EDA CI (`.github/workflows/ci.yml`)**: Automated Lean kernel + `#print axioms` + mutant rejection + Rust/Wasm + Verilator + Yosys (`ECP5` & `SKY130`) + `yosys equiv` verification and live `?ch=live&room=soc` telemetry emission.

[Unreleased]: https://github.com/mischa-thisness/physproof-soc/compare/v0.2.0...HEAD
[0.2.0]: https://github.com/mischa-thisness/physproof-soc/releases/tag/v0.2.0

