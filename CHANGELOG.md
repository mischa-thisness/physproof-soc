# Changelog

All notable changes to `physproof-soc` will be documented in this file.

The format is based on [Keep a Changelog](https://keepachangelog.com/en/1.1.0/),
and this project adheres to [Semantic Versioning](https://semver.org/spec/v2.0.0.html).

## [Unreleased]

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
