# Changelog

All notable changes to `physproof-soc` will be documented in this file.

The format is based on [Keep a Changelog](https://keepachangelog.com/en/1.1.0/),
and this project adheres to [Semantic Versioning](https://semver.org/spec/v2.0.0.html).

## [Unreleased]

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
