# PhysProof-SoC — Agent Context & Verification Charter

Formally verified RISC-V (`rv64i` + `Zicsr` + 4-entry Hardware-Locked PMP + Physically `CE`-Gated Secret Vault SRAM + Constant-Time $\mathbb{F}_{2^{61}-1}$ Wegman–Carter MAC + Landauer Bit-Erasure Telemetry) System-on-Chip written in zero-Mathlib **Lean 4 (`v4.36.0`)**, refined directly against [`mischa-thisness/lean-os`](https://github.com/mischa-thisness/lean-os), emitting synthesizable **Verilog-2005** and `#![no_std]` Rust **`soc.wasm`**, and streaming live autonomous hardware verification loops to [`https://physproof.thisness.us/#soc`](https://physproof.thisness.us/#soc).

## 1. Epistemic Integrity Rules (Non-Negotiable)
- **Strict Kernel Bar:** Every theorem in `PhysProofSoC` MUST compile with `0 sorryAx`, `0 Lean.ofReduceBool` (no `native_decide`), and `0` custom axioms (`⊆ [propext, Classical.choice, Quot.sound]`).
- **Mandatory Mutant Rejection:** Every loop run MUST verify that all adversarial hardware mutants under `PhysProofSoC/Mutants/` fail Lean compilation against the exact security/refinement statements. Never weaken a theorem to make a circuit pass.
- **Honest Silicon TCB:** Maintain `PhysProofSoC/SiliconScopeLedger.lean` explicitly separating `LeanKernelProved`, `EquivalenceChecked` (`yosys equiv`), and `PhysicalTCB` (OpenROAD placement/routing, SKY130/ECP5 transistor physics, analog TRNG entropy, EM/DPA side channels).
- **Zero Fake Data:** Never emit synthetic/placeholder PPA, waveform, or die geometry to `physproof.thisness.us`.

## 2. Build & EDA Offload
- **Local / Colab Lean Builds:** `PhysProofSoC` has zero Mathlib dependency; `lake build` compiles in ~15 seconds locally or on Colab.
- **Cloud-First Linux EDA:** Verilator co-simulation, Yosys synthesis + `yosys equiv`, SymbiYosys (`sby`), `nextpnr-ecp5` (Lattice ECP5 `ULX3S-85F`), and **LibreLane** (SKY130 GDSII + Tiny Tapeout wrapper) run on Google Colab High-RAM and GitHub Actions Ubuntu CI.

## 3. Repository Hygiene & Privacy
- Maintain `CHANGELOG.md` (Keep a Changelog 1.1.0) on every notable release.
- **Zero PII / Zero Secrets:** Strictly first-name-only (`Mischa` / `mischa-thisness`), zero personal emails, zero local home paths, zero tokens.
