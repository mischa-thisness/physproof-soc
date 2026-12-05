# physproof-soc

Formally verified **Proof-to-Transistor** RISC-V (`RV64I` + `Zicsr` + **4-entry hardware-locked NAPOT PMP** + **physically `CE`-gated Secret Vault SRAM** + **1-cycle hardware Vault Zeroizer** + **constant-time $\mathbb{F}_{2^{61}-1}$ Wegman–Carter MAC** + **Landauer bit-erasure telemetry CSRs**) System-on-Chip built in zero-Mathlib **Lean 4 (`v4.36.0`)**, refined directly against [**mischa-thisness/lean-os**](https://github.com/mischa-thisness/lean-os), emitting synthesizable **Verilog-2005** and `#![no_std]` Rust **`soc.wasm`**, and targeting open-source silicon (**Lattice ECP5** via `Yosys + nextpnr-ecp5` and **SKY130** via **LibreLane** + **Tiny Tapeout**).

Live observatory: [**https://physproof.thisness.us/#soc**](https://physproof.thisness.us/#soc) *(via [`mischa-thisness/physproof-live`](https://github.com/mischa-thisness/physproof-live))*

---

## v0.1 Silicon Architecture

```text
+-----------------------------------------------------------------------------+
|  PhysProof-SoC v0.1 — Deterministic 4-Phase FSM (fetch -> decode -> exec -> wb)
|  Zero speculation · Zero shared caches · 100% P=NP / P=BQP-invariant isolation
+-----------------------------------------------------------------------------+
|  RV64I + Zicsr Core       |  4-Entry Hardware-Locked PMP Firewall (L=1)     |
|  - 32x64 GPRs             |  - PMP0 0x8000_0000 (4 KB) M-Mode ROM           |
|  - mstatus/mtvec/mepc/... |  - PMP1 0x8000_1000 (4 KB) SECRET VAULT SRAM    |
|  - merasure (CSR 0xBC0)   |      CE = (priv == M) & in_vault & pmp_allow    |
|  - mtoggle  (CSR 0xBC1)   |      rdata_bus = CE ? raw : 64'd0               |
|                           |  - PMP2 0x8000_2000 (4 KB) Locked W^X U-Code    |
|  M-Mode Silicon Tiles     |  - PMP3 0x8000_3000 (4 KB) Locked W^X U-Data    |
|  - 0x1000_0000 UART0      |                                                 |
|  - 0x1000_1000 F_{2^61-1} |  Tiny Tapeout Wrapper (`tt_um_physproof_guard`) |
|    Wegman-Carter MAC      |  - Verified pp_vault_gate + pp_pmp_lock_byte    |
|  - 0x1000_1040 1-Cycle    |    + constant-time pp_mac61_unit                |
|    Vault Slot Zeroizer    |                                                 |
+-----------------------------------------------------------------------------+
```

---

## Verified Modules & Kernel Gate (`0 sorryAx`, `0 ofReduceBool`, `0` Custom Axioms)

Every Lean 4 theorem depends strictly on `⊆ [propext, Classical.choice, Quot.sound]`:

| Module | Role | Key Verified Theorems |
|---|---|---|
| `PhysProofSoC/RtlIr.lean` | Zero-Mathlib typed `BitVec` RTL IR + combinational evaluator (`evalExpr`) + Verilog-2005 emitter | `ir_vault_gate_blocks_non_mmode`, `ir_pmp_lock_byte_immutable` |
| `PhysProofSoC/Mac61Tile.lean` | Constant-time 2-stage shift-and-add Mersenne-61 datapath over $P_{61} = 2^{61}-1$ | `hwMersenne61Fold_toNat_eq_mod`, `hwMac61_eq_wcMac61`, `hwMac61_universal_unique_key` |
| `PhysProofSoC/LandauerTile.lean` | Hardware `1 -> 0` bit-erasure (`merasure`) and Hamming toggle (`mtoggle`) accounting | `bitErasures_le_bitToggles`, `bitErasures_self`, `bitErasures_zeroize_exact` |
| `PhysProofSoC/SocCore.lean` | Cycle-accurate 4-phase synchronous FSM (`rtlStep`) + observable `RtlSignals` bus wires | Physical Vault `CE`/`WE`/`rdata_bus` gates, MAC61 MMIO, 1-cycle Zeroizer |
| `PhysProofSoC/RefinementProof.lean` | End-to-end hardware-to-ISA refinement & cycle-accurate wire noninterference | `rtl_vault_ce_low_in_umode`, `rtl_inst_refines_stepSecure`, `rtl_umode_inst_refines_stepSecure`, `rtl_n_umode_insts_refines_runUmode`, `rtl_pmp_lock_wire_immutable`, `rtl_vault_zeroize_clears_slot`, `rtl_mac61_mmio_refines_itscrypto`, `rtl_cycle_vault_noninterference` |
| `PhysProofSoC/BootVerification.lean` | Full 4-phase RTL boot proofs for all 6 `lean-os` Stage-1/2 ROMs + native tile self-test ROM | `"OK\n"`, `"PMP_OK\n"`, `"SYS_OK\n"`, `"SOC_OK\n"` verified via pure kernel `decide` |
| `PhysProofSoC/SiliconScopeLedger.lean` | Compile-time epistemic audit ledger separating Lean-proved / `yosys equiv` / Physical TCB | `ledger_has_all_three_tiers`, `ledger_count_exact` |
| `PhysProofSoC/Mutants/` | 6 deliberate adversarial hardware bugs (`DropPmpLockLatch`, `VaultCeLeakInUmode`, `UnmaskedVaultRdata`, `SkipVaultZeroize`, `BrokenP61Fold`, `WxAllowDataExec`) | **6/6 rejected** by the Lean 4 kernel on every `soc_loop.py` run |
| `crates/soc-wasm/` | `#![no_std]` Rust → `wasm32-unknown-unknown` cycle-accurate RTL twin + wire ring buffer | Boots verified ROMs & asserts zero Vault wire leakage on every U-mode cycle |

---

## Honest Silicon Trust Boundary (`SiliconScopeLedger`)

- **Lean 4 Kernel Proved:** Exact IR gate semantics (`pp_vault_gate`, `pp_pmp_lock_byte`), constant-time $\mathbb{F}_{2^{61}-1}$ Wegman–Carter MAC equivalence to `LeanOS.ItsCrypto.wcMac61`, Landauer erasure bounds, 4-phase RTL-to-`LeanOS.Rv64.stepSecure` refinement, multi-cycle PMP lock immutability, 1-cycle Vault zeroization, and cycle-accurate wire-level Vault noninterference (including `merasure`/`mtoggle` counters).
- **Gate-Level Equivalence Checked (`yosys equiv`):** Emitted Verilog-2005 (`rtl/physproof_soc.v`) vs. Yosys synthesized gate netlists (verified in Linux CI / Colab).
- **Explicit Physical TCB (Outside Formal Proof):** OpenROAD/LibreLane placement & routing, SKY130 / ECP5 transistor physics, analog ring-oscillator TRNG entropy (must be validated via NIST SP 800-90B on real hardware), and physical analog EM/DPA power side channels.

---

## Reproduce & Run the Gatekeeper Loop

```bash
# 1. Build all Lean 4 proofs & Verilog emitter (~15s, zero Mathlib)
lake build

# 2. Emit Verilog-2005 (rtl/physproof_soc.v) & verified ROM manifest
lake exe emit_soc

# 3. Test & compile #![no_std] Rust -> Wasm cycle-accurate RTL twin
(cd crates/soc-wasm && cargo test && cargo build --target wasm32-unknown-unknown --release)

# 4. Run full deterministic gatekeeper (Lean + #print axioms + 6 failing HW mutants + Wasm + Linux EDA)
python3 scripts/soc_loop.py --out build/soc.json
```

---

## Sibling Repositories

- [**mischa-thisness/PhysProof**](https://github.com/mischa-thisness/PhysProof) — Lean 4 + Mathlib mathematical physics, information thermodynamics, quantum information, and metatheory library.
- [**mischa-thisness/lean-os**](https://github.com/mischa-thisness/lean-os) — Formally verified RV64GC ISA, Stage-1/2/3 microkernel, Sv39 MMU, and multi-block ITS cryptography.
- [**mischa-thisness/physproof-live**](https://github.com/mischa-thisness/physproof-live) — Live bare-metal 240Hz WebGPU + Rust/Wasm observatory at [physproof.thisness.us](https://physproof.thisness.us).

## Changelog & License

- Release history: [CHANGELOG.md](CHANGELOG.md)
- License: [MIT](LICENSE)
