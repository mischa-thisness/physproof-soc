> [!IMPORTANT]
> **Archived — Consolidated into [`mischa-thisness/physproof-system`](https://github.com/mischa-thisness/physproof-system)**
>
> All active development of the Proof-to-Transistor RISC-V SoC RTL, hardware mutants, SKY130A LibreLane tapeout loop, and `SiliconScopeLedger` has moved (with full Git history preserved) into the unified 4-package diamond repository [`mischa-thisness/physproof-system`](https://github.com/mischa-thisness/physproof-system):
> - **`silicon/`** (`PhysProofSoC`, zero dependency on `os/` — directly imported by [`mischa-thisness/PhysProof`](https://github.com/mischa-thisness/PhysProof))
> - **`integration/`** (`PhysProofSystem`, 10-ROM RTL boot verification and `emit_soc` Verilog/ledger emitter)
>
> Live Observatory: [**physproof.thisness.us/#soc**](https://physproof.thisness.us/#soc)

<!-- oled-neon:hero:start -->
<p align="center">
  <img src="docs/assets/hero-banner.png" alt="PhysProof-SoC — Proof-to-Transistor Formally Verified RISC-V Silicon" width="100%" />
</p>
<!-- oled-neon:hero:end -->

# PhysProof-SoC (`v0.2`)

[![Release](https://img.shields.io/github/v/release/mischa-thisness/physproof-soc?style=flat-square&color=F59E0B)](https://github.com/mischa-thisness/physproof-soc/releases)
[![CI & Open-Silicon EDA](https://github.com/mischa-thisness/physproof-soc/actions/workflows/ci.yml/badge.svg)](https://github.com/mischa-thisness/physproof-soc/actions/workflows/ci.yml)
[![Live Observatory](https://img.shields.io/badge/Live%20Observatory-physproof.thisness.us%2F%23soc-F59E0B?style=flat-square)](https://physproof.thisness.us/#soc)
[![Lean 4](https://img.shields.io/badge/Lean%204-v4.36.0%20%7C%20Zero%20Mathlib-3B82F6?style=flat-square)](lean-toolchain)
[![Kernel Purity](https://img.shields.io/badge/Kernel-0%20sorryAx%20%7C%200%20ofReduceBool-10B981?style=flat-square)](#verified-module--theorem-inventory)
[![SKY130A](https://img.shields.io/badge/SKY130A-5%2C692%20Cells%20%7C%200%20DRC%20%7C%200%20LVS-10B981?style=flat-square)](#open-silicon-ppa--sky130a-signoff)
[![License: MIT](https://img.shields.io/badge/License-MIT-27272A?style=flat-square)](LICENSE)

Formally verified **Proof-to-Transistor** RISC-V System-on-Chip written in zero-Mathlib **Lean 4 (`v4.36.0`)** — uniting a deterministic 4-phase **RV64IMW + Zicsr + S-Mode / live 3-level Sv39 MMU** core, an **8-entry hardware-locked NAPOT PMP firewall**, a **physically `CE`-gated 4 KB Secret Vault SRAM**, verified **`custom-0` (`0x0B`) `pp.mac61` & M-mode-only `pp.zeroize`** opcodes, a constant-time **$\mathbb{F}_{2^{61}-1}$ Wegman–Carter MAC**, and **Landauer bit-erasure telemetry CSRs** — refined directly against [**`lean-os`**](https://github.com/mischa-thisness/lean-os), emitted to synthesizable **Verilog-2005** and `#![no_std]` Rust **`soc.wasm`**, formally equivalence-checked via **`yosys equiv` (8/8)**, and hardened to real **SKY130A GDSII** via **LibreLane 3.0.17**.

[Why Proof-to-Transistor?](#why-proof-to-transistor) · [Live Observatory](#live-observatory--silicon-showcase) · [Architecture](#proof-to-transistor-architecture) · [Verified Subsystems](#verified-subsystems) · [Theorems & Mutants](#verified-module--theorem-inventory) · [SKY130A & ECP5 PPA](#open-silicon-ppa--sky130a-signoff) · [Trust Boundary](#honest-silicon-trust-boundary-siliconscopeledger) · [Reproduce](#reproduce--run-the-gatekeeper-loop) · [Ecosystem](#physproof-ecosystem) · [Changelog](CHANGELOG.md)

---

## Why Proof-to-Transistor?

Most formal software verification stops at the ISA boundary: it proves a kernel or cryptographic routine is sound *assuming* the processor obeys its specification. In real silicon, speculative execution, shared microarchitectural caches, unverified HDL decoders, and omitted privilege checks routinely break those assumptions beneath the OS.

`PhysProof-SoC` pushes machine-checked verification down into the hardware control plane and physical memory boundary:

- **Deterministic by Construction:** A strictly non-speculative, cacheless **4-phase synchronous FSM** (`fetch -> decode -> exec -> wb`) eliminates transient-execution speculation channels and cache timing state by architectural design.
- **Physical Wire-Level Isolation:** Secret Vault isolation does not rely solely on software page tables or even PMP alone — the emitted `pp_vault_gate` AST is Lean-proved to force `vault_ce = 0`, `vault_we = 0`, `vault_rdata_bus = 0`, and `vault_zeroize_en = 0` on every non-M-mode clock cycle.
- **Information-Theoretic Cryptography in Silicon:** Rather than relying on computational hardness assumptions that collapse under `P = NP` or `P = BQP`, the constant-time `pp_mac61_unit` and `pp.mac61` opcode compute exact prime-field Wegman–Carter MACs over the Pocklington-certified Mersenne prime $P_{61} = 2^{61} - 1$ with a proved $1/(2^{61}-1)$ forgery bound.
- **Adversarial Hardware Mutant Gate:** Every CI run compiles **9 deliberate hardware security bugs** (`PhysProofSoC/Mutants/`) against the exact same theorem statements and verifies that **9/9 are rejected by the Lean 4 kernel** — proving the specification actually catches real RTL defects.
- **Real Open-Silicon Signoff & Zero Overclaiming:** Emitted Verilog-2005 is checked across Verilator `-Wall`, Icarus Verilog (8/8 tests), Yosys Lattice ECP5 (9/9 modules), compositional `yosys equiv` (8/8 `proved_equiv`), and **LibreLane 3.0.17 SKY130A GDSII** (`0` DRC, `0` LVS, `0` antenna), while `SiliconScopeLedger` explicitly separates what is kernel-proved, SAT equivalence-checked, and outside formal proof in the physical TCB.

---

<!-- oled-neon:showcase:start -->
## Live Observatory & Silicon Showcase

Inspect live RTL wire traces, run the `#![no_std]` `soc.wasm` cycle-accurate 240Hz logic analyzer, explore the real SKY130A 5,692-cell die layout, and re-verify 11 RTL proof closures independently in your browser via `nanoda_lib 0.4.33` Wasm at [**`https://physproof.thisness.us/#soc`**](https://physproof.thisness.us/#soc).

<p align="center">
  <img src="docs/assets/showcase-verification.png" alt="Live Silicon Verification Observatory — RTL Block Diagram, 9/9 Adversarial Hardware Mutant Kill-Feed, and 240Hz soc.wasm Logic Analyzer" width="100%" />
</p>

<p align="center">
  <img src="docs/assets/showcase-silicon-die.png" alt="Real SKY130A Physical Die Layout (5,692 Placed Cells, 0 DRC / 0 LVS) and 13-Edge Theory-to-OS-to-Silicon Traceability Chain" width="100%" />
</p>
<!-- oled-neon:showcase:end -->

---

## Proof-to-Transistor Architecture

<p align="center">
  <img src="docs/assets/architecture.png" alt="PhysProof-SoC v0.2 Proof-to-Transistor Microarchitecture — Lean 4 RTL IR to RV64IMW+Sv39+8-PMP Core to Verilog-2005, SKY130A GDSII, and soc.wasm" width="100%" />
</p>

### Memory Map, PMP Firewall & CSR Layout

| Region / CSR | Address | PMP Entry & Protection | Hardware Role |
|---|---|---|---|
| **M-Mode Boot ROM** | `0x8000_0000 – 0x8000_0FFF` (4 KB) | `PMP0` (`L=1` NAPOT) | Immutable M-mode firmware & trap vector |
| **Secret Vault SRAM** | `0x8000_1000 – 0x8000_1FFF` (4 KB) | `PMP1` (`L=1` NAPOT) + `pp_vault_gate` | Physically `CE`-gated secret key & canary bank; `rdata_bus = 0` in U/S-mode |
| **Domain-A Code** | `0x8000_2000 – 0x8000_2FFF` (4 KB) | `PMP2` (`L=1` `R\|X`, W^X enforced) | Untrusted U-mode Domain-A executable code |
| **Domain-A Data** | `0x8000_3000 – 0x8000_3FFF` (4 KB) | `PMP3` (`L=1` `R\|W`, NX enforced) | Untrusted U-mode Domain-A read/write sandbox |
| **Domain-B Code** | `0x8000_4000 – 0x8000_4FFF` (4 KB) | `PMP4` (`L=1` `R\|X`, W^X enforced) | Untrusted U-mode Domain-B executable code |
| **Domain-B Data** | `0x8000_5000 – 0x8000_5FFF` (4 KB) | `PMP5` (`L=1` `R\|W`, NX enforced) | Untrusted U-mode Domain-B read/write sandbox |
| **Sv39 Page Tables** | `0x8000_8000 – 0x8000_FFFF` (32 KB) | `PMP6` (`L=1` RO arena) | Locked 3-level Sv39 page-table arena (`PMP7` reserved) |
| **UART0 MMIO** | `0x1000_0000` | M-mode peripheral | Deterministic serial TX console (`"OK\n"` .. `"C0_OK\n"`) |
| **MAC61 MMIO** | `0x1000_1000 – 0x1000_1028` | M-mode peripheral | `K1`, `K2`, `MSG`, `TAG`, `EXP`, `VERIFY` constant-time $\mathbb{F}_{2^{61}-1}$ tile |
| **Vault Zeroizer MMIO** | `0x1000_1040` | M-mode strobe | 1-cycle 64-bit Secret Vault slot wipe with exact erasure telemetry |
| **Landauer CSRs** | `0xBC0` (`merasure`), `0xBC1` (`mtoggle`) | M-mode read-only | Cumulative `1 -> 0` bit-erasure and Hamming toggle counters |
| **Supervisor & MMU CSRs** | `sstatus`, `stvec`, `sscratch`, `sepc`, `scause`, `stval`, `satp` | S/M-mode | Standard Privileged Spec v1.12 S-mode & Sv39 control state |

---

## Verified Subsystems

### 1. Stage-3 RV64IMW + Live 3-Level Sv39 MMU Core (`SocCore.lean`, `RefinementProof.lean`)
A cycle-accurate synchronous 4-phase FSM (`fetch -> decode -> exec -> wb`) executing full **RV64I**, **RV64M** (`mul`, `mulh`, `mulhsu`, `mulhu`, `div`, `divu`, `rem`, `remu`, `mulw`, `divw`, `divuw`, `remw`, `remuw`), **RV64W** (`addiw`, `slliw`, `srliw`, `sraiw`, `addw`, `subw`, `sllw`, `srlw`, `sraw`), **Zicsr**, `fence`, `sfence.vma`, `ecall`, `mret`, `sret`, and `wfi`. `rtl_inst_refines_stepStage3` proves every 4-cycle retirement refines `LeanOS.Stage3Isa.stepStage3` (with backward-compatible `rtl_inst_refines_stepSecure`), while `rtl_sv39_separates_page_fault_from_vault_pmp_fault` proves live 3-level Sv39 page-table walks strictly separate unmapped Page Faults (`mcause = 12/13/15`) from Physical Vault PMP1 Access Faults (`mcause = 5`, `vaultCe = false`, `vaultRdataBus = 0` on all 4 clock cycles).

### 2. 8-Entry Hardware-Locked PMP Firewall (`RtlIr.lean`, `RefinementProof.lean`)
Eight priority NAPOT/TOR/NA4 regions (`pmpaddr0..7` + 8 lock bytes in `pmpcfg0`) backed by the emitted `pp_pmp_lock_byte` and `pp_pmp_firewall8` Verilog modules. `ir_pmp_lock_byte_immutable`, `writePmpCfg0Locked_preserves_locked8`, and `rtl_pmp_lock_wire_immutable` prove that once bit 7 (`L = 0x80`) is latched on any entry `0..7`, its configuration is immutable across arbitrary CSR writes until hardware reset.

### 3. Physically `CE`-Gated Secret Vault SRAM (`RtlIr.lean`, `RefinementProof.lean`)
The 4 KB Secret Vault bank (`0x8000_1000..0x8000_1FFF`) sits behind combinational chip-enable and read-bus isolation gates (`pp_vault_gate`):
```verilog
assign vault_ce        = ((priv_mode == 2'h3) & in_vault) & pmp_allow;
assign vault_we        = vault_ce & is_write;
assign vault_rdata_bus = vault_ce ? vault_raw_rdata : 64'h0;
```
`ir_vault_gate_blocks_non_mmode` proves over the exact emitted IR AST that all four outputs (`vault_ce`, `vault_we`, `vault_rdata_bus`, `vault_zeroize_en`) are identically `0` in U/S-mode, and `rtl_cycle_vault_noninterference` proves cycle-accurate wire-level noninterference across arbitrary clock counts — including live Sv39 PTW reads, `mmuWalks`, `custom-0`, UART output, and `merasure`/`mtoggle` counters.

### 4. Constant-Time $\mathbb{F}_{2^{61}-1}$ Wegman–Carter MAC & Verified `custom-0` ISA (`Mac61Tile.lean`, `RtlIr.lean`)
- **`pp.mac61 rd, rs1, rs2, rs3`** (`opcode = 0x0B`, R4-type, `funct3 = 0`, `fmt = 0`): Single-instruction branchless 2-stage shift-and-add Mersenne-61 reduction computing `(k1 * msg + k2) mod (2^61 - 1)`. `hwMersenne61Fold_toNat_eq_mod`, `hwMac61_eq_wcMac61`, `hwMac61_universal_unique_key`, and `rtl_custom0_mac61_eq_wcMac61` prove bit-exact equality with `LeanOS.ItsCrypto.wcMac61` and the exact $1/(2^{61}-1)$ unconditional forgery bound.
- **`pp.zeroize rd, rs1`** (`opcode = 0x0B`, R-type, `funct3 = 1`, `funct7 = 0`, `rs2 = 0`): M-mode-only 1-cycle Secret Vault slot wipe returning `popcount64 oldWord` in `rd` (`rtl_custom0_zeroize_mmode_exact`). In U-mode or S-mode, `pp_custom0_dec` forces `zeroize_en = 0` and asserts `illegal_custom0 = 1`, trapping `mcause = 2` (`ir_custom0_zeroize_traps_non_mmode`, `rtl_custom0_zeroize_traps_non_mmode`).

### 5. Landauer Bit-Erasure & Switching Telemetry (`LandauerTile.lean`)
Hardware popcount counters track architectural irreversible `1 -> 0` bit erasures (`merasure`, CSR `0xBC0`, mirroring Landauer's $E \ge N_{\text{erase}} k_B T \ln 2$ lower bound in `PhysProof`) alongside Hamming bit toggles (`mtoggle`, CSR `0xBC1`, CMOS dynamic switching proxy). Proved monotonic and exact: `bitErasures_le_bitToggles`, `bitToggles_le_64`, `bitErasures_self`, and `bitErasures_zeroize_exact` (clearing a secret word to `0` erases its exact Hamming weight `popcount64 secret`).

---

## Verified Module & Theorem Inventory

Across **8 core zero-Mathlib Lean 4 modules** (`6,501` lines, **`146` theorems**, **`0` `sorry`**, **`0` `native_decide`**, **`0` custom axioms**), **31 headline theorems** are audited via `#print axioms` on every CI run (strictly `⊆ [propext, Classical.choice, Quot.sound]`), and **11 RTL proof closures** are independently re-checked in browser Wasm by `nanoda_lib 0.4.33`.

| Module / Crate | LOC | Theorems | Role & Headline Verified Results |
|---|---:|---:|---|
| [`PhysProofSoC/RtlIr.lean`](PhysProofSoC/RtlIr.lean) | 420 | 4 | Typed `BitVec` RTL IR, `evalExpr` evaluator & Verilog-2005 emitter: `ir_vault_gate_blocks_non_mmode`, `ir_pmp_lock_byte_immutable`, `ir_custom0_zeroize_traps_non_mmode`, `ir_custom0_mac61_decodes_clean` |
| [`PhysProofSoC/Mac61Tile.lean`](PhysProofSoC/Mac61Tile.lean) | 237 | 9 | Constant-time $\mathbb{F}_{2^{61}-1}$ Mersenne-61 fold & MAC unit: `hwMersenne61Fold_toNat_eq_mod`, `hwMac61_eq_wcMac61`, `hwMac61Verify_eq_one_iff`, `hwMac61_universal_unique_key` |
| [`PhysProofSoC/LandauerTile.lean`](PhysProofSoC/LandauerTile.lean) | 123 | 12 | Hardware `1 -> 0` erasure & toggle accounting: `bitErasures_le_bitToggles`, `bitErasures_le_64`, `bitErasures_self`, `bitErasures_zeroize_exact` |
| [`PhysProofSoC/SocCore.lean`](PhysProofSoC/SocCore.lean) | 1,000 | — | Cycle-accurate 4-phase Stage-3 RV64IMW + Sv39 + 8-PMP + `custom-0` synchronous FSM (`rtlStep`) & `RtlSignals` bus wires |
| [`PhysProofSoC/RefinementProof.lean`](PhysProofSoC/RefinementProof.lean) | 3,568 | 97 | End-to-end refinement & wire noninterference: `rtl_inst_refines_stepStage3`, `rtl_inst_refines_stepSecure`, `rtl_sv39_separates_page_fault_from_vault_pmp_fault`, `writePmpCfg0Locked_preserves_locked8`, `rtl_pmp_lock_wire_immutable`, `rtl_custom0_mac61_eq_wcMac61`, `rtl_custom0_zeroize_mmode_exact`, `rtl_custom0_zeroize_traps_non_mmode`, `rtl_cycle_vault_noninterference` |
| [`PhysProofSoC/BootVerification.lean`](PhysProofSoC/BootVerification.lean) | 451 | 16 | Pure-kernel `decide` 4-phase RTL boot proofs for all **10 verified ROMs** (`"OK\n"`, `"PMP_OK\n"`, `"SYS_OK\n"`, `"IPC_MAC_REJ_MMU_OK\n"`, `"SOC_OK\n"`, `"C0_OK\n"`) |
| [`PhysProofSoC/SiliconScopeLedger.lean`](PhysProofSoC/SiliconScopeLedger.lean) | 294 | 7 | Compile-time epistemic audit ledger (`SOC-001`..`SOC-010`) + 13-edge Theory↔OS↔Silicon chain (`ledger_has_all_three_tiers`, `ledger_count_exact`, `chain_count_exact`, `chain_physproof_modules_nodup`) |
| [`PhysProofSoC/EmitMain.lean`](PhysProofSoC/EmitMain.lean) | 408 | 1 | Deterministic emitter generating `rtl/physproof_soc.v` (10 modules), `build/roms_manifest.json`, and `build/ledger.json` |
| [`PhysProofSoC/Mutants/`](PhysProofSoC/Mutants) | 362 | 9 | **9 adversarial hardware bug mutants** — **9/9 killed by the Lean 4 kernel** on every `soc_loop.py` run |
| [`crates/soc-wasm/`](crates/soc-wasm) | 1,829 | 6 tests | `#![no_std]` Rust → `wasm32-unknown-unknown` bit-exact v0.2 RTL twin (`16.2 KB` CI `wasm-opt -Oz`, `56`-byte `WireSample` ring buffer) |

<details>
<summary><strong>Adversarial Hardware Mutant Kill-Feed (9/9 Killed by Lean 4) & 10 Verified Boot ROMs</strong></summary>

#### Mandatory Failing Hardware Mutants (`PhysProofSoC/Mutants/`)

| Mutant | Injected Hardware Defect | Rejected Theorem / Gate |
|---|---|---|
| `Mutant01_DropPmpLockLatch` | Drops `L=1` retention latch on `pmpcfg0` write (`next_cfg = new_cfg`) | `ir_pmp_lock_byte_immutable` (Lean error) |
| `Mutant02_VaultCeLeakInUmode` | Omits `priv_mode == M` from physical Vault `CE` gate | `ir_vault_gate_blocks_non_mmode` (Lean error) |
| `Mutant03_UnmaskedVaultRdata` | Drives `vault_rdata_bus` directly from raw SRAM without `vault_ce` mux | `rtl_cycle_vault_noninterference` (Lean error) |
| `Mutant04_SkipVaultZeroize` | Emits telemetry without clearing the 64-bit Secret Vault slot to `0` | `rtl_vault_zeroize_clears_slot` (Lean error) |
| `Mutant05_BrokenP61Fold` | Uses wrong 60-bit mask (`2^60 - 1`) instead of Mersenne prime $2^{61}-1$ | `hwMac61_eq_wcMac61` (Lean error) |
| `Mutant06_WxAllowDataExec` | Accepts `PMP_R` on fetch, breaking hardware W^X on U-Data | W^X PMP refinement (Lean error) |
| `Mutant07_DropPmpHighLockLatch` | Guards `pmp0..3` lock bytes but drops `L=1` latch on upper `pmp4..7` | `writePmpCfg0Locked_preserves_locked8` (Lean error) |
| `Mutant08_Sv39BypassVaultPmpCheck` | Skips physical 8-entry PMP check after Sv39 leaf PTE translation | `rtl_sv39_separates_page_fault_from_vault_pmp_fault` (Lean error) |
| `Mutant09_CustomZeroizeAllowedInUmode` | Wires `zeroize_en = is_pp_zeroize` without `is_mmode` privilege gate | `ir_custom0_zeroize_traps_non_mmode` (Lean error) |

#### Pure-Kernel Verified 4-Phase RTL Boot ROMs (`PhysProofSoC/BootVerification.lean`)

| # | ROM | Cycles | Verified Observables |
|---|---|---:|---|
| 1–2 | `bootBaselineRom` / `bootSuperoptRom` | `80` | UART `"OK\n"`, `pmpcfg0 = 0x1F`, clean `wfi` halt, superopt≡baseline |
| 3–4 | `bootIsolationRom` / `bootIsolationSuperoptRom` | `256` / `200` | UART `"PMP_OK\n"`, U-mode Vault attack traps `mcause = 5`, canary `0xA5` intact |
| 5–6 | `bootMicrokernelRom` / `bootMicrokernelSuperoptRom` | `640` / `540` | UART `"SYS_OK\n"`, capability `ECALL` microkernel, OTP wiped (`0x00`), canary `0xA5` intact |
| 7–8 | `bootStage3BaselineRom` / `bootStage3SuperoptRom` | `1,320` / `1,220` | UART `"IPC_MAC_REJ_MMU_OK\n"`, 23 live Sv39 PTW walks, `satp = SATP_DOMB`, adversarial Vault PTE traps `mcause = 5` at `VA 0x1000`, `wcMac61` mailbox tag exact |
| 9 | `socTileSelfTestRom` | `168` | UART `"SOC_OK\n"`, MAC61 MMIO (`7*42+13 = 307`, `verify = 1`), 1-cycle Vault Zeroizer, `0 < merasure ≤ mtoggle` |
| 10 | `custom0SelfTestRom` + `umodeCustom0AttackPayload` | `280` | UART `"C0_OK\n"`, 97-bit `pp.mac61 = 0x0031_0008_0000_0133`, signed RV64M/W, M-mode `pp.zeroize` (`popcount = 6`), U-mode `pp.zeroize` traps `mcause = 2` |

</details>

---

## Open-Silicon PPA & SKY130A Signoff

Every push to `main` runs the full Linux EDA & physical silicon signoff pipeline in [`.github/workflows/ci.yml`](.github/workflows/ci.yml) — all metrics below come directly from verified GitHub Actions artifacts (zero synthetic geometry or placeholder PPA).

### SKY130A Physical Silicon Signoff (`tt_um_physproof_guard`, LibreLane `3.0.17` / `sky130_fd_sc_hd`)

| Metric | Verified Signoff Value | Notes |
|---|---:|---|
| **Die / Core Dimensions** | `185.515 × 196.235 µm` (`36,404.54 µm²`) | Core `30,349.1 µm²` · Stdcell `14,004.7 µm²` · `46.15%` utilization |
| **Placed Standard Cells** | **`5,692` PPLS physical cells** (`6,562` total w/ filler) | `1,246` active logic (`1,184` comb + `62` FF) · `86` CTS/IO · `4,360` tap/decap · `870` filler · `5,692/5,692` exact LEF matches |
| **RTL Module Breakdown** | `pp_vault_gate`: `4` · `pp_pmp_lock_byte`: `1` | `pp_mac61_unit`: `1,036` · `wrapper_logic`: `205` active logic cells |
| **Routing & Wirelength** | `1,345` routed nets · `26,968 µm` | Zero unrouted nets |
| **Physical Signoff Checks** | **`0` Magic DRC · `0` Netgen LVS · `0` Antenna** | Full clean GDSII (`3.28 MB`) + extracted PPLS v1 die binary (`159.4 KB`) |
| **Static Timing & Power** | **`28.94 MHz` Fmax** · `5.35 mW` total power | Hold clean (`+0.111 ns` WNS); setup WNS `-14.55 ns` against `20.0 ns` (50 MHz) combinational `pp_mac61_unit` target |

### Lattice ECP5 Synthesis, Compositional `yosys equiv` & Simulation

- **Verilator `-Wall`:** 5 top modules lint-clean (`tt_um_physproof_guard`, `pp_pmp_firewall`, `pp_pmp_firewall8`, `pp_custom0_dec`, `pp_landauer_counter`).
- **Icarus Verilog Testbench (`rtl/tb_physproof_soc.v`):** `8/8` emitted Verilog hardware gate tests pass (`RTL_TB_OK`).
- **Yosys Formal Equivalence (`yosys equiv`):** **`8/8` modules `proved_equiv`** (including compositional hierarchical proofs for `pp_landauer_counter`, `pp_pmp_firewall`, and `pp_pmp_firewall8`).

| Emitted Verilog Module | ECP5 `LUT4` | `CCU2C` | `TRELLIS_FF` | `MULT18X18D` | Total Cells | `yosys equiv` |
|---|---:|---:|---:|---:|---:|:---:|
| `pp_vault_gate` | 87 | 26 | 0 | 0 | 114 | `proved_equiv` |
| `pp_pmp_lock_byte` | 8 | 0 | 0 | 0 | 8 | `proved_equiv` |
| `pp_custom0_dec` | 18 | 0 | 0 | 0 | 24 | `proved_equiv` |
| `pp_popcount8` | 23 | 0 | 0 | 0 | 39 | `proved_equiv` |
| `pp_landauer_counter` | 590 | 8 | 0 | 0 | 924 | `proved_equiv` *(compositional)* |
| `pp_pmp_firewall` | 863 | 248 | 0 | 0 | 1,372 | `proved_equiv` *(compositional)* |
| `pp_pmp_firewall8` | 1,664 | 476 | 0 | 0 | 2,460 | `proved_equiv` *(compositional)* |
| `pp_mac61_unit` | 892 | 370 | 0 | 16 | 1,850 | TB + Lean bit-exact |
| `tt_um_physproof_guard` | 33 | 131 | 62 | 4 | 236 | SKY130A DRC/LVS clean |

*(Note: `pp_pmp_entry` is also proved `proved_equiv` standalone as the 8th `yosys equiv` module used inside `pp_pmp_firewall` and `pp_pmp_firewall8`.)*

---

## Honest Silicon Trust Boundary (`SiliconScopeLedger`)

`PhysProofSoC/SiliconScopeLedger.lean` compiles an audited 10-entry trust ledger (`SOC-001`..`SOC-010`) and a **13-edge Theory↔OS↔Silicon traceability chain** directly into Lean, making every verification boundary explicit:

| Epistemic Tier | Ledger Entries | What Is Covered & How It Is Checked |
|---|---|---|
| **Tier 1 · Lean 4 Kernel Proved** | `SOC-001`..`SOC-006`, `SOC-009`, `SOC-010` | Exact emitted IR gate ASTs (`pp_vault_gate`, `pp_pmp_lock_byte`, `pp_custom0_dec`), constant-time $\mathbb{F}_{2^{61}-1}$ MAC equivalence (`hwMac61_eq_wcMac61`), Landauer erasure bounds & `pp.zeroize` trap/popcount semantics, 4-phase RTL refinement to `LeanOS.Stage3Isa.stepStage3`, 8-entry PMP lock immutability, Sv39 Page Fault vs. Vault PMP Access Fault separation, and cycle-accurate wire-level Vault noninterference (`0 sorryAx`, `0 ofReduceBool`, 11 `nanoda_lib` Wasm closures). |
| **Tier 2 · Gate Equivalence Checked** | `SOC-007` | Emitted Verilog-2005 (`rtl/physproof_soc.v`) vs. Yosys synthesized gate netlists across 8 compositional modules via SAT equivalence (`yosys equiv` — outside the Lean kernel). |
| **Tier 3 · Explicit Physical TCB** | `SOC-008` | OpenROAD/LibreLane placement & routing, SKY130A / ECP5 foundry lithography and transistor physics, analog ring-oscillator TRNG entropy (requires NIST SP 800-90B validation on real silicon), and analog EM/DPA power side channels — explicitly **outside formal proof** and validated empirically via DRC/LVS/STA and hardware test. |

---

## Reproduce & Run the Gatekeeper Loop

### Prerequisites
- **Lean 4 (`v4.36.0`)** via [`elan`](https://github.com/leanprover/elan) *(zero Mathlib — builds locally in seconds)*
- **Rust (`stable`)** with `wasm32-unknown-unknown` target (`rustup target add wasm32-unknown-unknown`)
- **Python 3.10+**
- *(Optional, Linux/CI)* `verilator`, `iverilog`, `yosys`, `wasm-opt` (Binaryen), and `librelane==3.0.17` for full open-silicon EDA & SKY130A GDSII hardening.

### Build, Emit & Verify

```bash
# 1. Build all zero-Mathlib Lean 4 proofs & the Verilog/manifest emitter
lake build

# 2. Emit Verilog-2005 (rtl/physproof_soc.v), 10 verified ROMs & ledger manifest
lake exe emit_soc

# 3. Run unit tests & build #![no_std] Rust -> Wasm cycle-accurate RTL twin
(cd crates/soc-wasm && cargo test && cargo build --target wasm32-unknown-unknown --release)

# 4. Run full deterministic gatekeeper (Lean build + 31 #print axioms + 9/9 killed mutants + Wasm + EDA)
python3 scripts/soc_loop.py --out build/soc.json
```

### Repository Layout

```text
physproof-soc/
├── PhysProofSoC/
│   ├── RtlIr.lean                 # Typed BitVec RTL IR, evalExpr semantics & Verilog-2005 emitter
│   ├── Mac61Tile.lean             # Constant-time F_{2^61-1} Wegman-Carter MAC proofs
│   ├── LandauerTile.lean          # Hardware bit-erasure (0xBC0) & toggle (0xBC1) telemetry proofs
│   ├── SocCore.lean               # Deterministic 4-phase Stage-3 RV64IMW + Sv39 + 8-PMP + custom-0 FSM
│   ├── RefinementProof.lean       # End-to-end ISA refinement, Sv39/PMP separation & wire noninterference
│   ├── BootVerification.lean      # Pure-kernel RTL boot proofs for all 10 verified ROMs
│   ├── SiliconScopeLedger.lean    # 3-tier epistemic trust ledger (SOC-001..010) & 13-edge chain
│   ├── EmitMain.lean              # Deterministic Verilog-2005, ROM & ledger JSON emitter
│   └── Mutants/                   # 9 mandatory failing adversarial hardware bug proofs
├── rtl/
│   ├── physproof_soc.v            # Emitted synthesizable Verilog-2005 (10 modules)
│   └── tb_physproof_soc.v         # Deterministic Icarus Verilog / Verilator testbench (8 tests)
├── crates/soc-wasm/               # #![no_std] Rust -> wasm32-unknown-unknown cycle-accurate RTL twin
├── eda/sky130_guard.json          # LibreLane 3.0.17 SKY130A RTL-to-GDSII signoff configuration
├── scripts/
│   ├── soc_loop.py                # Deterministic end-to-end verification & live telemetry gatekeeper
│   └── extract_sky130_ppls.py     # Real OpenROAD DEF/LEF -> PPLS v1 binary (/soc-die.bin) extractor
├── formalization.yaml             # Ecosystem formalization metadata (v0.4)
└── CHANGELOG.md                   # Keep a Changelog 1.1.0 release history
```

---

## PhysProof Ecosystem

| Repository | Layer | Description |
|---|---|---|
| [**mischa-thisness/PhysProof**](https://github.com/mischa-thisness/PhysProof) | Mathematical Physics & Foundations | Lean 4 + Mathlib corpus for information thermodynamics, Landauer erasure, quantum information, and metatheory (13 modules traced directly into `physproof-soc`). |
| [**mischa-thisness/lean-os**](https://github.com/mischa-thisness/lean-os) | Verified ISA & Microkernel | Zero-Mathlib Lean 4 RV64GC ISA, Stage-1/2/3 microkernel, live Sv39 MMU, and multi-block $\mathbb{F}_{2^{61}-1}$ ITS cryptography refined directly by `physproof-soc`. |
| [**mischa-thisness/physproof-soc**](https://github.com/mischa-thisness/physproof-soc) | **Proof-to-Transistor Silicon** | This repository — Lean 4 RTL IR, Stage-3 RISC-V SoC refinement, Verilog-2005, `soc.wasm`, ECP5 & SKY130A GDSII. |
| [**mischa-thisness/physproof-live**](https://github.com/mischa-thisness/physproof-live) | Live Verification Observatory | Bare-metal Rust `no_std` Wasm + 240Hz GPU-composited observatory & `nanoda_lib` browser proof verifier live at [**physproof.thisness.us**](https://physproof.thisness.us). |

---

## AI Authorship & Provenance

This repository is directed and maintained by **Mischa** ([`mischa-thisness`](https://github.com/mischa-thisness)) and developed collaboratively with **Gemini** via **Google Antigravity** (recorded in [`formalization.yaml`](formalization.yaml)).

- **Human Direction:** Mischa directs the non-speculative 4-phase RTL microarchitecture, Stage-3 Sv39 + 8-entry PMP defense-in-depth design, verified `custom-0` ISA extensions, `SiliconScopeLedger` epistemic honesty tiers, and adversarial hardware mutant gates.
- **Machine-Checked Verification:** Every proof claim is mechanically verified by the **Lean 4 (`v4.36.0`) kernel** (`0 sorryAx`, `0 Lean.ofReduceBool`, `0` custom axioms), cross-checked against **9/9 killed hardware mutants**, independently re-verified in browser Wasm via **`nanoda_lib 0.4.33`**, and validated through **Verilator**, **Icarus Verilog**, **Yosys (`8/8 equiv` + ECP5)**, and **LibreLane 3.0.17 SKY130A DRC/LVS/STA** on every CI run.

---

## Metadata, Changelog & License

- Formalization manifest (`v0.4`): [formalization.yaml](formalization.yaml)
- Release history: [CHANGELOG.md](CHANGELOG.md)
- License: [MIT](LICENSE)
