import LeanOS.BootProof
import LeanOS.Microkernel
import LeanOS.Stage3Sv39Ipc
import PhysProofSoC.RtlIr
import PhysProofSoC.BootVerification
import PhysProofSoC.SiliconScopeLedger

/-!
# PhysProofSoC.EmitMain — Deterministic Verilog-2005 & Verified ROM Emitter (`lake exe emit_soc`)

Emits:
1. `rtl/physproof_soc.v` — Complete synthesizable Verilog-2005 containing the verified IR
   submodules (`pp_vault_gate`, `pp_pmp_lock_byte`, `pp_mac61_unit`, `pp_custom0_dec`),
   `pp_popcount8`, `pp_landauer_counter`, `pp_pmp_entry`, `pp_pmp_firewall` (4-entry),
   `pp_pmp_firewall8` (Stage-3 8-entry priority firewall), and the compact Tiny Tapeout
   SKY130A wrapper `tt_um_physproof_guard`.
2. `build/roms_manifest.json` — Exact 32-bit machine words for all 10 verified ROMs directly
   from Lean (`bootBaselineRom`..`bootStage3SuperoptRom`, `socTileSelfTestRom`, `custom0SelfTestRom`).
3. `build/ledger.json` — Compile-time `SiliconScopeLedger` (`v01Ledger`, 10 entries) and the
   unified 13-edge Theory <-> OS <-> Silicon chain (`theoremToSiliconChain`).
-/

open PhysProofSoC.RtlIr
open PhysProofSoC.BootVerification
open PhysProofSoC.SiliconScopeLedger
open LeanOS.BootProof
open LeanOS.Microkernel
open LeanOS.Stage3Sv39Ipc

private def u32Hex (w : BitVec 32) : String :=
  let digits := #['0','1','2','3','4','5','6','7','8','9','a','b','c','d','e','f']
  let n := w.toNat
  let rec go : Nat → Nat → List Char → String
    | 0, _, acc => String.ofList acc
    | k + 1, v, acc => go k (v / 16) (digits[v % 16]! :: acc)
  go 8 n []

private def wordsToJsonArray (ws : List (BitVec 32)) : String :=
  "[" ++ String.intercalate "," (ws.map fun w => s!"\"0x{u32Hex w}\"") ++ "]"

private def bytesToHexArray (bs : List (BitVec 8)) : String :=
  "[" ++ String.intercalate "," (bs.map fun b => toString b.toNat) ++ "]"

private def landauerAndFirewallVerilog : String := "
// =============================================================================
// PhysProof-SoC v0.1 — 8-Bit Balanced Popcount Cell & 64-Bit Landauer Counter
// Balanced 8x8 tree cuts critical path ~8x vs serial chain and enables
// compositional hierarchical `yosys equiv` verification.
// Matches PhysProofSoC.LandauerTile (bitErasures <= bitToggles <= 64).
// =============================================================================
module pp_popcount8 (
    input  wire [7:0] x,
    output wire [3:0] count
);
    wire [1:0] s0 = {1'b0, x[0]} + {1'b0, x[1]};
    wire [1:0] s1 = {1'b0, x[2]} + {1'b0, x[3]};
    wire [1:0] s2 = {1'b0, x[4]} + {1'b0, x[5]};
    wire [1:0] s3 = {1'b0, x[6]} + {1'b0, x[7]};
    wire [2:0] q0 = {1'b0, s0} + {1'b0, s1};
    wire [2:0] q1 = {1'b0, s2} + {1'b0, s3};
    assign count  = {1'b0, q0} + {1'b0, q1};
endmodule

module pp_landauer_counter (
    input  wire [63:0] old_val,
    input  wire [63:0] new_val,
    output wire [6:0]  erasure_delta,
    output wire [6:0]  toggle_delta
);
    wire [63:0] erased_bits  = old_val & (~new_val);
    wire [63:0] toggled_bits = old_val ^ new_val;

    wire [3:0] e0, e1, e2, e3, e4, e5, e6, e7;
    wire [3:0] t0, t1, t2, t3, t4, t5, t6, t7;

    pp_popcount8 u_e0 (.x(erased_bits[7:0]),   .count(e0));
    pp_popcount8 u_e1 (.x(erased_bits[15:8]),  .count(e1));
    pp_popcount8 u_e2 (.x(erased_bits[23:16]), .count(e2));
    pp_popcount8 u_e3 (.x(erased_bits[31:24]), .count(e3));
    pp_popcount8 u_e4 (.x(erased_bits[39:32]), .count(e4));
    pp_popcount8 u_e5 (.x(erased_bits[47:40]), .count(e5));
    pp_popcount8 u_e6 (.x(erased_bits[55:48]), .count(e6));
    pp_popcount8 u_e7 (.x(erased_bits[63:56]), .count(e7));

    pp_popcount8 u_t0 (.x(toggled_bits[7:0]),   .count(t0));
    pp_popcount8 u_t1 (.x(toggled_bits[15:8]),  .count(t1));
    pp_popcount8 u_t2 (.x(toggled_bits[23:16]), .count(t2));
    pp_popcount8 u_t3 (.x(toggled_bits[31:24]), .count(t3));
    pp_popcount8 u_t4 (.x(toggled_bits[39:32]), .count(t4));
    pp_popcount8 u_t5 (.x(toggled_bits[47:40]), .count(t5));
    pp_popcount8 u_t6 (.x(toggled_bits[55:48]), .count(t6));
    pp_popcount8 u_t7 (.x(toggled_bits[63:56]), .count(t7));

    wire [4:0] es0 = {1'b0, e0} + {1'b0, e1};
    wire [4:0] es1 = {1'b0, e2} + {1'b0, e3};
    wire [4:0] es2 = {1'b0, e4} + {1'b0, e5};
    wire [4:0] es3 = {1'b0, e6} + {1'b0, e7};
    wire [5:0] eq0 = {1'b0, es0} + {1'b0, es1};
    wire [5:0] eq1 = {1'b0, es2} + {1'b0, es3};
    assign erasure_delta = {1'b0, eq0} + {1'b0, eq1};

    wire [4:0] ts0 = {1'b0, t0} + {1'b0, t1};
    wire [4:0] ts1 = {1'b0, t2} + {1'b0, t3};
    wire [4:0] ts2 = {1'b0, t4} + {1'b0, t5};
    wire [4:0] ts3 = {1'b0, t6} + {1'b0, t7};
    wire [5:0] tq0 = {1'b0, ts0} + {1'b0, ts1};
    wire [5:0] tq1 = {1'b0, ts2} + {1'b0, ts3};
    assign toggle_delta = {1'b0, tq0} + {1'b0, tq1};
endmodule

// =============================================================================
// PhysProof-SoC v0.1 — Single PMP Entry Matcher & 4-Entry Priority Firewall
// Modularized for compositional `yosys equiv`; matches LeanOS.Rv64.pmpAllowRaw.
// =============================================================================
module pp_pmp_entry (
    input  wire [7:0]  cfg,
    input  wire [63:0] prev_addr,
    input  wire [63:0] cur_addr,
    input  wire [63:0] pa,
    output wire        matched
);
    wire [1:0]  amode = cfg[4:3];
    wire        napot_all = ((cur_addr & 64'h001FFFFFFFFFFFFF) == 64'h001FFFFFFFFFFFFF);
    wire [63:0] napot_mask = ((cur_addr ^ (cur_addr + 64'd1)) << 2) | 64'd3;
    wire        napot_hit  = napot_all ? 1'b1 : (((pa ^ (cur_addr << 2)) & (~napot_mask)) == 64'd0);
    wire        tor_hit    = ((prev_addr << 2) <= pa) && (pa < (cur_addr << 2));
    wire        na4_hit    = (((pa ^ (cur_addr << 2)) & (~64'd3)) == 64'd0);

    assign matched =
        (amode == 2'd0) ? 1'b0 :
        (amode == 2'd1) ? tor_hit :
        (amode == 2'd2) ? na4_hit :
                          napot_hit;
endmodule

module pp_pmp_firewall (
    input  wire [1:0]  priv_mode,
    input  wire [63:0] pmpcfg0,
    input  wire [63:0] pmpaddr0,
    input  wire [63:0] pmpaddr1,
    input  wire [63:0] pmpaddr2,
    input  wire [63:0] pmpaddr3,
    input  wire [63:0] paddr,
    input  wire [7:0]  access_mask,
    output wire        allow_out,
    output wire [3:0]  lock_bits
);
    wire [7:0] cfg0 = pmpcfg0[7:0];
    wire [7:0] cfg1 = pmpcfg0[15:8];
    wire [7:0] cfg2 = pmpcfg0[23:16];
    wire [7:0] cfg3 = pmpcfg0[31:24];
    assign lock_bits = {cfg3[7], cfg2[7], cfg1[7], cfg0[7]};

    wire m0, m1, m2, m3;
    pp_pmp_entry u_e0 (.cfg(cfg0), .prev_addr(64'd0),    .cur_addr(pmpaddr0), .pa(paddr), .matched(m0));
    pp_pmp_entry u_e1 (.cfg(cfg1), .prev_addr(pmpaddr0), .cur_addr(pmpaddr1), .pa(paddr), .matched(m1));
    pp_pmp_entry u_e2 (.cfg(cfg2), .prev_addr(pmpaddr1), .cur_addr(pmpaddr2), .pa(paddr), .matched(m2));
    pp_pmp_entry u_e3 (.cfg(cfg3), .prev_addr(pmpaddr2), .cur_addr(pmpaddr3), .pa(paddr), .matched(m3));

    wire a0 = ((priv_mode == 2'd3) && (cfg0[7] == 1'b0)) ? 1'b1 : ((cfg0 & access_mask) == access_mask);
    wire a1 = ((priv_mode == 2'd3) && (cfg1[7] == 1'b0)) ? 1'b1 : ((cfg1 & access_mask) == access_mask);
    wire a2 = ((priv_mode == 2'd3) && (cfg2[7] == 1'b0)) ? 1'b1 : ((cfg2 & access_mask) == access_mask);
    wire a3 = ((priv_mode == 2'd3) && (cfg3[7] == 1'b0)) ? 1'b1 : ((cfg3 & access_mask) == access_mask);

    assign allow_out =
        m0 ? a0 :
        m1 ? a1 :
        m2 ? a2 :
        m3 ? a3 :
             (priv_mode == 2'd3);
endmodule

// =============================================================================
// PhysProof-SoC v0.2 — Stage-3 8-Entry Priority Hardware PMP Firewall
// Matches LeanOS.Stage3Isa.pmpAllow8Raw over 8x pp_pmp_entry (`pmp0..pmp7`).
// Compositional `yosys equiv` checks `pp_pmp_firewall8` blackboxing `=pp_pmp_entry`.
// =============================================================================
module pp_pmp_firewall8 (
    input  wire [1:0]  priv_mode,
    input  wire [63:0] pmpcfg0,
    input  wire [63:0] pmpaddr0,
    input  wire [63:0] pmpaddr1,
    input  wire [63:0] pmpaddr2,
    input  wire [63:0] pmpaddr3,
    input  wire [63:0] pmpaddr4,
    input  wire [63:0] pmpaddr5,
    input  wire [63:0] pmpaddr6,
    input  wire [63:0] pmpaddr7,
    input  wire [63:0] paddr,
    input  wire [7:0]  access_mask,
    output wire        allow_out,
    output wire [7:0]  lock_bits
);
    wire [7:0] cfg0 = pmpcfg0[7:0];
    wire [7:0] cfg1 = pmpcfg0[15:8];
    wire [7:0] cfg2 = pmpcfg0[23:16];
    wire [7:0] cfg3 = pmpcfg0[31:24];
    wire [7:0] cfg4 = pmpcfg0[39:32];
    wire [7:0] cfg5 = pmpcfg0[47:40];
    wire [7:0] cfg6 = pmpcfg0[55:48];
    wire [7:0] cfg7 = pmpcfg0[63:56];
    assign lock_bits = {cfg7[7], cfg6[7], cfg5[7], cfg4[7], cfg3[7], cfg2[7], cfg1[7], cfg0[7]};

    wire m0, m1, m2, m3, m4, m5, m6, m7;
    pp_pmp_entry u_e0 (.cfg(cfg0), .prev_addr(64'd0),    .cur_addr(pmpaddr0), .pa(paddr), .matched(m0));
    pp_pmp_entry u_e1 (.cfg(cfg1), .prev_addr(pmpaddr0), .cur_addr(pmpaddr1), .pa(paddr), .matched(m1));
    pp_pmp_entry u_e2 (.cfg(cfg2), .prev_addr(pmpaddr1), .cur_addr(pmpaddr2), .pa(paddr), .matched(m2));
    pp_pmp_entry u_e3 (.cfg(cfg3), .prev_addr(pmpaddr2), .cur_addr(pmpaddr3), .pa(paddr), .matched(m3));
    pp_pmp_entry u_e4 (.cfg(cfg4), .prev_addr(pmpaddr3), .cur_addr(pmpaddr4), .pa(paddr), .matched(m4));
    pp_pmp_entry u_e5 (.cfg(cfg5), .prev_addr(pmpaddr4), .cur_addr(pmpaddr5), .pa(paddr), .matched(m5));
    pp_pmp_entry u_e6 (.cfg(cfg6), .prev_addr(pmpaddr5), .cur_addr(pmpaddr6), .pa(paddr), .matched(m6));
    pp_pmp_entry u_e7 (.cfg(cfg7), .prev_addr(pmpaddr6), .cur_addr(pmpaddr7), .pa(paddr), .matched(m7));

    wire a0 = ((priv_mode == 2'd3) && (cfg0[7] == 1'b0)) ? 1'b1 : ((cfg0 & access_mask) == access_mask);
    wire a1 = ((priv_mode == 2'd3) && (cfg1[7] == 1'b0)) ? 1'b1 : ((cfg1 & access_mask) == access_mask);
    wire a2 = ((priv_mode == 2'd3) && (cfg2[7] == 1'b0)) ? 1'b1 : ((cfg2 & access_mask) == access_mask);
    wire a3 = ((priv_mode == 2'd3) && (cfg3[7] == 1'b0)) ? 1'b1 : ((cfg3 & access_mask) == access_mask);
    wire a4 = ((priv_mode == 2'd3) && (cfg4[7] == 1'b0)) ? 1'b1 : ((cfg4 & access_mask) == access_mask);
    wire a5 = ((priv_mode == 2'd3) && (cfg5[7] == 1'b0)) ? 1'b1 : ((cfg5 & access_mask) == access_mask);
    wire a6 = ((priv_mode == 2'd3) && (cfg6[7] == 1'b0)) ? 1'b1 : ((cfg6 & access_mask) == access_mask);
    wire a7 = ((priv_mode == 2'd3) && (cfg7[7] == 1'b0)) ? 1'b1 : ((cfg7 & access_mask) == access_mask);

    assign allow_out =
        m0 ? a0 :
        m1 ? a1 :
        m2 ? a2 :
        m3 ? a3 :
        m4 ? a4 :
        m5 ? a5 :
        m6 ? a6 :
        m7 ? a7 :
             (priv_mode == 2'd3);
endmodule

// =============================================================================
// PhysProof-SoC v0.1 — Compact Tiny Tapeout Tile Wrapper (SKY130 / IHP SG13G2)
// Exposes verified pp_vault_gate + 4x pp_pmp_lock_byte + shift-loaded pp_mac61_unit
// over the standard Tiny Tapeout 8-bit ui_in / uo_out / uio interface.
// =============================================================================
module tt_um_physproof_guard (
    input  wire [7:0] ui_in,
    output wire [7:0] uo_out,
    input  wire [7:0] uio_in,
    output wire [7:0] uio_out,
    output wire [7:0] uio_oe,
    input  wire       ena,
    input  wire       clk,
    input  wire       rst_n
);
    wire rst = ~rst_n;
    reg [7:0]  pmp_cfg_reg;
    reg [63:0] k1_reg;
    reg [63:0] k2_reg;
    reg [63:0] msg_reg;

    wire       pmp_locked;
    wire [7:0] pmp_next_cfg;
    pp_pmp_lock_byte u_lock (
        .old_cfg  (pmp_cfg_reg),
        .new_cfg  (ui_in),
        .locked   (pmp_locked),
        .next_cfg (pmp_next_cfg)
    );

    wire        in_vault;
    wire        vault_ce;
    wire        vault_we;
    wire [63:0] vault_rdata_bus;
    wire        vault_zeroize_en;
    pp_vault_gate u_vgate (
        .priv_mode       (uio_in[1:0]),
        .addr            ({32'h0000_0000, 16'h8000, uio_in[5:2], 12'h008}),
        .is_write        (uio_in[6]),
        .pmp_allow       (uio_in[7]),
        .vault_raw_rdata (64'hA5A5_5A5A_DEADBEEF),
        .zeroize_req     (ui_in[7]),
        .in_vault        (in_vault),
        .vault_ce        (vault_ce),
        .vault_we        (vault_we),
        .vault_rdata_bus (vault_rdata_bus),
        .vault_zeroize_en(vault_zeroize_en)
    );

    wire [63:0] mac_tag;
    wire        mac_ok;
    pp_mac61_unit u_mac61 (
        .k1           (k1_reg),
        .k2           (k2_reg),
        .msg          (msg_reg),
        .expected_tag (64'd307),
        .tag_out      (mac_tag),
        .verify_ok    (mac_ok)
    );

    always @(posedge clk or posedge rst) begin
        if (rst) begin
            pmp_cfg_reg <= 8'h00;
            k1_reg      <= 64'd7;
            k2_reg      <= 64'd13;
            msg_reg     <= 64'd42;
        end else if (ena) begin
            if (uio_in[7:6] == 2'b11) begin
                pmp_cfg_reg <= pmp_next_cfg;
            end else begin
                msg_reg  <= {msg_reg[55:0], ui_in};
            end
        end
    end

    assign uo_out  = {vault_zeroize_en, vault_we, vault_ce, in_vault, pmp_locked, mac_ok, mac_tag[1:0]};
    assign uio_out = vault_rdata_bus[7:0];
    assign uio_oe  = 8'h00;
endmodule
"

private def emitFullVerilog : String :=
  String.intercalate "\n\n"
    [ "// ============================================================================="
    , "// PhysProof-SoC v0.2 — Formally Verified Verilog-2005 Hardware RTL"
    , "// Auto-generated by `lake exe emit_soc` (PhysProofSoC.RtlIr + PhysProofSoC.EmitMain)."
    , "// DO NOT HAND-EDIT: edit Lean 4 IR & re-verify via `python3 scripts/soc_loop.py`."
    , "// ============================================================================="
    , emitVerilogModule pmpVaultGateModule
    , emitVerilogModule pmpLockByteModule
    , emitVerilogModule mac61DatapathModule
    , emitVerilogModule custom0DecoderModule
    , landauerAndFirewallVerilog
    ]

private def emitRomsJson : String :=
  let entries :=
    [ s!"    \"boot_baseline\": \{\"m_rom\": {wordsToJsonArray bootBaselineRom}, \"u_rom\": [], \"dom_b_rom\": [], \"expected_uart\": {bytesToHexArray expectedUartOk}, \"cycles\": 80}"
    , s!"    \"boot_superopt\": \{\"m_rom\": {wordsToJsonArray bootSuperoptRom}, \"u_rom\": [], \"dom_b_rom\": [], \"expected_uart\": {bytesToHexArray expectedUartOk}, \"cycles\": 80}"
    , s!"    \"boot_isolation\": \{\"m_rom\": {wordsToJsonArray bootIsolationRom}, \"u_rom\": {wordsToJsonArray umodeAttackPayload}, \"dom_b_rom\": [], \"expected_uart\": {bytesToHexArray expectedUartPmpOk}, \"cycles\": 256}"
    , s!"    \"boot_isolation_superopt\": \{\"m_rom\": {wordsToJsonArray bootIsolationSuperoptRom}, \"u_rom\": {wordsToJsonArray umodeAttackPayload}, \"dom_b_rom\": [], \"expected_uart\": {bytesToHexArray expectedUartPmpOk}, \"cycles\": 200}"
    , s!"    \"boot_microkernel\": \{\"m_rom\": {wordsToJsonArray bootMicrokernelRom}, \"u_rom\": {wordsToJsonArray umodeMicrokernelPayload}, \"dom_b_rom\": [], \"expected_uart\": {bytesToHexArray PhysProofSoC.BootVerification.expectedUartSysOk}, \"cycles\": 640}"
    , s!"    \"boot_microkernel_superopt\": \{\"m_rom\": {wordsToJsonArray bootMicrokernelSuperoptRom}, \"u_rom\": {wordsToJsonArray umodeMicrokernelPayload}, \"dom_b_rom\": [], \"expected_uart\": {bytesToHexArray PhysProofSoC.BootVerification.expectedUartSysOk}, \"cycles\": 540}"
    , s!"    \"boot_stage3_baseline\": \{\"m_rom\": {wordsToJsonArray bootStage3BaselineRom}, \"u_rom\": {wordsToJsonArray domAPayload}, \"dom_b_rom\": {wordsToJsonArray domBPayload}, \"expected_uart\": {bytesToHexArray expectedUartStage3}, \"cycles\": 1320}"
    , s!"    \"boot_stage3_superopt\": \{\"m_rom\": {wordsToJsonArray bootStage3SuperoptRom}, \"u_rom\": {wordsToJsonArray domAPayload}, \"dom_b_rom\": {wordsToJsonArray domBPayload}, \"expected_uart\": {bytesToHexArray expectedUartStage3}, \"cycles\": 1220}"
    , s!"    \"soc_tile_selftest\": \{\"m_rom\": {wordsToJsonArray socTileSelfTestRom}, \"u_rom\": [], \"dom_b_rom\": [], \"expected_uart\": {bytesToHexArray expectedUartSocOk}, \"cycles\": 168}"
    , s!"    \"custom0_selftest\": \{\"m_rom\": {wordsToJsonArray custom0SelfTestRom}, \"u_rom\": {wordsToJsonArray umodeCustom0AttackPayload}, \"dom_b_rom\": [], \"expected_uart\": {bytesToHexArray expectedUartC0Ok}, \"cycles\": 280}"
    ]
  "{\n  \"schema\": \"physproof-soc-roms/v2\",\n  \"roms\": {\n" ++ String.intercalate ",\n" entries ++ "\n  }\n}\n"

private def jsonEscape (s : String) : String :=
  let s1 := s.replace "\\" "\\\\"
  let s2 := s1.replace "\"" "\\\""
  s2.replace "\n" "\\n"

private def tierToStr : VerificationTier → String
  | .leanKernelProved   => "lean_kernel_proved"
  | .equivalenceChecked => "equivalence_checked"
  | .physicalTcb        => "physical_tcb"

private def optStringToJson : Option String → String
  | none   => "null"
  | some s => s!"\"{jsonEscape s}\""

private def ledgerEntryToJson (e : LedgerEntry) : String :=
  s!"    \{\"id\": \"{jsonEscape e.id}\", \"layer\": \"{jsonEscape e.layer}\", \"claim\": \"{jsonEscape e.claim}\", \"tier\": \"{tierToStr e.tier}\", \"lean_theorem\": \"{jsonEscape e.leanTheorem}\", \"tool_gate\": \"{jsonEscape e.toolGate}\", \"honest_scope\": \"{jsonEscape e.honestScope}\"}"

private def chainEdgeToJson (e : SiliconChainEdge) : String :=
  s!"    \{\"theorem\": \"{jsonEscape e.leanTheorem}\", \"block\": \"{jsonEscape e.block}\", \"label\": \"{jsonEscape e.label}\", \"tier\": \"{tierToStr e.tier}\", \"proof_key\": \"{jsonEscape e.proofKey}\", \"physproof_module\": \"{jsonEscape e.physproofModule}\", \"leanos_module\": \"{jsonEscape e.leanosModule}\", \"pp_tag\": {optStringToJson e.ppTag}, \"primary\": {if e.primary then "true" else "false"}}"

/-- Pure kernel-reducible dot-separated formatter for resolved `Lean.Name` constants. -/
private def nameToDotString : Lean.Name → String
  | .anonymous        => ""
  | .str .anonymous s => s
  | .str p s          => nameToDotString p ++ "." ++ s
  | .num p n          => nameToDotString p ++ "." ++ toString n

/-- Compile-time kernel check that every `leanTheorem` string in `theoremToSiliconChain`
    resolves to an actual declaration in the compiled `PhysProofSoC` environment. -/
private def resolvedChainTheoremNames : List String :=
  [ nameToDotString ``PhysProofSoC.RtlIr.ir_vault_gate_blocks_non_mmode
  , nameToDotString ``PhysProofSoC.RtlIr.ir_pmp_lock_byte_immutable
  , nameToDotString ``PhysProofSoC.Mac61Tile.hwMac61_eq_wcMac61
  , nameToDotString ``PhysProofSoC.LandauerTile.bitErasures_zeroize_exact
  , nameToDotString ``PhysProofSoC.RefinementProof.rtl_inst_refines_stepStage3
  , nameToDotString ``PhysProofSoC.RefinementProof.rtl_cycle_vault_noninterference
  , nameToDotString ``PhysProofSoC.BootVerification.rtl_stage3_superopt_boots_ok
  , nameToDotString ``PhysProofSoC.RefinementProof.rtl_custom0_zeroize_traps_non_mmode
  , nameToDotString ``PhysProofSoC.LandauerTile.bitErasures_le_bitToggles
  , nameToDotString ``PhysProofSoC.LandauerTile.bitErasures_le_64
  , nameToDotString ``PhysProofSoC.LandauerTile.bitToggles_le_64
  , nameToDotString ``PhysProofSoC.LandauerTile.bitErasures_self
  , nameToDotString ``PhysProofSoC.BootVerification.rtl_soc_tile_selftest_passes
  ]

theorem chain_theorems_exist_in_env :
    (theoremToSiliconChain.map fun e => e.leanTheorem) = resolvedChainTheoremNames := by
  decide

private def emitLedgerJson : String :=
  "{\n  \"schema\": \"physproof-soc-ledger/v2\",\n  \"entries\": [\n" ++
  String.intercalate ",\n" (v01Ledger.map ledgerEntryToJson) ++
  "\n  ],\n  \"theorem_to_silicon_chain\": [\n" ++
  String.intercalate ",\n" (theoremToSiliconChain.map chainEdgeToJson) ++
  "\n  ]\n}\n"

def main : IO Unit := do
  IO.FS.createDirAll ⟨"rtl"⟩
  IO.FS.createDirAll ⟨"build"⟩
  IO.FS.writeFile ⟨"rtl/physproof_soc.v"⟩ emitFullVerilog
  IO.FS.writeFile ⟨"build/roms_manifest.json"⟩ emitRomsJson
  IO.FS.writeFile ⟨"build/ledger.json"⟩ emitLedgerJson
  IO.println s!"[emit_soc] Wrote rtl/physproof_soc.v, build/roms_manifest.json (10 verified ROMs), and build/ledger.json ({v01Ledger.length} ledger entries, {theoremToSiliconChain.length} theory-to-silicon edges)"
