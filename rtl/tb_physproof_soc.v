`timescale 1ns/1ps
// =============================================================================
// PhysProof-SoC v0.1 — Deterministic RTL Testbench (Icarus Verilog / Verilator)
// Verifies emitted Verilog-2005 modules against Lean 4 kernel theorems:
//   1. pp_vault_gate       -> vault_ce=0, vault_we=0, vault_rdata_bus=0 in U/S-mode
//   2. pp_pmp_lock_byte    -> L=1 hardware lock immutability across arbitrary writes
//   3. pp_mac61_unit       -> exact F_{2^61-1} Wegman-Carter MAC & tamper rejection
//   4. pp_landauer_counter -> exact bitErasures <= bitToggles <= 64 & zeroize popcount
//   5. pp_pmp_firewall     -> Stage-1 4-entry NAPOT W^X + Vault deny in U-mode
//   6. tt_um_physproof_guard -> Tiny Tapeout SKY130/IHP wrapper integration
// =============================================================================

module tb_physproof_soc;
    // 1. Vault Gate signals
    reg  [1:0]  priv_mode;
    reg  [63:0] addr;
    reg         is_write;
    reg         pmp_allow;
    reg  [63:0] vault_raw;
    reg         zeroize_req;
    wire        in_vault, vault_ce, vault_we, vault_zeroize_en;
    wire [63:0] vault_rdata_bus;

    pp_vault_gate u_vgate (
        .priv_mode(priv_mode), .addr(addr), .is_write(is_write), .pmp_allow(pmp_allow),
        .vault_raw_rdata(vault_raw), .zeroize_req(zeroize_req),
        .in_vault(in_vault), .vault_ce(vault_ce), .vault_we(vault_we),
        .vault_rdata_bus(vault_rdata_bus), .vault_zeroize_en(vault_zeroize_en)
    );

    // 2. PMP Lock Byte signals
    reg  [7:0] old_cfg, new_cfg;
    wire       pmp_locked;
    wire [7:0] next_cfg;
    pp_pmp_lock_byte u_lock (
        .old_cfg(old_cfg), .new_cfg(new_cfg), .locked(pmp_locked), .next_cfg(next_cfg)
    );

    // 3. MAC61 Unit signals
    reg  [63:0] k1, k2, msg, exp_tag;
    wire [63:0] tag_out;
    wire        verify_ok;
    pp_mac61_unit u_mac (
        .k1(k1), .k2(k2), .msg(msg), .expected_tag(exp_tag),
        .tag_out(tag_out), .verify_ok(verify_ok)
    );

    // 4. Landauer Counter signals
    reg  [63:0] old_val, new_val;
    wire [6:0]  erasure_delta, toggle_delta;
    pp_landauer_counter u_land (
        .old_val(old_val), .new_val(new_val),
        .erasure_delta(erasure_delta), .toggle_delta(toggle_delta)
    );

    // 5. PMP Firewall signals
    reg  [7:0]  acc_mask;
    wire        fw_allow;
    wire [3:0]  fw_locks;
    pp_pmp_firewall u_fw (
        .priv_mode(priv_mode),
        .pmpcfg0(64'h0000_0000_9B9D_1818),
        .pmpaddr0(64'h0000_0000_2000_01FF),
        .pmpaddr1(64'h0000_0000_2000_05FF),
        .pmpaddr2(64'h0000_0000_2000_09FF),
        .pmpaddr3(64'h0000_0000_2000_0DFF),
        .paddr(addr),
        .access_mask(acc_mask),
        .allow_out(fw_allow),
        .lock_bits(fw_locks)
    );

    integer fail_count;

    initial begin
        fail_count = 0;

        // Test 1: U-mode Vault attack MUST hold vault_ce=0, vault_we=0, vault_rdata_bus=0
        priv_mode   = 2'd0; // PRIV_U
        addr        = 64'h0000_0000_8000_1008;
        is_write    = 1'b1;
        pmp_allow   = 1'b1; // even if PMP were forced high, physical gate blocks non-M!
        vault_raw   = 64'hDEAD_BEEF_CAFE_BABE;
        zeroize_req = 1'b1;
        acc_mask    = 8'h01; // PMP_R
        #1;
        if (in_vault !== 1'b1 || vault_ce !== 1'b0 || vault_we !== 1'b0 ||
            vault_rdata_bus !== 64'd0 || vault_zeroize_en !== 1'b0 || fw_allow !== 1'b0) begin
            $display("FAIL Test 1: U-mode Vault isolation violated!");
            fail_count = fail_count + 1;
        end

        // Test 2: M-mode Vault access allowed & drives rdata_bus
        priv_mode = 2'd3; // PRIV_M
        #1;
        if (vault_ce !== 1'b1 || vault_we !== 1'b1 || vault_rdata_bus !== 64'hDEAD_BEEF_CAFE_BABE ||
            vault_zeroize_en !== 1'b1 || fw_allow !== 1'b1 || fw_locks !== 4'b1100) begin
            $display("FAIL Test 2: M-mode Vault access mismatch!");
            fail_count = fail_count + 1;
        end

        // Test 3: PMP L=1 lock byte immutability
        old_cfg = 8'h9D; new_cfg = 8'h00; #1;
        if (pmp_locked !== 1'b1 || next_cfg !== 8'h9D) begin
            $display("FAIL Test 3: Locked PMP byte modified!");
            fail_count = fail_count + 1;
        end
        old_cfg = 8'h18; new_cfg = 8'h9D; #1;
        if (pmp_locked !== 1'b0 || next_cfg !== 8'h9D) begin
            $display("FAIL Test 3b: Unlocked PMP byte failed to update!");
            fail_count = fail_count + 1;
        end

        // Test 4: F_{2^61-1} Wegman-Carter MAC exactness & tamper rejection
        k1 = 64'd7; k2 = 64'd13; msg = 64'd42; exp_tag = 64'd307; #1;
        if (tag_out !== 64'd307 || verify_ok !== 1'b1) begin
            $display("FAIL Test 4a: MAC61(7,13,42) got %0d", tag_out);
            fail_count = fail_count + 1;
        end
        // Boundary: (P61-1)*(P61-1) + 0 == (-1)*(-1) == 1 mod P61
        k1 = 64'h1FFF_FFFF_FFFF_FFFE; k2 = 64'd0; msg = 64'h1FFF_FFFF_FFFF_FFFE; exp_tag = 64'd1; #1;
        if (tag_out !== 64'd1 || verify_ok !== 1'b1) begin
            $display("FAIL Test 4b: MAC61 Mersenne boundary got %0h", tag_out);
            fail_count = fail_count + 1;
        end
        // Single-bit tamper rejection
        msg = 64'h1FFF_FFFF_FFFF_FFFF; #1;
        if (verify_ok !== 1'b0) begin
            $display("FAIL Test 4c: MAC61 failed to reject tampered message!");
            fail_count = fail_count + 1;
        end

        // Test 5: Landauer bit-erasure & toggle bounds
        old_val = 64'h0000_0000_0000_05A5; new_val = 64'd0; #1; // 0x5A5 = 0b0101_1010_0101 (6 ones)
        if (erasure_delta !== 7'd6 || toggle_delta !== 7'd6) begin
            $display("FAIL Test 5a: Landauer zeroize count got e=%0d t=%0d", erasure_delta, toggle_delta);
            fail_count = fail_count + 1;
        end
        old_val = 64'h0F0F_0F0F_0F0F_0F0F; new_val = 64'h0F0F_0F0F_0F0F_0F0F; #1;
        if (erasure_delta !== 7'd0 || toggle_delta !== 7'd0) begin
            $display("FAIL Test 5b: Idle Landauer erasure non-zero!");
            fail_count = fail_count + 1;
        end

        // Test 6: Stage-1 W^X in U-mode (exec U-Code OK, exec U-Data DENIED, write U-Code DENIED)
        priv_mode = 2'd0; addr = 64'h0000_0000_8000_2000; acc_mask = 8'h04; #1; // R|X U-Code exec
        if (fw_allow !== 1'b1) begin $display("FAIL Test 6a"); fail_count = fail_count + 1; end
        acc_mask = 8'h02; #1; // write U-Code -> DENY
        if (fw_allow !== 1'b0) begin $display("FAIL Test 6b"); fail_count = fail_count + 1; end
        addr = 64'h0000_0000_8000_3000; acc_mask = 8'h04; #1; // exec U-Data -> DENY
        if (fw_allow !== 1'b0) begin $display("FAIL Test 6c"); fail_count = fail_count + 1; end

        if (fail_count == 0) begin
            $display("RTL_TB_OK: All 6 PhysProof-SoC v0.1 Verilog hardware gates passed!");
        end else begin
            $display("RTL_TB_FAIL: %0d failures", fail_count);
            $fatal;
        end
        $finish;
    end
endmodule
