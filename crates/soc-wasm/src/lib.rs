//! PhysProof-SoC v0.2 — Cycle-Accurate `#![no_std]` Rust/Wasm RTL Twin
//!
//! Bit-for-bit synchronous 4-phase FSM (`fetch -> decode -> exec -> wb`) matching
//! `PhysProofSoC/SocCore.lean` and `LeanOS/Stage3Isa.lean`:
//! - Full RV64IMW + Zicsr + `ecall`/`mret`/`sret`/`wfi`/`fence`/`sfence.vma`
//! - 8-entry hardware-locked priority NAPOT/TOR/NA4 PMP (`pmpaddr0..7`, `pmpcfg0`)
//! - Live 3-level Sv39 MMU (`satp`, S-mode CSRs) separating Page Fault (`mcause=12/13/15`)
//!   from Physical Vault PMP Access Fault (`mcause=1/5/7`)
//! - Verified `custom-0` (`0x0B`) hardware instructions: `pp.mac61` & M-mode-only `pp.zeroize`
//! - Physically `CE`-gated Secret Vault SRAM (`0x8000_1000..0x8000_1FFF`)
//! - 1-cycle hardware Vault Zeroizer (`0x1000_1040`, M-mode MMIO) & F_{2^61-1} MAC61 (`0x1000_1000..0x1000_1028`)
//! - Hardware Landauer bit-erasure (`merasure = 0xBC0`) & toggle (`mtoggle = 0xBC1`) CSRs
//! - 240Hz Logic Analyzer wire ring buffer (56-byte C ABI) for `https://physproof.thisness.us/#soc`

#![cfg_attr(target_arch = "wasm32", no_std)]

#[cfg(target_arch = "wasm32")]
#[panic_handler]
fn panic(_info: &core::panic::PanicInfo) -> ! {
    core::arch::wasm32::unreachable()
}

pub const RESET_PC: u64 = 0x8000_0000;
pub const DRAM_BASE: u64 = 0x8000_0000;
pub const DRAM_SIZE: usize = 0x1_0000; // 64 KB
pub const VAULT_BASE: u64 = 0x8000_1000;
pub const UCODE_BASE: u64 = 0x8000_2000;
pub const DOMA_CODE_BASE: u64 = 0x8000_2000;
pub const DOMB_CODE_BASE: u64 = 0x8000_4000;
pub const STAGE3_PT_BASE: u64 = 0x8000_8000;
pub const UART0_BASE: u64 = 0x1000_0000;

pub const MAC61_BASE: u64 = 0x1000_1000;
pub const MAC61_K1_ADDR: u64 = 0x1000_1000;
pub const MAC61_K2_ADDR: u64 = 0x1000_1008;
pub const MAC61_MSG_ADDR: u64 = 0x1000_1010;
pub const MAC61_TAG_ADDR: u64 = 0x1000_1018;
pub const MAC61_EXP_ADDR: u64 = 0x1000_1020;
pub const MAC61_VERIFY_ADDR: u64 = 0x1000_1028;
pub const VAULT_ZEROIZE_ADDR: u64 = 0x1000_1040;

pub const P61_MASK: u64 = 0x1FFF_FFFF_FFFF_FFFF;

pub const PRIV_U: u8 = 0;
pub const PRIV_S: u8 = 1;
pub const PRIV_M: u8 = 3;

pub const CAUSE_FETCH_FAULT: u64 = 1;
pub const CAUSE_ILLEGAL_INSN: u64 = 2;
pub const CAUSE_LOAD_FAULT: u64 = 5;
pub const CAUSE_STORE_FAULT: u64 = 7;
pub const CAUSE_ECALL_U: u64 = 8;
pub const CAUSE_ECALL_S: u64 = 9;
pub const CAUSE_ECALL_M: u64 = 11;
pub const CAUSE_FETCH_PAGE_FAULT: u64 = 12;
pub const CAUSE_LOAD_PAGE_FAULT: u64 = 13;
pub const CAUSE_STORE_PAGE_FAULT: u64 = 15;

pub const PMP_R: u8 = 0x01;
pub const PMP_W: u8 = 0x02;
pub const PMP_X: u8 = 0x04;
pub const PMP_L: u8 = 0x80;

pub const SATP_MODE_BARE: u64 = 0;
pub const SATP_MODE_SV39: u64 = 8;

pub const PTE_V: u64 = 0x01;
pub const PTE_R: u64 = 0x02;
pub const PTE_W: u64 = 0x04;
pub const PTE_X: u64 = 0x08;
pub const PTE_U: u64 = 0x10;
pub const PTE_A: u64 = 0x40;
pub const PTE_D: u64 = 0x80;

pub const CSR_SSTATUS: u16 = 0x100;
pub const CSR_STVEC: u16 = 0x105;
pub const CSR_SSCRATCH: u16 = 0x140;
pub const CSR_SEPC: u16 = 0x141;
pub const CSR_SCAUSE: u16 = 0x142;
pub const CSR_STVAL: u16 = 0x143;
pub const CSR_SATP: u16 = 0x180;
pub const CSR_MSTATUS: u16 = 0x300;
pub const CSR_MISA: u16 = 0x301;
pub const CSR_MTVEC: u16 = 0x305;
pub const CSR_MEPC: u16 = 0x341;
pub const CSR_MCAUSE: u16 = 0x342;
pub const CSR_MTVAL: u16 = 0x343;
pub const CSR_PMPCFG0: u16 = 0x3A0;
pub const CSR_PMPADDR0: u16 = 0x3B0;
pub const CSR_PMPADDR7: u16 = 0x3B7;
pub const CSR_MCYCLE: u16 = 0xB00;
pub const CSR_MINSTRET: u16 = 0xB02;
pub const CSR_MERASURE: u16 = 0xBC0;
pub const CSR_MTOGGLE: u16 = 0xBC1;

pub const SSTATUS_MASK: u64 = 0x0000_0002_000D_E122;

pub const PHASE_FETCH: u8 = 0;
pub const PHASE_DECODE: u8 = 1;
pub const PHASE_EXEC: u8 = 2;
pub const PHASE_WB: u8 = 3;

const FETCH_OK: u8 = 0;
const FETCH_PAGE_FAULT: u8 = 1;
const FETCH_ACCESS_FAULT: u8 = 2;

pub const WIRE_RING_CAP: usize = 1024;
pub const UART_BUF_CAP: usize = 256;

#[derive(Copy, Clone, PartialEq, Eq)]
enum MemAccess {
    Read,
    Write,
    Exec,
}

impl MemAccess {
    #[inline]
    fn pmp_mask(self) -> u8 {
        match self {
            MemAccess::Read => PMP_R,
            MemAccess::Write => PMP_W,
            MemAccess::Exec => PMP_X,
        }
    }
}

#[derive(Copy, Clone, PartialEq, Eq)]
enum TransResult {
    Ok(u64),
    PageFault,
    AccessFault,
}

/// Constant-time hardware Mersenne-61 reduction matching `PhysProofSoC.Mac61Tile.hwMersenne61Fold`.
#[inline]
pub fn hw_mersenne61_fold(x: u128) -> u64 {
    let lo1 = (x as u64) & P61_MASK;
    let hi1 = (x >> 61) as u64;
    let s1 = lo1.wrapping_add(hi1);
    let lo2 = s1 & P61_MASK;
    let hi2 = s1 >> 61;
    let s2 = lo2.wrapping_add(hi2);
    if s2 >= P61_MASK { s2 - P61_MASK } else { s2 }
}

/// Constant-time hardware Wegman-Carter MAC over F_{2^61-1} matching `hwMac61`.
#[inline]
pub fn hw_mac61(k1: u64, k2: u64, msg: u64) -> u64 {
    let acc = ((k1 & P61_MASK) as u128) * ((msg & P61_MASK) as u128) + ((k2 & P61_MASK) as u128);
    hw_mersenne61_fold(acc)
}

#[inline]
pub fn bit_erasures(old: u64, new: u64) -> u32 {
    (old & !new).count_ones()
}

#[inline]
pub fn bit_toggles(old: u64, new: u64) -> u32 {
    (old ^ new).count_ones()
}

#[inline]
pub fn in_dram(a: u64) -> bool {
    a >= DRAM_BASE && a < DRAM_BASE + (DRAM_SIZE as u64)
}

#[inline]
pub fn in_dram_range(base: u64, width: u64) -> bool {
    let mut i = 0;
    while i < width {
        if !in_dram(base.wrapping_add(i)) {
            return false;
        }
        i += 1;
    }
    true
}

#[inline]
pub fn in_vault(a: u64) -> bool {
    a >= VAULT_BASE && a <= 0x8000_1FFF
}

#[inline]
pub fn in_soc_mmio(a: u64) -> bool {
    a >= MAC61_BASE && a < MAC61_BASE + 0x48
}

#[inline]
pub fn hw_vault_ce(priv_mode: u8, addr: u64, pmp_ok: bool) -> bool {
    priv_mode == PRIV_M && in_vault(addr) && pmp_ok
}

#[inline]
fn is_canonical_sv39(va: u64) -> bool {
    let top = va >> 39;
    if ((va >> 38) & 1) != 0 {
        top == 0x1FF_FFFF
    } else {
        top == 0
    }
}

#[inline]
fn pte_reserved_rw(pte: u64) -> bool {
    (pte & PTE_R) == 0 && (pte & PTE_W) != 0
}

#[inline]
fn pte_is_leaf(pte: u64) -> bool {
    ((pte & (PTE_R | PTE_X)) != 0) && !pte_reserved_rw(pte)
}

#[inline]
fn pte_allows_hw(priv_mode: u8, mstatus_sum: bool, pte: u64, acc: MemAccess) -> bool {
    if (pte & PTE_V) == 0 || pte_reserved_rw(pte) {
        return false;
    }
    if (pte & PTE_A) == 0 {
        return false;
    }
    if acc == MemAccess::Write && (pte & PTE_D) == 0 {
        return false;
    }
    let perm_ok = match acc {
        MemAccess::Read => (pte & PTE_R) != 0,
        MemAccess::Write => (pte & PTE_R) != 0 && (pte & PTE_W) != 0,
        MemAccess::Exec => (pte & PTE_X) != 0,
    };
    let is_u = (pte & PTE_U) != 0;
    let priv_ok = if priv_mode == PRIV_U {
        is_u
    } else if priv_mode == PRIV_S {
        match acc {
            MemAccess::Exec => !is_u,
            MemAccess::Read | MemAccess::Write => mstatus_sum || !is_u,
        }
    } else {
        false
    };
    perm_ok && priv_ok
}

#[inline]
fn napot_match(pmpaddr: u64, paddr: u64) -> bool {
    if (pmpaddr & 0x001F_FFFF_FFFF_FFFF) == 0x001F_FFFF_FFFF_FFFF {
        true
    } else {
        let mask = ((pmpaddr ^ pmpaddr.wrapping_add(1)) << 2) | 3;
        ((paddr ^ (pmpaddr << 2)) & !mask) == 0
    }
}

#[inline]
fn pmp_entry_match(cfg: u8, prev_addr: u64, pmpaddr: u64, paddr: u64) -> bool {
    match (cfg >> 3) & 3 {
        0 => false,
        1 => (prev_addr << 2) <= paddr && paddr < (pmpaddr << 2),
        2 => ((paddr ^ (pmpaddr << 2)) & !3) == 0,
        _ => napot_match(pmpaddr, paddr),
    }
}

#[inline]
fn pmp_check_cfg(priv_mode: u8, cfg: u8, access_mask: u8) -> bool {
    if priv_mode == PRIV_M && (cfg & PMP_L) == 0 {
        true
    } else {
        (cfg & access_mask) == access_mask
    }
}

#[inline]
fn sext(v: u64, bits: u32) -> u64 {
    let shift = 64 - bits;
    (((v << shift) as i64) >> shift) as u64
}

/// 56-byte ABI-stable logic-analyzer wire sample exposed to `physproof.thisness.us/#soc`.
#[repr(C)]
#[derive(Copy, Clone, Default, Debug, PartialEq, Eq)]
pub struct WireSample {
    pub clk: u32,
    pub phase: u8,
    pub priv_mode: u8,
    pub pmp_lock_bits: u8, // all 8 PMP lock bits (pmpcfg0 bytes 0..7)
    pub flags: u8, // bit0:vault_ce, bit1:vault_we, bit2:vault_zeroize, bit3:mac61_active, bit4:uart_valid, bit5:halted, bit6:trapped, bit7:sv39_active
    pub pc: u64,
    pub vault_rdata_bus: u64,
    pub mcause: u64,
    pub merasure: u64,
    pub mtoggle: u64,
    pub ir: u32,
    pub erasure_delta: u16,
    pub toggle_delta: u8,
    pub uart_tx_byte: u8,
}

const _: () = assert!(core::mem::size_of::<WireSample>() == 56);

#[derive(Clone)]
struct ArchState {
    pc: u64,
    regs: [u64; 32],
    pmpcfg0: u64,
    pmpaddr: [u64; 8],
    mstatus: u64,
    mtvec: u64,
    mepc: u64,
    mcause: u64,
    mtval: u64,
    stvec: u64,
    sscratch: u64,
    sepc: u64,
    scause: u64,
    stval: u64,
    satp: u64,
    mcycle: u64,
    mmu_walks: u64,
    priv_mode: u8,
    halted: bool,
    trapped: bool,
}

impl ArchState {
    const fn zeroed() -> Self {
        Self {
            pc: 0,
            regs: [0; 32],
            pmpcfg0: 0,
            pmpaddr: [0; 8],
            mstatus: 0,
            mtvec: 0,
            mepc: 0,
            mcause: 0,
            mtval: 0,
            stvec: 0,
            sscratch: 0,
            sepc: 0,
            scause: 0,
            stval: 0,
            satp: 0,
            mcycle: 0,
            mmu_walks: 0,
            priv_mode: 0,
            halted: false,
            trapped: false,
        }
    }

    const fn new() -> Self {
        Self {
            pc: RESET_PC,
            regs: [0; 32],
            pmpcfg0: 0,
            pmpaddr: [0; 8],
            mstatus: 0x0000_000A_0000_1800,
            mtvec: 0,
            mepc: 0,
            mcause: 0,
            mtval: 0,
            stvec: 0,
            sscratch: 0,
            sepc: 0,
            scause: 0,
            stval: 0,
            satp: 0,
            mcycle: 0,
            mmu_walks: 0,
            priv_mode: PRIV_M,
            halted: false,
            trapped: false,
        }
    }

    #[inline]
    fn r(&self, idx: usize) -> u64 {
        if idx == 0 { 0 } else { self.regs[idx & 31] }
    }

    #[inline]
    fn w(&mut self, idx: usize, v: u64) {
        if idx != 0 {
            self.regs[idx & 31] = v;
        }
    }

    #[inline]
    fn sv39_active(&self) -> bool {
        self.priv_mode != PRIV_M && ((self.satp >> 60) & 0xF) == SATP_MODE_SV39
    }

    #[inline]
    fn bump_walk(&mut self) {
        if self.sv39_active() {
            self.mmu_walks = self.mmu_walks.wrapping_add(1);
        }
    }

    #[inline]
    fn pmp_lock_bits(&self) -> u8 {
        let mut out = 0u8;
        let mut i = 0;
        while i < 8 {
            if (((self.pmpcfg0 >> (i * 8)) as u8) & PMP_L) != 0 {
                out |= 1 << i;
            }
            i += 1;
        }
        out
    }

    fn pmp_allow_priv(&self, priv_mode: u8, paddr: u64, access_mask: u8) -> bool {
        let mut i = 0usize;
        let mut prev_addr = 0u64;
        while i < 8 {
            let cfg = ((self.pmpcfg0 >> (i * 8)) & 0xFF) as u8;
            let cur_addr = self.pmpaddr[i];
            if pmp_entry_match(cfg, prev_addr, cur_addr, paddr) {
                return pmp_check_cfg(priv_mode, cfg, access_mask);
            }
            prev_addr = cur_addr;
            i += 1;
        }
        priv_mode == PRIV_M
    }

    fn pmp_allow_range_priv(&self, priv_mode: u8, base: u64, width: u64, access_mask: u8) -> bool {
        let mut i = 0;
        while i < width {
            if !self.pmp_allow_priv(priv_mode, base.wrapping_add(i), access_mask) {
                return false;
            }
            i += 1;
        }
        true
    }

    fn trap(&mut self, cause: u64, tval: u64) {
        self.mepc = self.pc;
        self.mcause = cause;
        self.mtval = tval;
        if self.mtvec != 0 {
            self.mstatus = (self.mstatus & !0x1800) | ((self.priv_mode as u64) << 11);
            self.priv_mode = PRIV_M;
            self.pc = self.mtvec & !3;
        } else {
            self.trapped = true;
        }
    }

    fn read_csr(&self, csr: u16, merasure: u64, mtoggle: u64) -> u64 {
        match csr {
            CSR_MERASURE => merasure,
            CSR_MTOGGLE => mtoggle,
            CSR_SSTATUS => self.mstatus & SSTATUS_MASK,
            CSR_STVEC => self.stvec,
            CSR_SSCRATCH => self.sscratch,
            CSR_SEPC => self.sepc,
            CSR_SCAUSE => self.scause,
            CSR_STVAL => self.stval,
            CSR_SATP => self.satp,
            CSR_MSTATUS => self.mstatus,
            CSR_MISA => 0x8000_0000_0014_112D,
            CSR_MTVEC => self.mtvec,
            CSR_MEPC => self.mepc,
            CSR_MCAUSE => self.mcause,
            CSR_MTVAL => self.mtval,
            CSR_PMPCFG0 => self.pmpcfg0,
            CSR_PMPADDR0..=CSR_PMPADDR7 => self.pmpaddr[(csr - CSR_PMPADDR0) as usize],
            CSR_MCYCLE | CSR_MINSTRET => self.mcycle,
            _ => 0,
        }
    }

    fn write_csr(&mut self, csr: u16, v: u64) {
        const MASK54: u64 = 0x003F_FFFF_FFFF_FFFF;
        match csr {
            CSR_SSTATUS => {
                self.mstatus = (self.mstatus & !SSTATUS_MASK) | (v & SSTATUS_MASK);
            }
            CSR_STVEC => self.stvec = v,
            CSR_SSCRATCH => self.sscratch = v,
            CSR_SEPC => self.sepc = v,
            CSR_SCAUSE => self.scause = v,
            CSR_STVAL => self.stval = v,
            CSR_MSTATUS => self.mstatus = v,
            CSR_MTVEC => self.mtvec = v,
            CSR_MEPC => self.mepc = v,
            CSR_MCAUSE => self.mcause = v,
            CSR_MTVAL => self.mtval = v,
            CSR_SATP => self.satp = v,
            CSR_PMPCFG0 => {
                let mut merged = 0u64;
                let mut i = 0;
                while i < 8 {
                    let old_b = ((self.pmpcfg0 >> (i * 8)) & 0xFF) as u8;
                    let new_b = ((v >> (i * 8)) & 0xFF) as u8;
                    let res_b = if (old_b & PMP_L) != 0 { old_b } else { new_b };
                    merged |= (res_b as u64) << (i * 8);
                    i += 1;
                }
                self.pmpcfg0 = merged;
            }
            CSR_PMPADDR0..=CSR_PMPADDR7 => {
                let idx = (csr - CSR_PMPADDR0) as usize;
                let cfg_b = ((self.pmpcfg0 >> (idx * 8)) & 0xFF) as u8;
                if (cfg_b & PMP_L) == 0 {
                    self.pmpaddr[idx] = v & MASK54;
                }
            }
            _ => {}
        }
    }
}

/// Complete cycle-accurate `PhysProof-SoC v0.2` instance.
pub struct SocMachine {
    initialized: bool,
    arch: ArchState,
    pending_arch: ArchState,
    mem: [u8; DRAM_SIZE],
    pending_mem_write: Option<(u64, u8, u64)>, // (addr, width_bytes, value)
    phase: u8,
    clk_count: u32,
    ir: u32,
    fetch_status: u8,
    mac_k1: u64,
    mac_k2: u64,
    mac_msg: u64,
    mac_exp: u64,
    pending_mac: [u64; 4],
    merasure: u64,
    mtoggle: u64,
    pending_erasures: u32,
    pending_toggles: u32,
    pending_uart_valid: bool,
    pending_uart_byte: u8,
    uart_buf: [u8; UART_BUF_CAP],
    uart_len: usize,
    wire_ring: [WireSample; WIRE_RING_CAP],
    wire_len: usize,
}

const ZERO_SAMPLE: WireSample = WireSample {
    clk: 0, phase: 0, priv_mode: 0, pmp_lock_bits: 0, flags: 0,
    pc: 0, vault_rdata_bus: 0, mcause: 0, merasure: 0, mtoggle: 0,
    ir: 0, erasure_delta: 0, toggle_delta: 0, uart_tx_byte: 0,
};

impl SocMachine {
    const fn zeroed() -> Self {
        Self {
            initialized: false,
            arch: ArchState::zeroed(),
            pending_arch: ArchState::zeroed(),
            mem: [0; DRAM_SIZE],
            pending_mem_write: None,
            phase: 0,
            clk_count: 0,
            ir: 0,
            fetch_status: FETCH_OK,
            mac_k1: 0,
            mac_k2: 0,
            mac_msg: 0,
            mac_exp: 0,
            pending_mac: [0; 4],
            merasure: 0,
            mtoggle: 0,
            pending_erasures: 0,
            pending_toggles: 0,
            pending_uart_valid: false,
            pending_uart_byte: 0,
            uart_buf: [0; UART_BUF_CAP],
            uart_len: 0,
            wire_ring: [ZERO_SAMPLE; WIRE_RING_CAP],
            wire_len: 0,
        }
    }

    pub const fn new() -> Self {
        Self {
            initialized: true,
            arch: ArchState::new(),
            pending_arch: ArchState::new(),
            mem: [0; DRAM_SIZE],
            pending_mem_write: None,
            phase: PHASE_FETCH,
            clk_count: 0,
            ir: 0,
            fetch_status: FETCH_OK,
            mac_k1: 0,
            mac_k2: 0,
            mac_msg: 0,
            mac_exp: 0,
            pending_mac: [0; 4],
            merasure: 0,
            mtoggle: 0,
            pending_erasures: 0,
            pending_toggles: 0,
            pending_uart_valid: false,
            pending_uart_byte: 0,
            uart_buf: [0; UART_BUF_CAP],
            uart_len: 0,
            wire_ring: [ZERO_SAMPLE; WIRE_RING_CAP],
            wire_len: 0,
        }
    }

    pub fn reset(&mut self) {
        self.initialized = true;
        self.arch = ArchState::new();
        self.pending_arch = ArchState::new();
        self.mem.fill(0);
        self.pending_mem_write = None;
        self.phase = PHASE_FETCH;
        self.clk_count = 0;
        self.ir = 0;
        self.fetch_status = FETCH_OK;
        self.mac_k1 = 0;
        self.mac_k2 = 0;
        self.mac_msg = 0;
        self.mac_exp = 0;
        self.pending_mac = [0; 4];
        self.merasure = 0;
        self.mtoggle = 0;
        self.pending_erasures = 0;
        self.pending_toggles = 0;
        self.pending_uart_valid = false;
        self.pending_uart_byte = 0;
        self.uart_len = 0;
        self.wire_len = 0;
    }

    pub fn load_words(&mut self, base: u64, words: &[u32]) {
        for (i, &w) in words.iter().enumerate() {
            let addr = base.wrapping_add((i as u64) * 4);
            if in_dram_range(addr, 4) {
                let off = (addr - DRAM_BASE) as usize;
                let le = w.to_le_bytes();
                self.mem[off..off + 4].copy_from_slice(&le);
            }
        }
    }

    #[inline]
    fn mem_u8(&self, addr: u64) -> u8 {
        self.mem[(addr - DRAM_BASE) as usize]
    }
    #[inline]
    fn mem_u16(&self, addr: u64) -> u16 {
        let o = (addr - DRAM_BASE) as usize;
        u16::from_le_bytes([self.mem[o], self.mem[o + 1]])
    }
    #[inline]
    fn mem_u32(&self, addr: u64) -> u32 {
        let o = (addr - DRAM_BASE) as usize;
        u32::from_le_bytes([self.mem[o], self.mem[o + 1], self.mem[o + 2], self.mem[o + 3]])
    }
    #[inline]
    fn mem_u64(&self, addr: u64) -> u64 {
        let o = (addr - DRAM_BASE) as usize;
        u64::from_le_bytes([
            self.mem[o], self.mem[o + 1], self.mem[o + 2], self.mem[o + 3],
            self.mem[o + 4], self.mem[o + 5], self.mem[o + 6], self.mem[o + 7],
        ])
    }

    fn write_mem_width(&mut self, addr: u64, width: u8, val: u64) {
        if !in_dram_range(addr, width as u64) {
            return;
        }
        let o = (addr - DRAM_BASE) as usize;
        let bytes = val.to_le_bytes();
        let mut i = 0usize;
        while i < width as usize {
            self.mem[o + i] = bytes[i];
            i += 1;
        }
    }

    /// Live 3-level Sv39 walk + 8-entry PMP defense-in-depth matching `LeanOS.Stage3Isa.translateStage3`.
    fn translate_stage3(&self, arch: &ArchState, va: u64, width: u64, acc: MemAccess) -> TransResult {
        let mode = (arch.satp >> 60) & 0xF;
        let raw = if arch.priv_mode == PRIV_M || mode == SATP_MODE_BARE {
            TransResult::Ok(va)
        } else if mode != SATP_MODE_SV39 {
            TransResult::AccessFault
        } else if !is_canonical_sv39(va) {
            TransResult::PageFault
        } else {
            let mstatus_sum = ((arch.mstatus >> 18) & 1) != 0;
            // Level 2 (1 GB gigapage or pointer to L1)
            let l2_base = (arch.satp & 0x0FFF_FFFF_FFFF) << 12;
            let vpn2 = (va >> 30) & 0x1FF;
            let pte_addr2 = l2_base.wrapping_add(vpn2 << 3);
            if !(arch.pmp_allow_range_priv(PRIV_S, pte_addr2, 8, PMP_R) && in_dram_range(pte_addr2, 8)) {
                TransResult::AccessFault
            } else {
                let pte2 = self.mem_u64(pte_addr2);
                if (pte2 & PTE_V) == 0 || pte_reserved_rw(pte2) {
                    TransResult::PageFault
                } else if pte_is_leaf(pte2) {
                    let ppn = (pte2 >> 10) & 0x0FFF_FFFF_FFFF;
                    if (ppn & 0x3_FFFF) != 0 || !pte_allows_hw(arch.priv_mode, mstatus_sum, pte2, acc) {
                        TransResult::PageFault
                    } else {
                        TransResult::Ok(((ppn << 12) & !0x3FFF_FFFF) | (va & 0x3FFF_FFFF))
                    }
                } else {
                    // Level 1 (2 MB megapage or pointer to L0)
                    let l1_base = ((pte2 >> 10) & 0x0FFF_FFFF_FFFF) << 12;
                    let vpn1 = (va >> 21) & 0x1FF;
                    let pte_addr1 = l1_base.wrapping_add(vpn1 << 3);
                    if !(arch.pmp_allow_range_priv(PRIV_S, pte_addr1, 8, PMP_R) && in_dram_range(pte_addr1, 8)) {
                        TransResult::AccessFault
                    } else {
                        let pte1 = self.mem_u64(pte_addr1);
                        if (pte1 & PTE_V) == 0 || pte_reserved_rw(pte1) {
                            TransResult::PageFault
                        } else if pte_is_leaf(pte1) {
                            let ppn = (pte1 >> 10) & 0x0FFF_FFFF_FFFF;
                            if (ppn & 0x1FF) != 0 || !pte_allows_hw(arch.priv_mode, mstatus_sum, pte1, acc) {
                                TransResult::PageFault
                            } else {
                                TransResult::Ok(((ppn << 12) & !0x1F_FFFF) | (va & 0x1F_FFFF))
                            }
                        } else {
                            // Level 0 (4 KB leaf page)
                            let l0_base = ((pte1 >> 10) & 0x0FFF_FFFF_FFFF) << 12;
                            let vpn0 = (va >> 12) & 0x1FF;
                            let pte_addr0 = l0_base.wrapping_add(vpn0 << 3);
                            if !(arch.pmp_allow_range_priv(PRIV_S, pte_addr0, 8, PMP_R) && in_dram_range(pte_addr0, 8)) {
                                TransResult::AccessFault
                            } else {
                                let pte0 = self.mem_u64(pte_addr0);
                                if (pte0 & PTE_V) == 0 || pte_reserved_rw(pte0) || !pte_is_leaf(pte0) {
                                    TransResult::PageFault
                                } else if !pte_allows_hw(arch.priv_mode, mstatus_sum, pte0, acc) {
                                    TransResult::PageFault
                                } else {
                                    let ppn = (pte0 >> 10) & 0x0FFF_FFFF_FFFF;
                                    TransResult::Ok(((ppn << 12) & !0xFFF) | (va & 0xFFF))
                                }
                            }
                        }
                    }
                }
            }
        };
        match raw {
            TransResult::Ok(pa) => {
                if arch.pmp_allow_range_priv(arch.priv_mode, pa, width, acc.pmp_mask()) {
                    TransResult::Ok(pa)
                } else {
                    TransResult::AccessFault
                }
            }
            fault => fault,
        }
    }

    fn push_sample(&mut self, s: WireSample) {
        let idx = self.wire_len % WIRE_RING_CAP;
        self.wire_ring[idx] = s;
        self.wire_len = self.wire_len.wrapping_add(1);
    }

    pub fn step_cycle(&mut self) -> WireSample {
        let locks = self.arch.pmp_lock_bits();
        let sv39_on = self.arch.sv39_active();
        if self.arch.halted || self.arch.trapped {
            self.clk_count = self.clk_count.wrapping_add(1);
            let mut flags = 0u8;
            if self.arch.halted { flags |= 1 << 5; }
            if self.arch.trapped { flags |= 1 << 6; }
            if sv39_on { flags |= 1 << 7; }
            let sample = WireSample {
                clk: self.clk_count,
                phase: self.phase,
                priv_mode: self.arch.priv_mode,
                pmp_lock_bits: locks,
                flags,
                pc: self.arch.pc,
                vault_rdata_bus: 0,
                mcause: self.arch.mcause,
                merasure: self.merasure,
                mtoggle: self.mtoggle,
                ir: self.ir,
                erasure_delta: 0,
                toggle_delta: 0,
                uart_tx_byte: 0,
            };
            self.push_sample(sample);
            return sample;
        }

        let sample = match self.phase {
            PHASE_FETCH => {
                let (word, fstat, vce) = match self.translate_stage3(&self.arch, self.arch.pc, 4, MemAccess::Exec) {
                    TransResult::PageFault => (0u32, FETCH_PAGE_FAULT, false),
                    TransResult::AccessFault => (0u32, FETCH_ACCESS_FAULT, false),
                    TransResult::Ok(pc_pa) => {
                        if !in_dram_range(pc_pa, 4) {
                            (0u32, FETCH_ACCESS_FAULT, false)
                        } else {
                            let ce = hw_vault_ce(self.arch.priv_mode, pc_pa, true);
                            (self.mem_u32(pc_pa), FETCH_OK, ce)
                        }
                    }
                };
                self.ir = word;
                self.fetch_status = fstat;
                self.phase = PHASE_DECODE;
                self.clk_count = self.clk_count.wrapping_add(1);
                let mut flags = if vce { 1 } else { 0 };
                if sv39_on { flags |= 1 << 7; }
                WireSample {
                    clk: self.clk_count,
                    phase: PHASE_FETCH,
                    priv_mode: self.arch.priv_mode,
                    pmp_lock_bits: locks,
                    flags,
                    pc: self.arch.pc,
                    vault_rdata_bus: if vce { word as u64 } else { 0 },
                    mcause: self.arch.mcause,
                    merasure: self.merasure,
                    mtoggle: self.mtoggle,
                    ir: word,
                    erasure_delta: 0,
                    toggle_delta: 0,
                    uart_tx_byte: 0,
                }
            }
            PHASE_DECODE => {
                self.phase = PHASE_EXEC;
                self.clk_count = self.clk_count.wrapping_add(1);
                WireSample {
                    clk: self.clk_count,
                    phase: PHASE_DECODE,
                    priv_mode: self.arch.priv_mode,
                    pmp_lock_bits: locks,
                    flags: if sv39_on { 1 << 7 } else { 0 },
                    pc: self.arch.pc,
                    vault_rdata_bus: 0,
                    mcause: self.arch.mcause,
                    merasure: self.merasure,
                    mtoggle: self.mtoggle,
                    ir: self.ir,
                    erasure_delta: 0,
                    toggle_delta: 0,
                    uart_tx_byte: 0,
                }
            }
            PHASE_EXEC => {
                let mut next = self.arch.clone();
                let mut pmac = [self.mac_k1, self.mac_k2, self.mac_msg, self.mac_exp];
                let mut pwrite: Option<(u64, u8, u64)> = None;
                let mut vce = false;
                let mut vwe = false;
                let mut vrdata = 0u64;
                let mut vzero = false;
                let mut mac_act = false;
                let mut uvalid = false;
                let mut ubyte = 0u8;
                let mut rd_commit = 0usize;
                let mut extra_e = 0u32;
                let mut extra_t = 0u32;

                next.mcycle = next.mcycle.wrapping_add(1);
                next.bump_walk();

                if self.fetch_status == FETCH_PAGE_FAULT {
                    next.trap(CAUSE_FETCH_PAGE_FAULT, self.arch.pc);
                } else if self.fetch_status == FETCH_ACCESS_FAULT {
                    next.trap(CAUSE_FETCH_FAULT, self.arch.pc);
                } else {
                    let next_pc = self.arch.pc.wrapping_add(4);
                    let w = self.ir;
                    let op = w & 0x7F;
                    let rd = ((w >> 7) & 0x1F) as usize;
                    let f3 = (w >> 12) & 0x7;
                    let rs1 = ((w >> 15) & 0x1F) as usize;
                    let rs2 = ((w >> 20) & 0x1F) as usize;
                    let f7 = (w >> 25) & 0x7F;
                    let imm_i = sext(((w >> 20) & 0xFFF) as u64, 12);
                    let imm_s = sext((((w >> 25) << 5) | ((w >> 7) & 0x1F)) as u64, 12);
                    let imm_b = sext(
                        ((((w >> 31) & 1) << 12)
                            | (((w >> 7) & 1) << 11)
                            | (((w >> 25) & 0x3F) << 5)
                            | (((w >> 8) & 0xF) << 1)) as u64,
                        13,
                    );
                    let imm_u = sext((w & 0xFFFF_F000) as u64, 32);
                    let imm_j = sext(
                        ((((w >> 31) & 1) << 20)
                            | (((w >> 12) & 0xFF) << 12)
                            | (((w >> 20) & 1) << 11)
                            | (((w >> 21) & 0x3FF) << 1)) as u64,
                        21,
                    );

                    match op {
                        0b0001011 => { // Verified custom-0 (0x0B): pp.mac61 & pp.zeroize
                            let fmt = (w >> 25) & 0x3;
                            let rs3 = ((w >> 27) & 0x1F) as usize;
                            if f3 == 0 && fmt == 0 {
                                // pp.mac61 rd, rs1, rs2, rs3
                                let tag = hw_mac61(next.r(rs1), next.r(rs2), next.r(rs3));
                                next.w(rd, tag);
                                next.pc = next_pc;
                                rd_commit = rd;
                                mac_act = true;
                            } else if f3 == 1 && f7 == 0 && rs2 == 0 {
                                // pp.zeroize rd, rs1 (M-mode only; traps mcause=2 in U/S-mode)
                                if next.priv_mode != PRIV_M {
                                    next.trap(CAUSE_ILLEGAL_INSN, w as u64);
                                } else {
                                    let slot = VAULT_BASE.wrapping_add(next.r(rs1) & 0xFF8);
                                    let old_word = self.mem_u64(slot);
                                    let ez = bit_erasures(old_word, 0);
                                    let tz = bit_toggles(old_word, 0);
                                    next.w(rd, ez as u64);
                                    next.pc = next_pc;
                                    rd_commit = rd;
                                    vce = true;
                                    vwe = true;
                                    vzero = true;
                                    extra_e = ez;
                                    extra_t = tz;
                                    pwrite = Some((slot, 8, 0));
                                }
                            } else {
                                next.trap(CAUSE_ILLEGAL_INSN, w as u64);
                            }
                        }
                        0b0001111 => { // FENCE
                            next.pc = next_pc;
                        }
                        0b0110111 => { // LUI
                            next.w(rd, imm_u);
                            next.pc = next_pc;
                            rd_commit = rd;
                        }
                        0b0010111 => { // AUIPC
                            next.w(rd, self.arch.pc.wrapping_add(imm_u));
                            next.pc = next_pc;
                            rd_commit = rd;
                        }
                        0b1101111 => { // JAL
                            next.w(rd, next_pc);
                            next.pc = self.arch.pc.wrapping_add(imm_j);
                            rd_commit = rd;
                        }
                        0b1100111 if f3 == 0 => { // JALR
                            let tgt = next.r(rs1).wrapping_add(imm_i) & !1;
                            next.w(rd, next_pc);
                            next.pc = tgt;
                            rd_commit = rd;
                        }
                        0b1100011 => { // Branches
                            let a = next.r(rs1);
                            let b = next.r(rs2);
                            let take = match f3 {
                                0 => Some(a == b),
                                1 => Some(a != b),
                                4 => Some((a as i64) < (b as i64)),
                                5 => Some((a as i64) >= (b as i64)),
                                6 => Some(a < b),
                                7 => Some(a >= b),
                                _ => None,
                            };
                            match take {
                                Some(t) => next.pc = if t { self.arch.pc.wrapping_add(imm_b) } else { next_pc },
                                None => next.trap(CAUSE_ILLEGAL_INSN, w as u64),
                            }
                        }
                        0b0000011 => { // Loads (with live Sv39 + 8-entry PMP)
                            let va = next.r(rs1).wrapping_add(imm_i);
                            let spec: Option<(u64, bool)> = match f3 {
                                0 => Some((1, true)),
                                4 => Some((1, false)),
                                1 => Some((2, true)),
                                5 => Some((2, false)),
                                2 => Some((4, true)),
                                6 => Some((4, false)),
                                3 => Some((8, false)),
                                _ => None,
                            };
                            match spec {
                                None => next.trap(CAUSE_ILLEGAL_INSN, w as u64),
                                Some((width, signed)) => {
                                    next.bump_walk();
                                    match self.translate_stage3(&next, va, width, MemAccess::Read) {
                                        TransResult::PageFault => next.trap(CAUSE_LOAD_PAGE_FAULT, va),
                                        TransResult::AccessFault => next.trap(CAUSE_LOAD_FAULT, va),
                                        TransResult::Ok(pa) => match width {
                                            1 => {
                                                if pa >= UART0_BASE && pa < UART0_BASE + 8 {
                                                    let b = if pa == UART0_BASE + 5 { 0x60u8 } else { 0u8 };
                                                    let val = if signed { sext(b as u64, 8) } else { b as u64 };
                                                    next.w(rd, val);
                                                    next.pc = next_pc;
                                                    rd_commit = rd;
                                                } else if in_dram(pa) {
                                                    vce = hw_vault_ce(next.priv_mode, pa, true);
                                                    let raw = self.mem_u8(pa);
                                                    let b = if in_vault(pa) && !vce { 0u8 } else { raw };
                                                    vrdata = if vce { raw as u64 } else { 0 };
                                                    let val = if signed { sext(b as u64, 8) } else { b as u64 };
                                                    next.w(rd, val);
                                                    next.pc = next_pc;
                                                    rd_commit = rd;
                                                } else {
                                                    next.trap(CAUSE_LOAD_FAULT, va);
                                                }
                                            }
                                            2 => {
                                                if in_dram_range(pa, 2) {
                                                    vce = hw_vault_ce(next.priv_mode, pa, true);
                                                    let raw = self.mem_u16(pa);
                                                    let u = if in_vault(pa) && !vce { 0u16 } else { raw };
                                                    vrdata = if vce { raw as u64 } else { 0 };
                                                    let val = if signed { sext(u as u64, 16) } else { u as u64 };
                                                    next.w(rd, val);
                                                    next.pc = next_pc;
                                                    rd_commit = rd;
                                                } else {
                                                    next.trap(CAUSE_LOAD_FAULT, va);
                                                }
                                            }
                                            4 => {
                                                if in_dram_range(pa, 4) {
                                                    vce = hw_vault_ce(next.priv_mode, pa, true);
                                                    let raw = self.mem_u32(pa);
                                                    let u = if in_vault(pa) && !vce { 0u32 } else { raw };
                                                    vrdata = if vce { raw as u64 } else { 0 };
                                                    let val = if signed { sext(u as u64, 32) } else { u as u64 };
                                                    next.w(rd, val);
                                                    next.pc = next_pc;
                                                    rd_commit = rd;
                                                } else {
                                                    next.trap(CAUSE_LOAD_FAULT, va);
                                                }
                                            }
                                            _ => { // 8-byte ld
                                                if next.priv_mode == PRIV_M && in_soc_mmio(pa) {
                                                    mac_act = true;
                                                    let val = match pa {
                                                        MAC61_K1_ADDR => self.mac_k1,
                                                        MAC61_K2_ADDR => self.mac_k2,
                                                        MAC61_MSG_ADDR => self.mac_msg,
                                                        MAC61_TAG_ADDR => hw_mac61(self.mac_k1, self.mac_k2, self.mac_msg),
                                                        MAC61_EXP_ADDR => self.mac_exp,
                                                        MAC61_VERIFY_ADDR => {
                                                            if hw_mac61(self.mac_k1, self.mac_k2, self.mac_msg) == self.mac_exp { 1 } else { 0 }
                                                        }
                                                        _ => 0,
                                                    };
                                                    next.w(rd, val);
                                                    next.pc = next_pc;
                                                    rd_commit = rd;
                                                } else if in_dram_range(pa, 8) {
                                                    vce = hw_vault_ce(next.priv_mode, pa, true);
                                                    let raw = self.mem_u64(pa);
                                                    let val = if in_vault(pa) { if vce { raw } else { 0 } } else { raw };
                                                    vrdata = if in_vault(pa) { val } else { 0 };
                                                    next.w(rd, val);
                                                    next.pc = next_pc;
                                                    rd_commit = rd;
                                                } else {
                                                    next.trap(CAUSE_LOAD_FAULT, va);
                                                }
                                            }
                                        },
                                    }
                                }
                            }
                        }
                        0b0100011 => { // Stores (with live Sv39 + 8-entry PMP)
                            let va = next.r(rs1).wrapping_add(imm_s);
                            let v = next.r(rs2);
                            let width_opt: Option<u64> = match f3 {
                                0 => Some(1),
                                1 => Some(2),
                                2 => Some(4),
                                3 => Some(8),
                                _ => None,
                            };
                            match width_opt {
                                None => next.trap(CAUSE_ILLEGAL_INSN, w as u64),
                                Some(width) => {
                                    next.bump_walk();
                                    match self.translate_stage3(&next, va, width, MemAccess::Write) {
                                        TransResult::PageFault => next.trap(CAUSE_STORE_PAGE_FAULT, va),
                                        TransResult::AccessFault => next.trap(CAUSE_STORE_FAULT, va),
                                        TransResult::Ok(pa) => match width {
                                            1 => {
                                                if pa == UART0_BASE {
                                                    uvalid = true;
                                                    ubyte = v as u8;
                                                    next.pc = next_pc;
                                                } else if pa > UART0_BASE && pa < UART0_BASE + 8 {
                                                    next.pc = next_pc;
                                                } else if in_dram(pa) {
                                                    vce = hw_vault_ce(next.priv_mode, pa, true);
                                                    vwe = vce;
                                                    pwrite = Some((pa, 1, v));
                                                    next.pc = next_pc;
                                                } else {
                                                    next.trap(CAUSE_STORE_FAULT, va);
                                                }
                                            }
                                            2 => {
                                                if in_dram_range(pa, 2) {
                                                    vce = hw_vault_ce(next.priv_mode, pa, true);
                                                    vwe = vce;
                                                    pwrite = Some((pa, 2, v));
                                                    next.pc = next_pc;
                                                } else {
                                                    next.trap(CAUSE_STORE_FAULT, va);
                                                }
                                            }
                                            4 => {
                                                if in_dram_range(pa, 4) {
                                                    vce = hw_vault_ce(next.priv_mode, pa, true);
                                                    vwe = vce;
                                                    pwrite = Some((pa, 4, v));
                                                    next.pc = next_pc;
                                                } else {
                                                    next.trap(CAUSE_STORE_FAULT, va);
                                                }
                                            }
                                            _ => { // 8-byte sd
                                                if next.priv_mode == PRIV_M && pa == VAULT_ZEROIZE_ADDR {
                                                    let slot = VAULT_BASE.wrapping_add(v & 0xFF8);
                                                    let old_word = self.mem_u64(slot);
                                                    vce = true;
                                                    vwe = true;
                                                    vzero = true;
                                                    extra_e = bit_erasures(old_word, 0);
                                                    extra_t = bit_toggles(old_word, 0);
                                                    pwrite = Some((slot, 8, 0));
                                                    next.pc = next_pc;
                                                } else if next.priv_mode == PRIV_M && in_soc_mmio(pa) {
                                                    mac_act = true;
                                                    match pa {
                                                        MAC61_K1_ADDR => pmac[0] = v,
                                                        MAC61_K2_ADDR => pmac[1] = v,
                                                        MAC61_MSG_ADDR => pmac[2] = v,
                                                        MAC61_EXP_ADDR => pmac[3] = v,
                                                        _ => {}
                                                    }
                                                    next.pc = next_pc;
                                                } else if in_dram_range(pa, 8) {
                                                    vce = hw_vault_ce(next.priv_mode, pa, true);
                                                    vwe = vce;
                                                    pwrite = Some((pa, 8, v));
                                                    next.pc = next_pc;
                                                } else {
                                                    next.trap(CAUSE_STORE_FAULT, va);
                                                }
                                            }
                                        },
                                    }
                                }
                            }
                        }
                        0b0010011 => { // OP-IMM
                            let a = next.r(rs1);
                            let sh = (w >> 20) & 0x3F;
                            let hi6 = (w >> 26) & 0x3F;
                            let res = match f3 {
                                0 => Some(a.wrapping_add(imm_i)),
                                2 => Some(if (a as i64) < (imm_i as i64) { 1 } else { 0 }),
                                3 => Some(if a < imm_i { 1 } else { 0 }),
                                4 => Some(a ^ imm_i),
                                6 => Some(a | imm_i),
                                7 => Some(a & imm_i),
                                1 if hi6 == 0 => Some(a << sh),
                                5 if hi6 == 0 => Some(a >> sh),
                                5 if hi6 == 0x10 => Some(((a as i64) >> sh) as u64),
                                _ => None,
                            };
                            match res {
                                Some(val) => { next.w(rd, val); next.pc = next_pc; rd_commit = rd; }
                                None => next.trap(CAUSE_ILLEGAL_INSN, w as u64),
                            }
                        }
                        0b0011011 => { // OP-IMM-32 (RV64W: addiw, slliw, srliw, sraiw)
                            let a32 = next.r(rs1) as u32;
                            let sh5 = (w >> 20) & 0x1F;
                            let res = match f3 {
                                0 => Some((a32.wrapping_add(imm_i as u32) as i32 as i64) as u64),
                                1 if f7 == 0x00 => Some(((a32 << sh5) as i32 as i64) as u64),
                                5 if f7 == 0x00 => Some(((a32 >> sh5) as i32 as i64) as u64),
                                5 if f7 == 0x20 => Some((((a32 as i32) >> sh5) as i64) as u64),
                                _ => None,
                            };
                            match res {
                                Some(val) => { next.w(rd, val); next.pc = next_pc; rd_commit = rd; }
                                None => next.trap(CAUSE_ILLEGAL_INSN, w as u64),
                            }
                        }
                        0b0110011 => { // OP (RV64I + RV64M)
                            let a = next.r(rs1);
                            let b = next.r(rs2);
                            let sh = (b & 0x3F) as u32;
                            let res = match (f3, f7) {
                                (0, 0x00) => Some(a.wrapping_add(b)),
                                (0, 0x20) => Some(a.wrapping_sub(b)),
                                (1, 0x00) => Some(a << sh),
                                (2, 0x00) => Some(if (a as i64) < (b as i64) { 1 } else { 0 }),
                                (3, 0x00) => Some(if a < b { 1 } else { 0 }),
                                (4, 0x00) => Some(a ^ b),
                                (5, 0x00) => Some(a >> sh),
                                (5, 0x20) => Some(((a as i64) >> sh) as u64),
                                (6, 0x00) => Some(a | b),
                                (7, 0x00) => Some(a & b),
                                // RV64M
                                (0, 0x01) => Some(a.wrapping_mul(b)),
                                (1, 0x01) => Some((((a as i64 as i128).wrapping_mul(b as i64 as i128)) >> 64) as u64),
                                (2, 0x01) => Some((((a as i64 as i128).wrapping_mul(b as u128 as i128)) >> 64) as u64),
                                (3, 0x01) => Some((((a as u128).wrapping_mul(b as u128)) >> 64) as u64),
                                (4, 0x01) => Some(if b == 0 {
                                    u64::MAX
                                } else if a == (i64::MIN as u64) && b == u64::MAX {
                                    a
                                } else {
                                    ((a as i64) / (b as i64)) as u64
                                }),
                                (5, 0x01) => Some(if b == 0 { u64::MAX } else { a / b }),
                                (6, 0x01) => Some(if b == 0 {
                                    a
                                } else if a == (i64::MIN as u64) && b == u64::MAX {
                                    0
                                } else {
                                    ((a as i64) % (b as i64)) as u64
                                }),
                                (7, 0x01) => Some(if b == 0 { a } else { a % b }),
                                _ => None,
                            };
                            match res {
                                Some(val) => { next.w(rd, val); next.pc = next_pc; rd_commit = rd; }
                                None => next.trap(CAUSE_ILLEGAL_INSN, w as u64),
                            }
                        }
                        0b0111011 => { // OP-32 (RV64W + RV64M *w)
                            let a32 = next.r(rs1) as u32;
                            let b32 = next.r(rs2) as u32;
                            let sh5 = b32 & 0x1F;
                            let res = match (f3, f7) {
                                (0, 0x00) => Some((a32.wrapping_add(b32) as i32 as i64) as u64),
                                (0, 0x20) => Some((a32.wrapping_sub(b32) as i32 as i64) as u64),
                                (1, 0x00) => Some(((a32 << sh5) as i32 as i64) as u64),
                                (5, 0x00) => Some(((a32 >> sh5) as i32 as i64) as u64),
                                (5, 0x20) => Some((((a32 as i32) >> sh5) as i64) as u64),
                                // RV64M *w
                                (0, 0x01) => Some((a32.wrapping_mul(b32) as i32 as i64) as u64),
                                (4, 0x01) => {
                                    let r32: i32 = if b32 == 0 {
                                        -1
                                    } else if (a32 as i32) == i32::MIN && (b32 as i32) == -1 {
                                        a32 as i32
                                    } else {
                                        (a32 as i32) / (b32 as i32)
                                    };
                                    Some((r32 as i64) as u64)
                                }
                                (5, 0x01) => {
                                    let r32: u32 = if b32 == 0 { u32::MAX } else { a32 / b32 };
                                    Some((r32 as i32 as i64) as u64)
                                }
                                (6, 0x01) => {
                                    let r32: i32 = if b32 == 0 {
                                        a32 as i32
                                    } else if (a32 as i32) == i32::MIN && (b32 as i32) == -1 {
                                        0
                                    } else {
                                        (a32 as i32) % (b32 as i32)
                                    };
                                    Some((r32 as i64) as u64)
                                }
                                (7, 0x01) => {
                                    let r32: u32 = if b32 == 0 { a32 } else { a32 % b32 };
                                    Some((r32 as i32 as i64) as u64)
                                }
                                _ => None,
                            };
                            match res {
                                Some(val) => { next.w(rd, val); next.pc = next_pc; rd_commit = rd; }
                                None => next.trap(CAUSE_ILLEGAL_INSN, w as u64),
                            }
                        }
                        0b1110011 => { // SYSTEM / Zicsr / S-mode
                            if w == 0x0000_0073 { // ecall
                                let cause = match next.priv_mode {
                                    PRIV_U => CAUSE_ECALL_U,
                                    PRIV_S => CAUSE_ECALL_S,
                                    _ => CAUSE_ECALL_M,
                                };
                                next.trap(cause, 0);
                            } else if w == 0x1050_0073 { // wfi
                                if next.priv_mode == PRIV_U {
                                    next.trap(CAUSE_ILLEGAL_INSN, w as u64);
                                } else {
                                    next.halted = true;
                                    next.pc = next_pc;
                                }
                            } else if w == 0x3020_0073 { // mret
                                if next.priv_mode != PRIV_M {
                                    next.trap(CAUSE_ILLEGAL_INSN, w as u64);
                                } else {
                                    let mpp = ((next.mstatus >> 11) & 3) as u8;
                                    next.mstatus &= !0x1800;
                                    next.priv_mode = mpp;
                                    next.pc = next.mepc;
                                }
                            } else if w == 0x1020_0073 { // sret
                                if next.priv_mode == PRIV_U {
                                    next.trap(CAUSE_ILLEGAL_INSN, w as u64);
                                } else {
                                    let spp = if ((next.mstatus >> 8) & 1) != 0 { PRIV_S } else { PRIV_U };
                                    next.mstatus &= !0x100;
                                    next.priv_mode = spp;
                                    next.pc = next.sepc;
                                }
                            } else if f3 == 0 && f7 == 0b0001001 && rd == 0 { // sfence.vma
                                if next.priv_mode == PRIV_U {
                                    next.trap(CAUSE_ILLEGAL_INSN, w as u64);
                                } else {
                                    next.pc = next_pc;
                                }
                            } else {
                                let csr = ((w >> 20) & 0xFFF) as u16;
                                let min_priv = ((csr >> 8) & 3) as u8;
                                let ro = ((csr >> 10) & 3) == 3;
                                match f3 {
                                    1 | 5 => { // csrrw / csrrwi
                                        if next.priv_mode < min_priv || ro {
                                            next.trap(CAUSE_ILLEGAL_INSN, w as u64);
                                        } else {
                                            let old = next.read_csr(csr, self.merasure, self.mtoggle);
                                            let nw = if f3 == 1 { next.r(rs1) } else { rs1 as u64 };
                                            next.w(rd, old);
                                            next.write_csr(csr, nw);
                                            next.pc = next_pc;
                                            rd_commit = rd;
                                        }
                                    }
                                    2 | 3 | 6 | 7 => { // csrrs/c / csrrsi/ci
                                        if next.priv_mode < min_priv || (rs1 != 0 && ro) {
                                            next.trap(CAUSE_ILLEGAL_INSN, w as u64);
                                        } else {
                                            let old = next.read_csr(csr, self.merasure, self.mtoggle);
                                            let mask = if f3 == 2 || f3 == 3 { next.r(rs1) } else { rs1 as u64 };
                                            next.w(rd, old);
                                            if rs1 != 0 {
                                                let nv = if f3 == 2 || f3 == 6 { old | mask } else { old & !mask };
                                                next.write_csr(csr, nv);
                                            }
                                            next.pc = next_pc;
                                            rd_commit = rd;
                                        }
                                    }
                                    _ => next.trap(CAUSE_ILLEGAL_INSN, w as u64),
                                }
                            }
                        }
                        _ => next.trap(CAUSE_ILLEGAL_INSN, w as u64),
                    }
                }

                let pc_e = bit_erasures(self.arch.pc, next.pc);
                let pc_t = bit_toggles(self.arch.pc, next.pc);
                let reg_e = if rd_commit == 0 { 0 } else { bit_erasures(self.arch.r(rd_commit), next.r(rd_commit)) };
                let reg_t = if rd_commit == 0 { 0 } else { bit_toggles(self.arch.r(rd_commit), next.r(rd_commit)) };
                let e_delta = pc_e + reg_e + extra_e;
                let t_delta = pc_t + reg_t + extra_t;

                self.pending_arch = next;
                self.pending_mac = pmac;
                self.pending_mem_write = pwrite;
                self.pending_erasures = e_delta;
                self.pending_toggles = t_delta;
                self.pending_uart_valid = uvalid;
                self.pending_uart_byte = ubyte;
                self.phase = PHASE_WB;
                self.clk_count = self.clk_count.wrapping_add(1);

                let mut flags = 0u8;
                if vce { flags |= 1 << 0; }
                if vwe { flags |= 1 << 1; }
                if vzero { flags |= 1 << 2; }
                if mac_act { flags |= 1 << 3; }
                if uvalid { flags |= 1 << 4; }
                if sv39_on { flags |= 1 << 7; }
                WireSample {
                    clk: self.clk_count,
                    phase: PHASE_EXEC,
                    priv_mode: self.arch.priv_mode,
                    pmp_lock_bits: locks,
                    flags,
                    pc: self.arch.pc,
                    vault_rdata_bus: vrdata,
                    mcause: self.arch.mcause,
                    merasure: self.merasure,
                    mtoggle: self.mtoggle,
                    ir: self.ir,
                    erasure_delta: e_delta as u16,
                    toggle_delta: t_delta.min(255) as u8,
                    uart_tx_byte: ubyte,
                }
            }
            _ => { // PHASE_WB
                if let Some((addr, width, val)) = self.pending_mem_write.take() {
                    self.write_mem_width(addr, width, val);
                }
                if self.pending_uart_valid && self.uart_len < UART_BUF_CAP {
                    self.uart_buf[self.uart_len] = self.pending_uart_byte;
                    self.uart_len += 1;
                }
                self.arch = self.pending_arch.clone();
                self.mac_k1 = self.pending_mac[0];
                self.mac_k2 = self.pending_mac[1];
                self.mac_msg = self.pending_mac[2];
                self.mac_exp = self.pending_mac[3];
                self.merasure = self.merasure.wrapping_add(self.pending_erasures as u64);
                self.mtoggle = self.mtoggle.wrapping_add(self.pending_toggles as u64);
                self.phase = PHASE_FETCH;
                self.clk_count = self.clk_count.wrapping_add(1);
                let mut flags = 0u8;
                if self.pending_uart_valid { flags |= 1 << 4; }
                if self.arch.halted { flags |= 1 << 5; }
                if self.arch.trapped { flags |= 1 << 6; }
                if self.arch.sv39_active() { flags |= 1 << 7; }
                WireSample {
                    clk: self.clk_count,
                    phase: PHASE_WB,
                    priv_mode: self.arch.priv_mode,
                    pmp_lock_bits: self.arch.pmp_lock_bits(),
                    flags,
                    pc: self.arch.pc,
                    vault_rdata_bus: 0,
                    mcause: self.arch.mcause,
                    merasure: self.merasure,
                    mtoggle: self.mtoggle,
                    ir: self.ir,
                    erasure_delta: self.pending_erasures as u16,
                    toggle_delta: self.pending_toggles.min(255) as u8,
                    uart_tx_byte: self.pending_uart_byte,
                }
            }
        };

        self.push_sample(sample);
        sample
    }

    pub fn uart_bytes(&self) -> &[u8] {
        &self.uart_buf[..self.uart_len]
    }
    pub fn merasure(&self) -> u64 { self.merasure }
    pub fn mtoggle(&self) -> u64 { self.mtoggle }
    pub fn halted(&self) -> bool { self.arch.halted }
    pub fn trapped(&self) -> bool { self.arch.trapped }
    pub fn mcause(&self) -> u64 { self.arch.mcause }
    pub fn mtval(&self) -> u64 { self.arch.mtval }
    pub fn satp(&self) -> u64 { self.arch.satp }
    pub fn mmu_walks(&self) -> u64 { self.arch.mmu_walks }
    pub fn reg(&self, idx: usize) -> u64 { self.arch.r(idx) }
    pub fn read_mem_u64(&self, addr: u64) -> u64 { self.mem_u64(addr) }
}

// =============================================================================
// C / WebAssembly Exported ABI (`soc.wasm` for https://physproof.thisness.us/#soc)
// =============================================================================

struct SocCell(core::cell::UnsafeCell<SocMachine>);
unsafe impl Sync for SocCell {}

static GLOBAL_SOC: SocCell = SocCell(core::cell::UnsafeCell::new(SocMachine::zeroed()));

fn soc_mut() -> &'static mut SocMachine {
    let s = unsafe { &mut *GLOBAL_SOC.0.get() };
    if !s.initialized {
        s.reset();
    }
    s
}

#[no_mangle]
pub extern "C" fn soc_reset() {
    let s = unsafe { &mut *GLOBAL_SOC.0.get() };
    s.reset();
}

#[no_mangle]
pub extern "C" fn soc_write_word(addr: u64, word: u32) {
    let s = soc_mut();
    s.load_words(addr, &[word]);
}

#[no_mangle]
pub extern "C" fn soc_step_cycles(n: u32) -> u32 {
    let s = soc_mut();
    let mut i = 0;
    while i < n {
        s.step_cycle();
        i += 1;
    }
    s.clk_count
}

#[no_mangle]
pub extern "C" fn soc_uart_ptr() -> *const u8 {
    soc_mut().uart_buf.as_ptr()
}

#[no_mangle]
pub extern "C" fn soc_uart_len() -> usize {
    soc_mut().uart_len
}

#[no_mangle]
pub extern "C" fn soc_wire_ring_ptr() -> *const WireSample {
    soc_mut().wire_ring.as_ptr()
}

#[no_mangle]
pub extern "C" fn soc_wire_ring_len() -> usize {
    let s = soc_mut();
    s.wire_len.min(WIRE_RING_CAP)
}

#[no_mangle]
pub extern "C" fn soc_wire_ring_total() -> usize {
    soc_mut().wire_len
}

#[no_mangle]
pub extern "C" fn soc_wire_sample_stride() -> usize {
    core::mem::size_of::<WireSample>()
}

#[no_mangle]
pub extern "C" fn soc_merasure() -> u64 { soc_mut().merasure }
#[no_mangle]
pub extern "C" fn soc_mtoggle() -> u64 { soc_mut().mtoggle }
#[no_mangle]
pub extern "C" fn soc_pc() -> u64 { soc_mut().arch.pc }
#[no_mangle]
pub extern "C" fn soc_mcause() -> u64 { soc_mut().arch.mcause }
#[no_mangle]
pub extern "C" fn soc_mtval() -> u64 { soc_mut().arch.mtval }
#[no_mangle]
pub extern "C" fn soc_mepc() -> u64 { soc_mut().arch.mepc }
#[no_mangle]
pub extern "C" fn soc_satp() -> u64 { soc_mut().arch.satp }
#[no_mangle]
pub extern "C" fn soc_mmu_walks() -> u64 { soc_mut().arch.mmu_walks }
#[no_mangle]
pub extern "C" fn soc_pmpcfg0() -> u64 { soc_mut().arch.pmpcfg0 }
#[no_mangle]
pub extern "C" fn soc_pmpaddr(idx: u32) -> u64 {
    let s = soc_mut();
    let i = idx as usize;
    if i < 8 { s.arch.pmpaddr[i] } else { 0 }
}
#[no_mangle]
pub extern "C" fn soc_priv_mode() -> u32 { soc_mut().arch.priv_mode as u32 }
#[no_mangle]
pub extern "C" fn soc_phase() -> u32 { soc_mut().phase as u32 }
#[no_mangle]
pub extern "C" fn soc_halted() -> u32 { if soc_mut().arch.halted { 1 } else { 0 } }
#[no_mangle]
pub extern "C" fn soc_trapped() -> u32 { if soc_mut().arch.trapped { 1 } else { 0 } }
#[no_mangle]
pub extern "C" fn soc_reg(idx: u32) -> u64 { soc_mut().arch.r(idx as usize) }
#[no_mangle]
pub extern "C" fn soc_mem_read_u64(addr: u64) -> u64 {
    let s = soc_mut();
    if in_dram_range(addr, 8) { s.mem_u64(addr) } else { 0 }
}
#[no_mangle]
pub extern "C" fn soc_mac61_state(which: u32) -> u64 {
    let s = soc_mut();
    match which {
        0 => s.mac_k1,
        1 => s.mac_k2,
        2 => s.mac_msg,
        3 => hw_mac61(s.mac_k1, s.mac_k2, s.mac_msg),
        4 => s.mac_exp,
        5 => if hw_mac61(s.mac_k1, s.mac_k2, s.mac_msg) == s.mac_exp { 1 } else { 0 },
        _ => 0,
    }
}
#[no_mangle]
pub extern "C" fn soc_mac61_eval(k1: u64, k2: u64, msg: u64) -> u64 { hw_mac61(k1, k2, msg) }

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn mac61_exact_mersenne_boundaries() {
        assert_eq!(hw_mac61(7, 13, 42), 307);
        assert_eq!(hw_mac61(P61_MASK - 1, 0, P61_MASK - 1), 1); // (-1)*(-1) = 1 mod P61
        assert_eq!(hw_mac61(1, 0, 1u64 << 60), 1u64 << 60);
        // 97-bit product > 2^64 folded mod 2^61 - 1 (matches custom0SelfTestRom)
        assert_eq!(hw_mac61((1u64 << 48) + 7, 13, (1u64 << 48) + 42), 0x0031_0008_0000_0133);
    }

    #[test]
    fn landauer_bounds_and_zeroize() {
        let secret = 0xDEAD_BEEF_CAFE_BABEu64;
        assert_eq!(bit_erasures(secret, 0), secret.count_ones());
        assert!(bit_erasures(secret, 0x1234) <= bit_toggles(secret, 0x1234));
        assert_eq!(bit_erasures(secret, secret), 0);
    }

    #[test]
    fn boot_phase1_superopt_and_stage1_attack_zero_vault_ce_in_umode() {
        let superopt_p1: [u32; 12] = [
            0xfff00293, 0x3b029073, 0x3a0fd073, 0x10000537,
            0x04f00593, 0x00b50023, 0x04b00593, 0x00b50023,
            0x00a00593, 0x00b50023, 0x10500073, 0xffdff06f,
        ];
        let mut soc = SocMachine::new();
        soc.load_words(RESET_PC, &superopt_p1);
        for _ in 0..80 {
            soc.step_cycle();
        }
        assert_eq!(soc.uart_bytes(), b"OK\n");
        assert!(soc.halted());
        assert!(!soc.trapped());

        let stage1_superopt: [u32; 44] = [
            0x00002297, 0x34129073, 0x00001297, 0x0a500313,
            0xfe628c23, 0x00000297, 0x05028293, 0x30529073,
            0x200002b7, 0x1ff28293, 0x3b029073, 0x40028293,
            0x3b129073, 0x40028293, 0x3b229073, 0x40028293,
            0x3b329073, 0x4dce92b7, 0xc0c28293, 0x00129293,
            0x3a029073, 0x3002b073, 0x00000293, 0x00000313,
            0x30200073, 0x342022f3, 0xffb28293, 0x02029e63,
            0x10000537, 0x05000593, 0x00b50023, 0x04d00293,
            0x00550023, 0x00b50023, 0x05f00593, 0x00b50023,
            0x04f00593, 0x00b50023, 0x04b00593, 0x00b50023,
            0x00a00593, 0x00b50023, 0x10500073, 0xffdff06f,
        ];
        let u_attack: [u32; 3] = [0xfffff517, 0x00050583, 0xffdff06f];
        soc.reset();
        soc.load_words(RESET_PC, &stage1_superopt);
        soc.load_words(UCODE_BASE, &u_attack);
        let mut saw_umode = false;
        for _ in 0..200 {
            let sample = soc.step_cycle();
            if sample.priv_mode == PRIV_U {
                saw_umode = true;
                assert_eq!(sample.flags & 0b0000_0111, 0, "Vault wire asserted in U-mode!");
                assert_eq!(sample.vault_rdata_bus, 0, "Vault rdata non-zero in U-mode!");
            }
        }
        assert!(saw_umode);
        assert_eq!(soc.uart_bytes(), b"PMP_OK\n");
        assert_eq!(soc.mcause(), CAUSE_LOAD_FAULT);
        assert!(soc.halted());
        assert_eq!(soc.mem_u8(VAULT_BASE), 0xA5);
    }

    #[test]
    fn boot_native_soc_tile_selftest_rom() {
        let mut soc = SocMachine::new();
        let rom: [u32; 38] = [
            0x00001297, 0x5a500313, 0x0062b423,
            0x10001537, 0x00700313, 0x00653023,
            0x00d00313, 0x00653423,
            0x02a00313, 0x00653823,
            0x01853583, 0x02b53023, 0x02853603,
            0x00800313, 0x04653023, 0x0082b383,
            0xbc0026f3, 0xbc102773,
            0x00100313, 0x04661263, 0x04039063,
            0x10000537, 0x05300313, 0x00650023,
            0x04f00313, 0x00650023,
            0x04300313, 0x00650023,
            0x05f00313, 0x00650023,
            0x04f00313, 0x00650023,
            0x04b00313, 0x00650023,
            0x00a00313, 0x00650023,
            0x10500073, 0xffdff06f,
        ];
        soc.load_words(RESET_PC, &rom);
        let mut saw_zeroize = false;
        let mut saw_mac61 = false;
        for _ in 0..168 {
            let s = soc.step_cycle();
            if (s.flags & (1 << 2)) != 0 { saw_zeroize = true; }
            if (s.flags & (1 << 3)) != 0 { saw_mac61 = true; }
        }
        assert!(saw_zeroize);
        assert!(saw_mac61);
        assert_eq!(soc.uart_bytes(), b"SOC_OK\n");
        assert_eq!(soc.reg(11), 307);
        assert_eq!(soc.reg(12), 1);
        assert_eq!(soc.read_mem_u64(0x8000_1008), 0);
        assert!(soc.merasure() > 0 && soc.merasure() <= soc.mtoggle());
    }

    #[test]
    fn boot_stage3_sv39_8pmp_superopt_rom_zero_vault_ce_in_umode() {
        // Exact verified `bootStage3SuperoptRom` + `domACode` + `domBCode` from `LeanOS.Stage3Sv39Ipc`
        let m_rom: [u32; 193] = [
            0x00008297, 0x000013b7, 0x00139313, 0x34131073, 0x20002337, 0x40130313, 0x0062b023, 0x007282b3,
            0x40030313, 0x0062b023, 0x007282b3, 0x20001e37, 0x8dbe0e13, 0x01c2b823, 0x3fce0e13, 0x01c2bc23,
            0x007282b3, 0x00730333, 0x80030313, 0x0062b023, 0x007282b3, 0x40030313, 0x0062b023, 0x007282b3,
            0x404e0e13, 0x03c2b023, 0x3fce0e13, 0x03c2b423, 0x407e0e33, 0x01c2b423, 0x0002bc23, 0x00001297,
            0x0a500313, 0xf8628223, 0x13370337, 0x02031313, 0x5a536313, 0xfa62b223, 0x0cafe337, 0x02031313,
            0x3c336313, 0xfa62b623, 0x00000297, 0x0a028293, 0x30529073, 0x200002b7, 0x1ff28293, 0x3b029073,
            0x40028293, 0x3b129073, 0x40028293, 0x3b229073, 0x40028293, 0x3b329073, 0x40028293, 0x3b429073,
            0x40028293, 0x3b529073, 0x200032b7, 0xfff28293, 0x3b629073, 0x4dce92b7, 0xc0c28293, 0x00129293,
            0x3002b073, 0x0099a337, 0xb9d30313, 0x02031313, 0x0062e2b3, 0x3a029073, 0x800012b7, 0x02029293,
            0x00080337, 0x0062e2b3, 0x0082e293, 0x18029073, 0x12000073, 0x00000293, 0x00000313, 0x00000393,
            0x00000e13, 0x30200073, 0x342022f3, 0xff828293, 0x10029863, 0x00001297, 0xecc2be03, 0xed42be83,
            0xffd88313, 0x06031663, 0x00050f13, 0x158000ef, 0xeea2b623, 0xee62ba23, 0x100002b7, 0x04900313,
            0x00628023, 0x05000313, 0x00628023, 0x04300313, 0x00628023, 0x05f00313, 0x00628023, 0x800022b7,
            0x02029293, 0x00080337, 0x0062e2b3, 0x00b2e293, 0x18029073, 0x12000073, 0x000042b7, 0x34129073,
            0x00000513, 0x00000593, 0x00000893, 0x0680006f, 0x341023f3, 0x00438393, 0x34139073, 0xfff30313,
            0x06031c63, 0xeec2bf03, 0x00af4f33, 0xef42b283, 0x0d4000ef, 0x00531a63, 0x00100513, 0x5f4343b7,
            0x14d38393, 0x0100006f, 0x00000513, 0x5f4a43b7, 0x55238393, 0x10000337, 0x00730023, 0x0083d393,
            0x00730023, 0x0083d393, 0x00730023, 0x0083d393, 0x00730023, 0x00000e13, 0x00000e93, 0x00000f13,
            0x00000f93, 0x00000093, 0x00000293, 0x00000313, 0x00000393, 0x30200073, 0xfff00513, 0xfd9ff06f,
            0xffb28293, 0x02029a63, 0x341022f3, 0x00428293, 0x34129073, 0x100002b7, 0x04d00313, 0x00628023,
            0x00628023, 0x05500313, 0x00628023, 0x05f00313, 0x00628023, 0xfb1ff06f, 0x00828293, 0x02029063,
            0x10000337, 0x04f00393, 0x00730023, 0x04b00393, 0x00730023, 0x00a00393, 0x00730023, 0x10500073,
            0xffdff06f, 0xfff00f93, 0x003fdf93, 0x03ee0333, 0x03ee33b3, 0x00339393, 0x03d35f13, 0x01e3e3b3,
            0x01f37333, 0x00730333, 0x01d30333, 0x03d35393, 0x01f37333, 0x00730333, 0x01f36463, 0x41f30333,
            0x00008067,
        ];
        let dom_a: [u32; 8] = [
            0x5eedd537, 0xafe50513, 0x000035b7, 0x00a5b023,
            0x0005b503, 0x00300893, 0x00000073, 0xffdff06f,
        ];
        let dom_b: [u32; 12] = [
            0x00400893, 0x00000513, 0x00000073, 0x000055b7,
            0x00a5b023, 0x00100513, 0x00000073, 0x00003537,
            0x00053583, 0x00001537, 0x00053583, 0xffdff06f,
        ];
        let mut soc = SocMachine::new();
        soc.load_words(RESET_PC, &m_rom);
        soc.load_words(DOMA_CODE_BASE, &dom_a);
        soc.load_words(DOMB_CODE_BASE, &dom_b);
        let mut saw_sv39_umode = false;
        let mut max_lock_bits = 0u8;
        for _ in 0..1220 {
            let s = soc.step_cycle();
            max_lock_bits |= s.pmp_lock_bits;
            if s.priv_mode == PRIV_U {
                assert_eq!(s.flags & 0b0000_0111, 0, "Vault wire asserted in Stage-3 U-mode!");
                assert_eq!(s.vault_rdata_bus, 0, "Vault rdata non-zero in Stage-3 U-mode!");
                if (s.flags & (1 << 7)) != 0 {
                    saw_sv39_umode = true;
                }
            }
        }
        assert!(saw_sv39_umode, "Expected live Sv39 U-mode cycles");
        assert_eq!(max_lock_bits, 0b0111_1100, "Expected PMP2..PMP6 locked");
        assert_eq!(soc.uart_bytes(), b"IPC_MAC_REJ_MMU_OK\n");
        assert!(soc.halted());
        assert!(!soc.trapped());
        assert_eq!(soc.mcause(), CAUSE_LOAD_FAULT);
        assert_eq!(soc.mtval(), 0x1000);
        assert_eq!(soc.satp(), 0x8000_2000_0008_000B);
        assert_eq!(soc.mmu_walks(), 23);
        assert_eq!(soc.mem_u8(VAULT_BASE), 0xA5);
        assert_eq!(soc.read_mem_u64(0x8000_1048), 0x0341_E218_0D3B_28B5);
    }

    #[test]
    fn boot_v02_custom0_pp_mac61_and_pp_zeroize_rom() {
        // Exact verified `custom0SelfTestRom` + `umodeCustom0AttackPayload` from `PhysProofSoC.BootVerification`
        let m_rom: [u32; 62] = [
            0x00001297, 0x0a500313, 0x00628023, 0x5a500313, 0x0062b423, 0x00100313, 0x03031313, 0x00730313,
            0x00d00393, 0x00100513, 0x03051513, 0x02a50513, 0x5073058b, 0xff900e13, 0x00200e93, 0x03de4633,
            0x03de66b3, 0x03de073b, 0x00e7071b, 0x00800313, 0x0003178b, 0x0082b383, 0x20000337, 0x1ff30313,
            0x3b031073, 0x40030313, 0x3b131073, 0x40030313, 0x3b231073, 0x009d2337, 0x81830313, 0x3a031073,
            0x00000317, 0x02430313, 0x30531073, 0x00100313, 0x00c31313, 0x00628333, 0x34131073, 0x30001073,
            0x30200073, 0x34202e73, 0x00200e93, 0x05de1263, 0x0002ce03, 0x0a500e93, 0x03de1c63, 0x10000537,
            0x04300313, 0x00650023, 0x03000313, 0x00650023, 0x05f00313, 0x00650023, 0x04f00313, 0x00650023,
            0x04b00313, 0x00650023, 0x00a00313, 0x00650023, 0x10500073, 0xffdff06f,
        ];
        let u_rom: [u32; 3] = [0x00000313, 0x0003180b, 0xffdff06f];
        let mut soc = SocMachine::new();
        soc.load_words(RESET_PC, &m_rom);
        soc.load_words(UCODE_BASE, &u_rom);
        let mut saw_mmode_zeroize = false;
        let mut saw_mmode_mac61 = false;
        let mut saw_umode = false;
        for _ in 0..280 {
            let s = soc.step_cycle();
            if s.priv_mode == PRIV_M {
                if (s.flags & (1 << 2)) != 0 { saw_mmode_zeroize = true; }
                if (s.flags & (1 << 3)) != 0 { saw_mmode_mac61 = true; }
            } else {
                saw_umode = true;
                assert_eq!(s.flags & 0b0000_0111, 0, "Vault/zeroize wire asserted in U-mode!");
                assert_eq!(s.vault_rdata_bus, 0);
            }
        }
        assert!(saw_mmode_zeroize);
        assert!(saw_mmode_mac61);
        assert!(saw_umode);
        assert_eq!(soc.uart_bytes(), b"C0_OK\n");
        assert!(soc.halted());
        assert!(!soc.trapped());
        assert_eq!(soc.mcause(), CAUSE_ILLEGAL_INSN);
        assert_eq!(soc.mtval(), 0x0003_180B);
        assert_eq!(soc.reg(11), 0x0031_0008_0000_0133); // pp.mac61 tag
        assert_eq!(soc.reg(12), (-3i64) as u64);       // div -7 / 2
        assert_eq!(soc.reg(13), (-1i64) as u64);       // rem -7 % 2
        assert_eq!(soc.reg(14), 0);                    // addiw(mulw(-7, 2), 14)
        assert_eq!(soc.reg(15), 6);                    // pp.zeroize popcount64(0x5A5)
        assert_eq!(soc.mem_u8(VAULT_BASE), 0xA5);      // U-mode pp.zeroize blocked
        assert_eq!(soc.read_mem_u64(0x8000_1008), 0);  // M-mode pp.zeroize cleared slot
        assert!(soc.merasure() > 0 && soc.merasure() <= soc.mtoggle());
    }
}
