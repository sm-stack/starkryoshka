//! 10-opcode Field-Native Recursion VM (`Starkryoshka-RVM v1`) ISA, program hash, and builder DSL.
//!
//! Every register and RAM cell holds a Goldilocks³ extension element `Ef = (c0, c1, c2)`.
//! Base-field values occupy `(c0, 0, 0)`.

use alloc::vec::Vec;
use starkryoshka_field::{Ef, Fp};
use starkryoshka_transcript::poseidon2::{self, Digest, Poseidon2};

use crate::layout::ROM_WIDTH;

/// Domain tag for hashing an RVM program ROM into `rvm_prog_hash`.
const ROM_HASH_DOMAIN: [Fp; 4] = [
    Fp::from_u64(0x5256_4d5f_524f_4d31), // "RVM_ROM1"
    Fp::from_u64(1),
    Fp::ZERO,
    Fp::ZERO,
];

/// Domain tag for stateless `program_vkey = Poseidon2(DOMAIN_VKEY, zkvm_id, rvm_prog_hash, guest_vkey)`.
const VKEY_HASH_DOMAIN: [Fp; 4] = [
    Fp::from_u64(0x5256_4d5f_564b_4559), // "RVM_VKEY"
    Fp::from_u64(1),
    Fp::ZERO,
    Fp::ZERO,
];

/// Number of native opcodes in `Starkryoshka-RVM v1`.
pub const NUM_OPCODES: usize = 10;

/// The 10 native opcodes of `Starkryoshka-RVM v1`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum Opcode {
    /// `RAM[rd] = RAM[rs1] + RAM[rs2] + imm` (`Ef`).
    AddEf = 0,
    /// `RAM[rd] = RAM[rs1] - RAM[rs2] + imm` (`Ef`).
    SubEf = 1,
    /// `RAM[rd] = RAM[rs1] * RAM[rs2]` (`Ef`).
    MulEf = 2,
    /// `RAM[rd] = (RAM[rs1].c0 + RAM[rs2].c0 + imm.c0, 0, 0)` (`Fp`).
    AddFp = 3,
    /// `RAM[rd] = (RAM[rs1].c0 * RAM[rs2].c0, 0, 0)` (`Fp`).
    MulFp = 4,
    /// `addr = RAM[rs1].c0 + imm.c0; RAM[rd] = RAM[addr]`.
    LoadInd = 5,
    /// `addr = RAM[rs1].c0 + imm.c0; RAM[addr] = RAM[rs2]`.
    StoreInd = 6,
    /// `RAM[rd] = advice_tape.next()` (unconstrained prover witness read).
    Hint = 7,
    /// Conditional branch (`imm.c1 == 0`), equality assertion (`imm.c1 == 1`), or jump (`imm.c1 == 2`).
    BranchNe = 8,
    /// Dispatch to precompile/I/O bus (`tag = imm.c0`).
    Syscall = 9,
}

impl Opcode {
    /// Convert opcode tag to its index in `0..NUM_OPCODES`.
    #[must_use]
    pub const fn index(self) -> usize {
        self as usize
    }

    /// Encode opcode as a base field element.
    #[must_use]
    pub const fn as_fp(self) -> Fp {
        Fp::from_u64(self as u64)
    }
}

/// Sub-modes of [`Opcode::BranchNe`] encoded in `imm[1]`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum BranchMode {
    /// If `RAM[rs1] != RAM[rs2]`, jump to `imm[0]`, else `pc + 1`.
    BranchNe = 0,
    /// Enforce `RAM[rs1] == RAM[rs2]` and advance to `pc + 1`.
    AssertEq = 1,
    /// Unconditionally jump to `imm[0]`.
    Jump = 2,
}

/// Syscall tags. Tags `0..16` belong to the core machine. Tags from `16` are
/// reserved for the precompiles of adapter machines, which the core rejects.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum SyscallTag {
    /// Permute sixteen base cells at `rs1` into sixteen cells at `rd`.
    Poseidon2 = 0,
    /// Fold sixteen cells at `rs1` with the inverse point and four coins at
    /// `rs2` into the cell `rd`. `imm[1]` is [`FOLD_LOG`].
    CosetFold = 1,
    /// Assert that the cell `rs1` is public word `imm[1]`. A program must
    /// read every public word exactly once.
    PublicIo = 2,
    /// Stop.
    Halt = 3,
}

impl SyscallTag {
    /// Numeric tag encoded in `imm[0]`.
    #[must_use]
    pub const fn as_u64(self) -> u64 {
        self as u64
    }

    /// Decode a core syscall tag.
    #[must_use]
    pub const fn from_u64(v: u64) -> Option<Self> {
        match v {
            0 => Some(Self::Poseidon2),
            1 => Some(Self::CosetFold),
            2 => Some(Self::PublicIo),
            3 => Some(Self::Halt),
            _ => None,
        }
    }
}

/// Logarithm of the values in one coset fold.
pub const FOLD_LOG: usize = 4;

/// One RVM ROM instruction (`7` base field words: `opcode, rd, rs1, rs2, imm[0..3]`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Instruction {
    /// Operation code.
    pub opcode: Opcode,
    /// Destination RAM address (or primary arg for `Syscall`).
    pub rd: u32,
    /// First source RAM address.
    pub rs1: u32,
    /// Second source RAM address.
    pub rs2: u32,
    /// Immediate `Ef` constant (or control fields for `BranchNe`/`Syscall`/`LoadInd`/`StoreInd`).
    pub imm: [Fp; 3],
}

impl Instruction {
    /// Encode as `[opcode, rd, rs1, rs2, imm0, imm1, imm2]`.
    #[must_use]
    pub const fn words(self) -> [Fp; 7] {
        [
            self.opcode.as_fp(),
            Fp::from_u64(self.rd as u64),
            Fp::from_u64(self.rs1 as u64),
            Fp::from_u64(self.rs2 as u64),
            self.imm[0],
            self.imm[1],
            self.imm[2],
        ]
    }
}

/// Immutable RVM program ROM.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Program {
    /// Ordered instructions at addresses `pc = 0..instructions.len()`.
    pub instructions: Vec<Instruction>,
}

impl Program {
    /// Words of ROM row `row`, three instructions of seven words. The program
    /// counter is the position. Padding has no valid opcode.
    #[must_use]
    pub fn rom_row(&self, row: usize) -> [Fp; 7 * ROM_WIDTH] {
        let mut out = [Fp::ZERO; 7 * ROM_WIDTH];
        for (k, words) in out.as_chunks_mut::<7>().0.iter_mut().enumerate() {
            match self.instructions.get(ROM_WIDTH * row + k) {
                Some(i) => *words = i.words(),
                None => words[0] = Fp::from_u64(NUM_OPCODES as u64),
            }
        }
        out
    }

    /// Digest of the program (`rvm_prog_hash`): an overwrite sponge over the
    /// ROM rows, two permutations each, whose initial capacity binds the
    /// length.
    #[must_use]
    pub fn program_hash(&self) -> Digest {
        let mut state = [Fp::ZERO; 16];
        state[12..].copy_from_slice(&rom_capacity(self.instructions.len()));
        for row in 0..self.instructions.len().div_ceil(ROM_WIDTH) {
            let words = self.rom_row(row);
            state[..12].copy_from_slice(&words[..12]);
            Poseidon2::permute(&mut state);
            state[..12].fill(Fp::ZERO);
            state[..9].copy_from_slice(&words[12..]);
            Poseidon2::permute(&mut state);
        }
        [state[0], state[1], state[2], state[3]]
    }
}

/// Initial sponge capacity of a program with `n_instr` instructions.
#[must_use]
pub fn rom_capacity(n_instr: usize) -> Digest {
    let mut state = [Fp::ZERO; 16];
    state[0] = Fp::from_u64(n_instr as u64);
    state[12..].copy_from_slice(&ROM_HASH_DOMAIN);
    Poseidon2::permute(&mut state);
    [state[12], state[13], state[14], state[15]]
}

/// Compute the stateless universal `program_vkey` bound by L1 `verify(...)`:
/// `Poseidon2(VKEY_HASH_DOMAIN, zkvm_id, rvm_prog_hash[0..4], guest_vkey[0..4])`.
#[must_use]
pub fn derive_program_vkey(zkvm_id: u8, rvm_prog_hash: Digest, guest_vkey: Digest) -> [u8; 32] {
    let mut state = [Fp::ZERO; 16];
    state[0] = Fp::from_u64(u64::from(zkvm_id));
    state[1..5].copy_from_slice(&rvm_prog_hash);
    state[5..9].copy_from_slice(&guest_vkey);
    state[12..16].copy_from_slice(&VKEY_HASH_DOMAIN);
    Poseidon2::permute(&mut state);
    poseidon2::encode([state[0], state[1], state[2], state[3]])
}

/// Handle to an allocated RAM slot in [`ProgBuilder`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Var(pub u32);

/// Jump target label in [`ProgBuilder`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Label(usize);

/// Pure-Rust ergonomic builder DSL for `Starkryoshka-RVM v1` programs.
///
/// Address `0` is reserved as the constant zero. RAM starts at zero and the
/// builder never writes there. A program must not compute a store to it.
#[derive(Clone, Debug)]
pub struct ProgBuilder {
    instructions: Vec<Instruction>,
    next_slot: u32,
    labels: Vec<Option<u32>>,
    fixups: Vec<(usize, Label)>,
}

impl Default for ProgBuilder {
    fn default() -> Self {
        Self::new()
    }
}

impl ProgBuilder {
    /// Reserved constant-zero RAM slot.
    pub const ZERO: Var = Var(0);

    /// Start a new RVM program builder (slot `0` reserved as zero).
    #[must_use]
    pub fn new() -> Self {
        Self {
            instructions: Vec::new(),
            next_slot: 1,
            labels: Vec::new(),
            fixups: Vec::new(),
        }
    }

    /// Allocate one `Ef` RAM variable.
    pub fn alloc(&mut self) -> Var {
        let v = Var(self.next_slot);
        self.next_slot += 1;
        v
    }

    /// Allocate a contiguous array of `len` `Ef` RAM slots, returning its base address.
    pub fn alloc_array(&mut self, len: u32) -> Var {
        let base = Var(self.next_slot);
        self.next_slot += len;
        base
    }

    /// Total allocated RAM slots (including slot `0`).
    #[must_use]
    pub const fn ram_slots(&self) -> u32 {
        self.next_slot
    }

    /// Create an unbound jump label.
    pub fn label(&mut self) -> Label {
        let id = self.labels.len();
        self.labels.push(None);
        Label(id)
    }

    /// Bind `label` to the current program counter.
    pub fn bind(&mut self, label: Label) {
        if let Some(slot) = self.labels.get_mut(label.0) {
            *slot = u32::try_from(self.instructions.len()).ok();
        }
    }

    fn emit(&mut self, ins: Instruction) -> usize {
        let idx = self.instructions.len();
        self.instructions.push(ins);
        idx
    }

    /// Load a constant `Ef` into `dst`.
    pub fn const_ef(&mut self, dst: Var, val: Ef) {
        self.emit(Instruction {
            opcode: Opcode::AddEf,
            rd: dst.0,
            rs1: Self::ZERO.0,
            rs2: Self::ZERO.0,
            imm: val.0,
        });
    }

    /// Load a constant `Fp` into `dst`.
    pub fn const_fp(&mut self, dst: Var, val: Fp) {
        self.emit(Instruction {
            opcode: Opcode::AddFp,
            rd: dst.0,
            rs1: Self::ZERO.0,
            rs2: Self::ZERO.0,
            imm: [val, Fp::ZERO, Fp::ZERO],
        });
    }

    /// `dst = a + b + imm` (`Ef`).
    pub fn add_ef(&mut self, dst: Var, a: Var, b: Var, imm: Ef) {
        self.emit(Instruction {
            opcode: Opcode::AddEf,
            rd: dst.0,
            rs1: a.0,
            rs2: b.0,
            imm: imm.0,
        });
    }

    /// `dst = a - b + imm` (`Ef`).
    pub fn sub_ef(&mut self, dst: Var, a: Var, b: Var, imm: Ef) {
        self.emit(Instruction {
            opcode: Opcode::SubEf,
            rd: dst.0,
            rs1: a.0,
            rs2: b.0,
            imm: imm.0,
        });
    }

    /// `dst = a * b` (`Ef`).
    pub fn mul_ef(&mut self, dst: Var, a: Var, b: Var) {
        self.emit(Instruction {
            opcode: Opcode::MulEf,
            rd: dst.0,
            rs1: a.0,
            rs2: b.0,
            imm: [Fp::ZERO; 3],
        });
    }

    /// `dst = a + b + imm` (`Fp`, high limbs zero).
    pub fn add_fp(&mut self, dst: Var, a: Var, b: Var, imm: Fp) {
        self.emit(Instruction {
            opcode: Opcode::AddFp,
            rd: dst.0,
            rs1: a.0,
            rs2: b.0,
            imm: [imm, Fp::ZERO, Fp::ZERO],
        });
    }

    /// `dst = a * b` (`Fp`, high limbs zero).
    pub fn mul_fp(&mut self, dst: Var, a: Var, b: Var) {
        self.emit(Instruction {
            opcode: Opcode::MulFp,
            rd: dst.0,
            rs1: a.0,
            rs2: b.0,
            imm: [Fp::ZERO; 3],
        });
    }

    /// `dst = RAM[idx + offset]`.
    pub fn load_ind(&mut self, dst: Var, idx: Var, offset: u32) {
        self.emit(Instruction {
            opcode: Opcode::LoadInd,
            rd: dst.0,
            rs1: idx.0,
            rs2: Self::ZERO.0,
            imm: [Fp::from_u64(u64::from(offset)), Fp::ZERO, Fp::ZERO],
        });
    }

    /// `RAM[idx + offset] = val`.
    pub fn store_ind(&mut self, idx: Var, offset: u32, val: Var) {
        self.emit(Instruction {
            opcode: Opcode::StoreInd,
            rd: Self::ZERO.0,
            rs1: idx.0,
            rs2: val.0,
            imm: [Fp::from_u64(u64::from(offset)), Fp::ZERO, Fp::ZERO],
        });
    }

    /// Read one prover advice `Ef` into `dst`.
    pub fn hint(&mut self, dst: Var) {
        self.emit(Instruction {
            opcode: Opcode::Hint,
            rd: dst.0,
            rs1: Self::ZERO.0,
            rs2: Self::ZERO.0,
            imm: [Fp::ZERO; 3],
        });
    }

    /// If `a != b`, branch to `target`.
    pub fn branch_ne(&mut self, a: Var, b: Var, target: Label) {
        let idx = self.emit(Instruction {
            opcode: Opcode::BranchNe,
            rd: Self::ZERO.0,
            rs1: a.0,
            rs2: b.0,
            imm: [
                Fp::ZERO,
                Fp::from_u64(BranchMode::BranchNe as u64),
                Fp::ZERO,
            ],
        });
        self.fixups.push((idx, target));
    }

    /// Unconditionally jump to `target`.
    pub fn jump(&mut self, target: Label) {
        let idx = self.emit(Instruction {
            opcode: Opcode::BranchNe,
            rd: Self::ZERO.0,
            rs1: Self::ZERO.0,
            rs2: Self::ZERO.0,
            imm: [Fp::ZERO, Fp::from_u64(BranchMode::Jump as u64), Fp::ZERO],
        });
        self.fixups.push((idx, target));
    }

    /// Enforce `a == b` (`Ef`).
    pub fn assert_eq(&mut self, a: Var, b: Var) {
        self.emit(Instruction {
            opcode: Opcode::BranchNe,
            rd: Self::ZERO.0,
            rs1: a.0,
            rs2: b.0,
            imm: [
                Fp::ZERO,
                Fp::from_u64(BranchMode::AssertEq as u64),
                Fp::ZERO,
            ],
        });
    }

    /// Emit a raw `SYSCALL` instruction.
    pub fn syscall(&mut self, tag: SyscallTag, rd: Var, rs1: Var, rs2: Var, arg1: Fp, arg2: Fp) {
        self.emit(Instruction {
            opcode: Opcode::Syscall,
            rd: rd.0,
            rs1: rs1.0,
            rs2: rs2.0,
            imm: [Fp::from_u64(tag.as_u64()), arg1, arg2],
        });
    }

    /// Call Goldilocks `t = 16` Poseidon2 on `RAM[in_ptr..in_ptr+16]` -> `RAM[out_ptr..out_ptr+16]`.
    pub fn poseidon2(&mut self, in_ptr: Var, out_ptr: Var) {
        self.syscall(
            SyscallTag::Poseidon2,
            out_ptr,
            in_ptr,
            Self::ZERO,
            Fp::ZERO,
            Fp::ZERO,
        );
    }

    /// Fold sixteen cells at `leaf` with `params = [x^-1, r0, r1, r2, r3]`.
    pub fn coset_fold(&mut self, leaf: Var, params: Var, out: Var) {
        self.syscall(
            SyscallTag::CosetFold,
            out,
            leaf,
            params,
            Fp::from_u64(FOLD_LOG as u64),
            Fp::ZERO,
        );
    }

    /// Assert `RAM[val] == public_word[index]`. Every program must do this
    /// exactly once for each public word.
    pub fn assert_public_io(&mut self, index: u32, val: Var) {
        self.syscall(
            SyscallTag::PublicIo,
            Self::ZERO,
            val,
            Self::ZERO,
            Fp::from_u64(u64::from(index)),
            Fp::ZERO,
        );
    }

    /// Halt execution cleanly.
    pub fn halt(&mut self) {
        self.syscall(
            SyscallTag::Halt,
            Self::ZERO,
            Self::ZERO,
            Self::ZERO,
            Fp::ZERO,
            Fp::ZERO,
        );
    }

    /// Structured dynamic loop `for idx in 0..limit { body(builder, idx); }` (`limit > 0`).
    pub fn for_range(&mut self, limit: Var, body: impl FnOnce(&mut Self, Var)) {
        let idx = self.alloc();
        self.const_fp(idx, Fp::ZERO);
        let loop_lbl = self.label();
        self.bind(loop_lbl);
        body(self, idx);
        self.add_fp(idx, idx, Self::ZERO, Fp::ONE);
        self.branch_ne(idx, limit, loop_lbl);
    }

    /// Resolve all branch labels and finalize the immutable [`Program`].
    ///
    /// Returns `None` if any referenced label was never bound.
    #[must_use]
    pub fn build(mut self) -> Option<Program> {
        for (ins_idx, lbl) in self.fixups {
            let target = (*self.labels.get(lbl.0)?)?;
            self.instructions[ins_idx].imm[0] = Fp::from_u64(u64::from(target));
        }
        Some(Program {
            instructions: self.instructions,
        })
    }
}
