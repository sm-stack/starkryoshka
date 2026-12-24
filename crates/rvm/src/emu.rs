//! Native emulator. It runs a program and records every memory access with
//! the time the circuit assigns to it.
//!
//! Instruction `c` reads `rs1` and `rs2` at times `4c + 1` and `4c + 2`.
//! Indirect and syscall reads happen at `4c + 3`, all writes at `4c + 4`.

use alloc::{collections::BTreeMap, vec::Vec};
use starkryoshka_adapter_common::PublicInputs;
use starkryoshka_field::{Ef, Fp};
use starkryoshka_transcript::poseidon2::Poseidon2;

use crate::{
    air::coset_fold,
    isa::{BranchMode, FOLD_LOG, Instruction, Opcode, Program, SyscallTag},
    layout::{MAX_ROW_LOG, TICKS},
    proof::public_words,
};

/// First address outside the supported RAM.
pub const MAX_RAM_ADDR: u32 = 1 << MAX_ROW_LOG;

/// Emulator execution failure.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum EmuError {
    /// Program counter stepped outside the ROM.
    PcOutOfBounds,
    /// Step limit exceeded.
    StepLimit,
    /// Advice tape exhausted.
    AdviceExhausted,
    /// Assertion failed at this program counter.
    AssertFailed(u32),
    /// Address outside the supported RAM.
    BadAddress,
    /// One syscall read the same cell twice.
    OverlappingAccess,
    /// Nonzero value stored to the constant zero cell.
    WriteToZero,
    /// A syscall read an extension value where it needs a base value.
    NotBase,
    /// Invalid branch mode or syscall.
    InvalidEncoding,
    /// Public word mismatch at this index.
    PublicIoMismatch,
    /// Some public word was not read exactly once.
    PublicIoCount,
    /// Noncanonical public inputs.
    InvalidPublicInputs,
}

type Result<T> = core::result::Result<T, EmuError>;

/// One memory access.
#[derive(Clone, Copy, Debug, Default)]
pub struct MemAccess {
    /// Address.
    pub addr: u32,
    /// Value before the access.
    pub old: Ef,
    /// Value after it, equal to `old` for reads.
    pub new: Ef,
    /// Time of the previous access, zero for the first.
    pub before: u32,
    /// Time of this access.
    pub now: u32,
}

/// One executed instruction.
#[derive(Clone, Copy, Debug)]
pub struct CpuStep {
    /// Program counter.
    pub pc: u32,
    /// Next program counter.
    pub next_pc: u32,
    /// Instruction.
    pub ins: Instruction,
    /// Accesses of `rs1`, `rs2`, the indirect read and the write.
    pub accesses: [Option<MemAccess>; 4],
    /// Indirect address, or zero.
    pub addr: u32,
}

/// One Poseidon2 syscall.
#[derive(Clone, Copy, Debug)]
pub struct Poseidon2Call {
    /// Clock of the instruction.
    pub clock: u32,
    /// Reads of the input state.
    pub reads: [MemAccess; 16],
    /// Writes of the output state.
    pub writes: [MemAccess; 16],
}

/// One coset fold syscall.
#[derive(Clone, Copy, Debug)]
pub struct CosetFoldCall {
    /// Clock of the instruction.
    pub clock: u32,
    /// Reads of the sixteen values.
    pub leaf: [MemAccess; 16],
    /// Reads of the inverse point and four coins.
    pub params: [MemAccess; 5],
    /// Write of the result.
    pub output: MemAccess,
}

/// Complete execution.
#[derive(Clone, Debug)]
pub struct ExecutionTrace {
    /// Public statement.
    pub public: PublicInputs,
    /// Program.
    pub program: Program,
    /// Instructions in execution order.
    pub cpu: Vec<CpuStep>,
    /// Poseidon2 syscalls.
    pub poseidon2: Vec<Poseidon2Call>,
    /// Coset fold syscalls.
    pub coset_folds: Vec<CosetFoldCall>,
    /// Final value and last access time of every touched address.
    pub ram: Vec<(u32, Ef, u32)>,
}

#[derive(Default)]
struct Ram(BTreeMap<u32, (Ef, u32)>);

impl Ram {
    fn access(&mut self, addr: u32, now: u32, write: Option<Ef>) -> Result<MemAccess> {
        if addr >= MAX_RAM_ADDR {
            return Err(EmuError::BadAddress);
        }
        let cell = self.0.entry(addr).or_default();
        let (old, before) = *cell;
        if now <= before {
            return Err(EmuError::OverlappingAccess);
        }
        let new = write.unwrap_or(old);
        if addr == 0 && new != Ef::ZERO {
            return Err(EmuError::WriteToZero);
        }
        *cell = (new, now);
        Ok(MemAccess {
            addr,
            old,
            new,
            before,
            now,
        })
    }
    fn reads<const N: usize>(&mut self, base: u32, now: u32) -> Result<[MemAccess; N]> {
        let mut out = [MemAccess::default(); N];
        for (x, addr) in out.iter_mut().zip(base..) {
            *x = self.access(addr, now, None)?;
        }
        Ok(out)
    }
}

fn base(x: Ef) -> Result<Fp> {
    if x == Ef::from_base(x.0[0]) {
        Ok(x.0[0])
    } else {
        Err(EmuError::NotBase)
    }
}

fn address(x: Fp) -> Result<u32> {
    u32::try_from(x.as_u64()).map_err(|_| EmuError::BadAddress)
}

/// Run `program` until it halts.
///
/// # Errors
/// Fails on any behavior the circuit cannot represent or would reject.
#[expect(clippy::too_many_lines, reason = "one arm per instruction")]
pub fn execute(
    program: &Program,
    public: PublicInputs,
    advice: &[Ef],
    max_steps: usize,
) -> Result<ExecutionTrace> {
    let words = public_words(public).map_err(|_| EmuError::InvalidPublicInputs)?;
    let mut seen = [0u32; 9];
    let mut ram = Ram::default();
    let mut advice = advice.iter();
    let mut trace = ExecutionTrace {
        public,
        program: program.clone(),
        cpu: Vec::new(),
        poseidon2: Vec::new(),
        coset_folds: Vec::new(),
        ram: Vec::new(),
    };
    let mut pc = 0u32;
    for clock in 0..u32::try_from(max_steps.min(1 << MAX_ROW_LOG)).unwrap_or(0) {
        let ins = *program
            .instructions
            .get(pc as usize)
            .ok_or(EmuError::PcOutOfBounds)?;
        let time = TICKS * clock;
        let first = ram.access(ins.rs1, time + 1, None)?;
        let second = ram.access(ins.rs2, time + 2, None)?;
        let (a, b, imm) = (first.old, second.old, Ef(ins.imm));
        let mut next_pc = pc + 1;
        let mut addr = 0;
        let mut indirect = None;
        let mut write = None;
        let mut halted = false;
        match ins.opcode {
            Opcode::AddEf => write = Some((ins.rd, a + b + imm)),
            Opcode::SubEf => write = Some((ins.rd, a - b + imm)),
            Opcode::MulEf => write = Some((ins.rd, a * b)),
            Opcode::AddFp => {
                write = Some((ins.rd, Ef::from_base(a.0[0] + b.0[0] + ins.imm[0])));
            }
            Opcode::MulFp => write = Some((ins.rd, Ef::from_base(a.0[0] * b.0[0]))),
            Opcode::LoadInd => {
                addr = address(a.0[0] + ins.imm[0])?;
                let read = ram.access(addr, time + 3, None)?;
                indirect = Some(read);
                write = Some((ins.rd, read.old));
            }
            Opcode::StoreInd => {
                addr = address(a.0[0] + ins.imm[0])?;
                write = Some((addr, b));
            }
            Opcode::Hint => {
                let value = *advice.next().ok_or(EmuError::AdviceExhausted)?;
                write = Some((ins.rd, value));
            }
            Opcode::BranchNe => {
                let mode = ins.imm[1].as_u64();
                let target = address(ins.imm[0]);
                if mode == BranchMode::Jump as u64 {
                    next_pc = target?;
                } else if mode == BranchMode::AssertEq as u64 {
                    if a != b {
                        return Err(EmuError::AssertFailed(pc));
                    }
                } else if mode != BranchMode::BranchNe as u64 {
                    return Err(EmuError::InvalidEncoding);
                } else if a != b {
                    next_pc = target?;
                }
            }
            Opcode::Syscall => {
                let tag = SyscallTag::from_u64(ins.imm[0].as_u64());
                match tag.ok_or(EmuError::InvalidEncoding)? {
                    SyscallTag::Halt => halted = true,
                    SyscallTag::PublicIo => {
                        let i = usize::try_from(ins.imm[1].as_u64())
                            .map_err(|_| EmuError::InvalidEncoding)?;
                        let want = *words.get(i).ok_or(EmuError::InvalidEncoding)?;
                        if a != Ef::from_base(want) {
                            return Err(EmuError::PublicIoMismatch);
                        }
                        seen[i] += 1;
                    }
                    SyscallTag::Poseidon2 => {
                        if ins.rs2 != 0 || ins.imm[1] != Fp::ZERO {
                            return Err(EmuError::InvalidEncoding);
                        }
                        let reads: [_; 16] = ram.reads(ins.rs1, time + 3)?;
                        let mut state = [Fp::ZERO; 16];
                        for (x, r) in state.iter_mut().zip(&reads) {
                            *x = base(r.old)?;
                        }
                        Poseidon2::permute(&mut state);
                        let mut writes = [MemAccess::default(); 16];
                        for ((w, addr), x) in writes.iter_mut().zip(ins.rd..).zip(state) {
                            *w = ram.access(addr, time + 4, Some(Ef::from_base(x)))?;
                        }
                        trace.poseidon2.push(Poseidon2Call {
                            clock,
                            reads,
                            writes,
                        });
                    }
                    SyscallTag::CosetFold => {
                        if ins.imm[1] != Fp::from_u64(FOLD_LOG as u64) {
                            return Err(EmuError::InvalidEncoding);
                        }
                        let leaf: [_; 16] = ram.reads(ins.rs1, time + 3)?;
                        let params: [_; 5] = ram.reads(ins.rs2, time + 3)?;
                        let mut call = CosetFoldCall {
                            clock,
                            leaf,
                            params,
                            output: MemAccess::default(),
                        };
                        base(params[0].old)?;
                        let (_, value) = call.evaluate();
                        call.output = ram.access(ins.rd, time + 4, Some(value))?;
                        trace.coset_folds.push(call);
                    }
                }
            }
        }
        let write = write
            .map(|(addr, value)| ram.access(addr, time + 4, Some(value)))
            .transpose()?;
        trace.cpu.push(CpuStep {
            pc,
            next_pc,
            ins,
            accesses: [Some(first), Some(second), indirect, write],
            addr,
        });
        if halted {
            if seen != [1; 9] {
                return Err(EmuError::PublicIoCount);
            }
            trace.ram = ram.0.into_iter().map(|(a, (v, t))| (a, v, t)).collect();
            return Ok(trace);
        }
        pc = next_pc;
    }
    Err(EmuError::StepLimit)
}

impl CosetFoldCall {
    /// Powers `x^-1, x^-2, x^-4, x^-8`.
    #[must_use]
    pub fn points(&self) -> [Ef; 4] {
        let mut x = Ef::from_base(self.params[0].old.0[0]);
        core::array::from_fn(|_| {
            let v = x;
            x = x.square();
            v
        })
    }
    /// Four middle values and the result.
    #[must_use]
    pub fn evaluate(&self) -> ([Ef; 4], Ef) {
        let coins = core::array::from_fn(|i| self.params[i + 1].old);
        coset_fold(&self.leaf.map(|r| r.old), None, &self.points(), &coins)
    }
}
