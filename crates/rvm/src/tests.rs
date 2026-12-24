//! End-to-end tests and cheating provers.
//!
//! Each forgery repairs every other cell it can, so that exactly the
//! constraint under test is left to reject it.

use alloc::{vec, vec::Vec};
use starkryoshka_adapter_common::{PublicInputs, ZkVmId};
use starkryoshka_circuit_dsl::stage_b::air::{
    fold as whir_fold, full, internal, partial_key, sbox,
};
use starkryoshka_field::{Ef, Fp};
use starkryoshka_transcript::poseidon2::{Poseidon2, encode};

use crate::{
    Instruction, Opcode, ProgBuilder, Program, SyscallTag, Var,
    air::Relation,
    derive_program_vkey,
    emu::{EmuError, ExecutionTrace, MemAccess, execute},
    layout::{DEGREE, INV, RAM_WIDTH, SUM, cpu, fold, p2, ram, rom, slot, small, xfer},
    proof::{OPENINGS, Policy, RvmError, prove, public_words, run, verify},
    witness::{Trace, auxiliary, compile, violations},
};

const STEPS: usize = 10_000;

fn ext(i: u64) -> Ef {
    Ef([3 * i + 1, 5 * i + 2, 7 * i + 3].map(Fp::from_u64))
}

/// The verifier takes the program digest separately, so one statement serves
/// every program.
fn statement() -> PublicInputs {
    let [program, guest] = [[1, 2, 3, 4], [101, 202, 303, 404]].map(|d| d.map(Fp::from_u64));
    PublicInputs {
        zkvm_id: ZkVmId::LeanVm,
        program_vkey: derive_program_vkey(ZkVmId::LeanVm as u8, program, guest),
        public_values_hash: encode([11, 22, 33, 44].map(Fp::from_u64)),
    }
}

/// Builder whose program has already read the public statement.
fn builder() -> ProgBuilder {
    let mut b = ProgBuilder::new();
    for i in 0..9 {
        let v = b.alloc();
        b.hint(v);
        b.assert_public_io(i, v);
    }
    b
}

fn finish(mut b: ProgBuilder) -> Program {
    b.halt();
    b.build().unwrap_or(Program {
        instructions: Vec::new(),
    })
}

struct Run {
    public: PublicInputs,
    execution: ExecutionTrace,
    trace: Trace,
}

fn try_run(program: &Program, advice: &[Ef]) -> Result<Run, EmuError> {
    let public = statement();
    let mut tape: Vec<Ef> = public_words(public)
        .map_err(|_| EmuError::InvalidPublicInputs)?
        .map(Ef::from_base)
        .to_vec();
    tape.extend(advice);
    let execution = execute(program, public, &tape, STEPS)?;
    let trace = compile(&execution, 8).ok_or(EmuError::StepLimit)?;
    Ok(Run {
        public,
        execution,
        trace,
    })
}

fn run_program(program: &Program, advice: &[Ef]) -> Run {
    match try_run(program, advice) {
        Ok(run) => run,
        Err(e) => unreachable!("{e:?}"),
    }
}

impl Run {
    fn set(&mut self, row: usize, col: usize, v: Fp) {
        self.trace.main[slot(row, col, self.trace.layout.row_log)] = v;
    }
    fn get(&self, row: usize, col: usize) -> Fp {
        self.trace.main[slot(row, col, self.trace.layout.row_log)]
    }
    fn add(&mut self, row: usize, col: usize, v: Fp) {
        self.set(row, col, self.get(row, col) + v);
    }
    /// Row and first column of a RAM cell.
    fn ram(&self, v: Var) -> (usize, usize) {
        let a = v.0 as usize;
        let row = self.trace.layout.ram_start() + a / RAM_WIDTH;
        (row, ram::STRIDE * (a % RAM_WIDTH))
    }
    /// CPU row of the first instruction that matches.
    fn step(&self, f: impl Fn(&Instruction) -> bool) -> usize {
        let i = self.execution.cpu.iter().position(|s| f(&s.ins));
        self.trace.layout.cpu_start() + i.unwrap_or(usize::MAX / 2)
    }
    fn last(&self) -> usize {
        self.trace.layout.rows() - 1
    }
    fn failing_rows(&self) -> Vec<usize> {
        let words = public_words(self.public).unwrap_or_default();
        let relation = Relation::new(
            self.trace.layout,
            self.trace.program,
            &words,
            [ext(50), ext(60)],
            ext(70),
        );
        relation
            .and_then(|r| Some(violations(&self.trace, &auxiliary(&self.trace, &r)?, &r)))
            .unwrap_or_default()
    }
    fn policy(&self) -> Policy {
        Policy::insecure_test_only(self.trace.layout.row_log)
    }
    /// The forgery violates exactly `rows`, the honest prover refuses it and
    /// the verifier rejects the proof of a prover that does not check.
    fn assert_rejected(&self, rows: &[usize]) {
        assert_eq!(self.failing_rows(), rows);
        assert_eq!(
            prove(self.policy(), self.public, &self.trace),
            Err(RvmError::Relation)
        );
        let program = self.trace.program;
        let forged = run(self.policy(), self.public, &self.trace, program, false);
        assert!(forged.is_ok());
        assert_eq!(
            forged.and_then(|p| verify(self.policy(), self.public, program, &p)),
            Err(RvmError::Relation)
        );
    }
    fn assert_accepted(&self) -> Vec<u8> {
        assert_eq!(self.failing_rows(), [0; 0]);
        let proof = prove(self.policy(), self.public, &self.trace).unwrap_or_default();
        assert_eq!(
            verify(self.policy(), self.public, self.trace.program, &proof),
            Ok(())
        );
        proof
    }
}

/// Every opcode and syscall, a loop and indirect memory.
fn full_program() -> Program {
    let mut b = builder();
    let limit = b.alloc();
    b.const_fp(limit, Fp::from_u64(6));
    let squares = b.alloc_array(6);
    let [x, sum, t] = core::array::from_fn(|_| b.alloc());
    b.const_ef(x, ext(2));
    b.for_range(limit, |b, i| {
        b.mul_ef(t, i, x);
        b.add_ef(t, t, ProgBuilder::ZERO, Ef::from_u64(3));
        b.mul_ef(t, t, t);
        b.store_ind(i, squares.0, t);
        b.add_ef(sum, sum, t, Ef::ZERO);
    });
    let mut want = Ef::ZERO;
    for i in 0..6 {
        let square = (Ef::from_u64(i) * ext(2) + Ef::from_u64(3)).square();
        want += square;
        let index = b.alloc();
        b.const_fp(index, Fp::from_u64(i));
        b.load_ind(t, index, squares.0);
        b.sub_ef(t, t, ProgBuilder::ZERO, Ef::ZERO - square);
        b.assert_eq(t, ProgBuilder::ZERO);
    }
    b.sub_ef(t, sum, ProgBuilder::ZERO, Ef::ZERO - want);
    b.assert_eq(t, ProgBuilder::ZERO);
    b.mul_fp(t, limit, limit);
    b.add_fp(t, t, limit, Fp::MINUS_ONE);
    let expected = b.alloc();
    b.const_fp(expected, Fp::from_u64(41));
    b.assert_eq(t, expected);
    // A conditional branch both ways, and a jump over a failing assertion.
    let [skip, end] = core::array::from_fn(|_| b.label());
    b.branch_ne(t, expected, skip);
    b.jump(end);
    b.bind(skip);
    b.assert_eq(x, ProgBuilder::ZERO);
    b.bind(end);
    let state = b.alloc_array(16);
    let mut lanes = [Fp::ZERO; 16];
    for (i, lane) in (0..).zip(&mut lanes) {
        *lane = Fp::from_u64(13 * u64::from(i) + 1);
        b.const_fp(Var(state.0 + i), *lane);
    }
    // In place, twice.
    b.poseidon2(state, state);
    b.poseidon2(state, state);
    Poseidon2::permute(&mut lanes);
    Poseidon2::permute(&mut lanes);
    for (i, lane) in (0..).zip(lanes) {
        b.const_fp(expected, lane);
        b.assert_eq(Var(state.0 + i), expected);
    }
    let (leaf, params, out) = (b.alloc_array(16), b.alloc_array(5), b.alloc());
    for i in 0..16 {
        b.const_ef(Var(leaf.0 + i), ext(u64::from(i) + 10));
    }
    b.const_fp(params, Fp::from_u64(19));
    for i in 1..5 {
        b.const_ef(Var(params.0 + i), ext(u64::from(i) + 90));
    }
    b.coset_fold(leaf, params, out);
    let mut values: [Ef; 16] = core::array::from_fn(|i| ext(i as u64 + 10));
    let coins: [Ef; 4] = core::array::from_fn(|i| ext(i as u64 + 91));
    let points = [1, 2, 4, 8].map(|e| Ef::from_u64(19).pow(e));
    let folded = whir_fold(&mut values, &points, &coins);
    b.const_ef(expected, folded);
    b.assert_eq(out, expected);
    finish(b)
}

/// Cells of [`target`] that the forgeries refer to.
struct Cells {
    x: Var,
    y: Var,
    output: Var,
    folded: Var,
}

/// Two writes and a read of one cell, one permutation and one fold, whose
/// results are not used afterwards.
fn target() -> (Program, Cells) {
    let mut b = builder();
    let [x, y] = core::array::from_fn(|_| b.alloc());
    b.const_ef(x, ext(1));
    b.const_ef(x, ext(2));
    b.add_ef(y, x, ProgBuilder::ZERO, Ef::ZERO);
    let (input, output) = (b.alloc_array(16), b.alloc_array(16));
    for i in 0..16 {
        b.const_fp(Var(input.0 + i), Fp::from_u64(u64::from(i) + 5));
    }
    b.poseidon2(input, output);
    let (leaf, params, folded) = (b.alloc_array(16), b.alloc_array(5), b.alloc());
    b.const_fp(params, Fp::from_u64(3));
    b.const_ef(leaf, ext(4));
    b.coset_fold(leaf, params, folded);
    let cells = Cells {
        x,
        y,
        output,
        folded,
    };
    (finish(b), cells)
}

fn forgery() -> (Run, Cells) {
    let (program, cells) = target();
    (run_program(&program, &[]), cells)
}

#[test]
fn every_instruction_end_to_end() {
    let run = run_program(&full_program(), &[]);
    let proof = run.assert_accepted();
    let policy = run.policy();
    let check = |public, program, proof: &[u8]| verify(policy, public, program, proof).is_err();

    let mut program = run.trace.program;
    program[3] += Fp::ONE;
    assert!(check(run.public, program, &proof));
    let mut public = run.public;
    public.zkvm_id = ZkVmId::Zisk;
    assert!(check(public, run.trace.program, &proof));
    let mut public = run.public;
    public.public_values_hash[31] ^= 1;
    assert!(check(public, run.trace.program, &proof));
    let mut public = run.public;
    public.program_vkey = [0xff; 32];
    assert!(check(public, run.trace.program, &proof));

    // Block sizes, roots, first values, round messages, openings and WHIR.
    let len = proof.len();
    for at in (0..104).chain((104..len).step_by(499)).chain([len - 1]) {
        let mut bad = proof.clone();
        bad[at] ^= 1;
        assert!(check(run.public, run.trace.program, &bad), "byte {at}");
    }
    assert!(check(run.public, run.trace.program, &proof[..len - 1]));
    let mut long = proof;
    long.push(0);
    assert!(check(run.public, run.trace.program, &long));
}

#[test]
fn a_proof_is_bound_to_its_height() {
    let (program, _) = target();
    let run = run_program(&program, &[]);
    let proof = run.assert_accepted();
    let taller = Policy::insecure_test_only(run.trace.layout.row_log + 1);
    assert!(verify(taller, run.public, run.trace.program, &proof).is_err());
    assert_eq!(
        prove(taller, run.public, &run.trace),
        Err(RvmError::Statement)
    );
}

#[test]
fn each_opcode_matches_the_emulator() {
    let op = |opcode, imm| Instruction {
        opcode,
        rd: 12,
        rs1: 10,
        rs2: 11,
        imm,
    };
    let (a, b, imm) = (ext(20), ext(30), ext(40).0);
    let base = |x| Ef::from_base(x);
    let (a0, b0) = (a.0[0], b.0[0]);
    for (ins, want) in [
        (op(Opcode::AddEf, imm), a + b + Ef(imm)),
        (op(Opcode::SubEf, imm), a - b + Ef(imm)),
        (op(Opcode::MulEf, [Fp::ZERO; 3]), a * b),
        (op(Opcode::AddFp, imm), base(a0 + b0 + imm[0])),
        (op(Opcode::MulFp, [Fp::ZERO; 3]), base(a0 * b0)),
        (op(Opcode::LoadInd, [small(11) - a0, Fp::ZERO, Fp::ZERO]), b),
        (
            op(Opcode::StoreInd, [small(12) - a0, Fp::ZERO, Fp::ZERO]),
            b,
        ),
        (op(Opcode::Hint, [Fp::ZERO; 3]), ext(77)),
    ] {
        let mut program = finish({
            let mut prefix = builder();
            let [x, y, _] = core::array::from_fn(|_| prefix.alloc());
            assert_eq!((x.0, y.0), (10, 11));
            prefix.const_ef(x, a);
            prefix.const_ef(y, b);
            prefix
        });
        let halt = program.instructions.len() - 1;
        program.instructions.insert(halt, ins);
        let mut run = run_program(&program, &[ext(77)]);
        assert!(
            run.execution
                .ram
                .iter()
                .any(|&(at, v, _)| at == 12 && v == want)
        );
        run.assert_accepted();
        // A different result, stored consistently, breaks only this row.
        if ins.opcode != Opcode::Hint {
            let row = run.step(|s| *s == ins);
            let (at, col) = run.ram(Var(12));
            for limb in 0..3 {
                run.add(row, cpu::C + limb, Fp::TWO);
                run.add(at, col + limb, Fp::TWO);
                let bus = ins.opcode == Opcode::LoadInd;
                // The loaded value is also checked against its source cell.
                assert_eq!(run.failing_rows(), [if bus { run.last() } else { row }]);
                run.add(row, cpu::C + limb, Fp::MINUS_ONE.double());
                run.add(at, col + limb, Fp::MINUS_ONE.double());
            }
        }
    }
}

#[test]
fn forged_branches() {
    let mut b = builder();
    let [x, y] = core::array::from_fn(|_| b.alloc());
    b.const_ef(x, ext(1));
    b.const_ef(y, ext(1));
    let end = b.label();
    b.branch_ne(x, y, end);
    b.assert_eq(x, y);
    b.bind(end);
    let program = finish(b);
    let honest = || run_program(&program, &[]);
    honest().assert_accepted();
    let mode =
        |m: u64| move |s: &Instruction| s.opcode == Opcode::BranchNe && s.imm[1] == Fp::from_u64(m);
    // Equal values cannot take a branch, with any claimed inverse.
    let mut run = honest();
    let row = run.step(mode(0));
    run.set(row, cpu::TAKEN, Fp::ONE);
    run.set(row, cpu::DIFF_INV, Fp::ONE);
    assert_eq!(run.failing_rows(), [row]);
    // Leaving the program order is visible.
    let mut run = honest();
    run.add(row, cpu::NEXT_PC, Fp::ONE);
    assert_eq!(run.failing_rows(), [row]);
    // An assertion on different values fails.
    let mut run = honest();
    let row = run.step(mode(1));
    run.add(row, cpu::A, Fp::ONE);
    assert!(run.failing_rows().contains(&row));
    // Execution cannot stop early or start elsewhere.
    let mut run = honest();
    let at = run.trace.layout.ram_start() - 1;
    run.set(at, cpu::SYS_HALT, Fp::ZERO);
    assert!(run.failing_rows().contains(&at));
    let mut run = honest();
    let at = run.trace.layout.cpu_start();
    run.set(at, cpu::PC, Fp::ONE);
    assert!(run.failing_rows().contains(&at));
}

/// Compile an execution edited by hand.
fn edited(execution: ExecutionTrace) -> Run {
    let trace = compile(&execution, 8);
    assert!(trace.is_some());
    Run {
        public: execution.public,
        trace: trace.unwrap_or(Trace {
            main: Vec::new(),
            layout: run_program(&target().0, &[]).trace.layout,
            program: [Fp::ZERO; 4],
        }),
        execution,
    }
}

/// Run `ran`, then claim that instruction `at` was `claimed`. Both must
/// access the same cells. Control flow stays that of `ran`.
fn substituted(prefix: ProgBuilder, ran: Instruction, claimed: Instruction) -> (Run, usize) {
    let mut program = finish(prefix);
    let at = program.instructions.len() - 3;
    program.instructions[at] = ran;
    let mut execution = run_program(&program, &[]).execution;
    execution.program.instructions[at] = claimed;
    execution.cpu[at].ins = claimed;
    let run = edited(execution);
    let row = run.trace.layout.cpu_start() + at;
    (run, row)
}

/// Statement reads and two empty instructions before the end.
fn padded() -> (ProgBuilder, usize) {
    let mut b = builder();
    b.alloc_array(4);
    for _ in 0..2 {
        b.assert_eq(ProgBuilder::ZERO, ProgBuilder::ZERO);
    }
    (b, 20)
}

/// A comparison of cell zero with itself. It never writes.
fn branch(mode: u64, target: usize) -> Instruction {
    Instruction {
        opcode: Opcode::BranchNe,
        rd: 0,
        rs1: 0,
        rs2: 0,
        imm: [small(target), Fp::from_u64(mode), Fp::ZERO],
    }
}

#[test]
fn forged_control_flow() {
    // Claim that equal values differ, where both successors are the same.
    let mut b = builder();
    let [x, y] = core::array::from_fn(|_| b.alloc());
    b.const_ef(x, ext(1));
    b.const_ef(y, ext(1));
    let next = b.label();
    b.branch_ne(x, y, next);
    b.bind(next);
    let mut run = run_program(&finish(b), &[]);
    let row = run.step(|s| s.opcode == Opcode::BranchNe);
    run.set(row, cpu::TAKEN, Fp::ONE);
    for inverse in [Fp::ZERO, Fp::ONE] {
        run.set(row, cpu::DIFF_INV, inverse);
        run.assert_rejected(&[row]);
    }
    // Claim that different values are equal, in the same position.
    let mut b = builder();
    let [x, y] = core::array::from_fn(|_| b.alloc());
    b.const_ef(x, ext(1));
    let next = b.label();
    b.branch_ne(x, y, next);
    b.bind(next);
    let mut run = run_program(&finish(b), &[]);
    let row = run.step(|s| s.opcode == Opcode::BranchNe);
    run.set(row, cpu::TAKEN, Fp::ZERO);
    run.assert_rejected(&[row]);

    let (equal, jump) = (1, 2);
    let halt = Instruction {
        opcode: Opcode::Syscall,
        imm: [Fp::from_u64(SyscallTag::Halt.as_u64()), Fp::ZERO, Fp::ZERO],
        ..branch(0, 0)
    };
    // `end` is the last instruction, two after the substituted one.
    let end = padded().1;
    for (ran, claimed) in [
        // Skip an instruction after an assertion or an untaken branch.
        (branch(jump, end), branch(equal, 0)),
        (branch(jump, end), branch(0, end)),
        // Fall through a jump.
        (branch(equal, 0), branch(jump, end)),
        // Continue after halting.
        (branch(equal, 0), halt),
    ] {
        let (run, row) = substituted(padded().0, ran, claimed);
        run.assert_rejected(&[row]);
    }
    // Declare the right successor and continue elsewhere.
    let (mut run, row) = substituted(padded().0, branch(jump, end), branch(equal, 0));
    run.set(row, cpu::NEXT_PC, small(end - 1));
    run.assert_rejected(&[row]);
    // Skip an instruction after an addition.
    let (run, row) = substituted(padded().0, branch(jump, end), branch(equal, 0));
    let mut execution = run.execution;
    let at = row - run.trace.layout.cpu_start();
    let add = Instruction {
        opcode: Opcode::AddEf,
        rd: 12,
        imm: [Fp::ZERO; 3],
        ..branch(0, 0)
    };
    let write = extra_write(&mut execution, at, Ef::ZERO);
    execution.program.instructions[at] = add;
    execution.cpu[at].ins = add;
    execution.cpu[at].accesses[3] = Some(write);
    edited(execution).assert_rejected(&[row]);

    // Stop before the last instruction.
    let mut execution = run_program(&target().0, &[]).execution;
    let halt = execution.cpu.pop();
    let before = halt.and_then(|h| h.accesses[0]).map_or(0, |a| a.before);
    execution.ram[0].2 = before;
    let run = edited(execution);
    run.assert_rejected(&[run.trace.layout.ram_start() - 1]);
    // Pass off another syscall as the halt.
    let mut execution = run_program(&target().0, &[]).execution;
    let unknown = Fp::from_u64(5);
    if let Some(last) = execution.program.instructions.last_mut() {
        last.imm[0] = unknown;
    }
    let mut run = edited(execution);
    let row = run.trace.layout.ram_start() - 1;
    run.set(row, cpu::IMM, unknown);
    run.assert_rejected(&[row]);

    // Skip the first instruction.
    let mut b = ProgBuilder::new();
    b.assert_eq(ProgBuilder::ZERO, ProgBuilder::ZERO);
    let mut program = b.build().unwrap_or(Program {
        instructions: Vec::new(),
    });
    let rest = finish(builder());
    let mut execution = run_program(&rest, &[]).execution;
    program.instructions.extend(&rest.instructions);
    execution.program = program;
    for step in &mut execution.cpu {
        step.pc += 1;
        step.next_pc += 1;
    }
    let run = edited(execution);
    run.assert_rejected(&[run.trace.layout.cpu_start()]);
}

/// Let instruction `at` write `value` to the unused cell 12.
fn extra_write(execution: &mut ExecutionTrace, at: usize, value: Ef) -> MemAccess {
    let now = 4 * u32::try_from(at).unwrap_or(0) + 4;
    execution.ram.push((12, value, now));
    MemAccess {
        addr: 12,
        old: Ef::ZERO,
        new: value,
        before: 0,
        now,
    }
}

#[test]
fn forged_decoding() {
    // Two half opcodes with the right sum and a common result.
    let mut b = builder();
    let [x, y] = core::array::from_fn(|_| b.alloc());
    b.const_fp(x, Fp::TWO);
    b.mul_ef(y, x, x);
    let mut run = run_program(&finish(b), &[]);
    let row = run.step(|s| s.opcode == Opcode::MulEf);
    run.set(row, cpu::OP + 2, Fp::ZERO);
    run.set(row, cpu::OP, Fp::HALF);
    run.set(row, cpu::OP + 4, Fp::HALF);
    run.assert_rejected(&[row]);
    // An assertion that is also an addition, and writes.
    let claimed = Instruction {
        rd: 12,
        ..branch(1, 0)
    };
    let (run, row) = substituted(padded().0, branch(1, 0), claimed);
    let mut execution = run.execution;
    let at = row - run.trace.layout.cpu_start();
    let write = extra_write(&mut execution, at, Ef(claimed.imm));
    execution.cpu[at].accesses[3] = Some(write);
    let mut run = edited(execution);
    run.set(row, cpu::OP, Fp::ONE);
    run.assert_rejected(&[row]);

    // Serve a syscall as another one.
    let flags = [cpu::SYS_PUB, cpu::SYS_HALT, cpu::SYS_BUS];
    let (honest, _) = forgery();
    let start = honest.trace.layout.cpu_start();
    for (i, step) in honest.execution.cpu.iter().enumerate() {
        if step.ins.opcode != Opcode::Syscall {
            continue;
        }
        for set in 0..8 {
            let (mut run, _) = forgery();
            let mut same = true;
            for (k, &flag) in flags.iter().enumerate() {
                let v = Fp::from_u64(set >> k & 1);
                same &= v == run.get(start + i, flag);
                run.set(start + i, flag, v);
            }
            assert_eq!(!run.failing_rows().contains(&(start + i)), same);
        }
    }

    // A public word with hidden extension limbs.
    let (mut run, _) = forgery();
    let (at, col) = run.ram(Var(1));
    run.set(start, cpu::C + 1, Fp::ONE);
    run.set(start + 1, cpu::A + 1, Fp::ONE);
    run.set(at, col + 1, Fp::ONE);
    run.assert_rejected(&[start + 1]);

    // Store to the wrong address, one cell further.
    let mut b = builder();
    let (x, cells) = (b.alloc(), b.alloc_array(2));
    b.const_ef(x, ext(5));
    b.store_ind(ProgBuilder::ZERO, cells.0, x);
    let mut run = run_program(&finish(b), &[]);
    let row = run.step(|s| s.opcode == Opcode::StoreInd);
    run.add(row, cpu::ADDR, Fp::ONE);
    let (at, col) = run.ram(cells);
    let (to, to_col) = run.ram(Var(cells.0 + 1));
    for i in 0..4 {
        let v = run.get(at, col + i);
        run.set(at, col + i, Fp::ZERO);
        run.set(to, to_col + i, v);
    }
    run.assert_rejected(&[row]);
}

#[test]
fn forged_rom_instruction() {
    // A complete, honest execution of another program under the same claim.
    let (program, cells) = target();
    let mut other = program.clone();
    for i in &mut other.instructions {
        if i.rd == cells.y.0 {
            i.imm[0] = Fp::ONE;
        }
    }
    let honest = run_program(&program, &[]);
    let mut forged = run_program(&other, &[]);
    forged.trace.program = honest.trace.program;
    let last_rom = forged.trace.layout.used_rows() - 1;
    forged.assert_rejected(&[last_rom]);

    // The same, with the end of the hash chain taken from the real program:
    // the digest matches, but the chain has a gap after the changed row.
    let l = forged.trace.layout;
    assert_eq!(l, honest.trace.layout);
    let changed = other
        .instructions
        .iter()
        .zip(&program.instructions)
        .position(|(a, b)| a != b)
        .unwrap_or(0)
        / 3;
    assert!(changed + 1 < l.n_rom());
    let first = 3 * (l.n_sys + 2 * (changed + 1));
    for row in (first..l.fold_start()).chain(l.rom_start() + changed + 1..l.used_rows()) {
        for col in 0..64 {
            forged.set(row, col, honest.get(row, col));
        }
    }
    forged.assert_rejected(&[l.rom_start() + changed]);

    // Executing an instruction that is not in the program.
    let (mut run, cells) = forgery();
    let row = run.step(|s| s.rd == cells.y.0);
    run.add(row, cpu::IMM, Fp::ONE);
    run.add(row, cpu::C, Fp::ONE);
    let (at, col) = run.ram(cells.y);
    run.add(at, col, Fp::ONE);
    run.assert_rejected(&[run.last()]);

    // Rewriting the ROM row as well breaks its hash.
    let index = row - run.trace.layout.cpu_start();
    let pc = run.execution.cpu[index].pc as usize;
    let at = run.trace.layout.rom_start() + pc / 3;
    run.add(at, rom::WORDS + 7 * (pc % 3) + 4, Fp::ONE);
    run.assert_rejected(&[run.last()]);
}

#[test]
fn forged_multiplicities() {
    let (mut run, _) = forgery();
    let row = run.trace.layout.rom_start();
    run.add(row, rom::MULT, Fp::ONE);
    run.assert_rejected(&[run.last()]);
    let (mut run, _) = forgery();
    let row = run.trace.layout.range_start();
    run.add(row, 3, Fp::ONE);
    run.assert_rejected(&[run.last()]);
}

#[test]
fn stale_ram_read() {
    // Read the first value of `x` after the second write. Pretend that the
    // read came between the writes, which balances every memory tuple. Only
    // the elapsed time of the second write is negative.
    let (mut run, cells) = forgery();
    let write = |v: Ef| move |s: &Instruction| s.rd == cells.x.0 && s.imm == v.0;
    let (first, second) = (run.step(write(ext(1))), run.step(write(ext(2))));
    let read = run.step(|s| s.rd == cells.y.0);
    let start = run.trace.layout.cpu_start();
    let time = |row: usize, k: usize| small(4 * (row - start) + k);
    let (y, y_col) = run.ram(cells.y);
    let (x, x_col) = run.ram(cells.x);
    for i in 0..3 {
        run.set(read, cpu::A + i, ext(1).0[i]);
        run.set(read, cpu::C + i, ext(1).0[i]);
        run.set(y, y_col + i, ext(1).0[i]);
        run.set(second, cpu::OLD + i, ext(1).0[i]);
    }
    run.set(read, cpu::TS, time(first, 4));
    run.set(second, cpu::TS + 3, time(read, 1));
    run.set(x, x_col + 3, time(second, 4));
    run.assert_rejected(&[run.last()]);

    // Reading a value that was never written.
    let (mut run, cells) = forgery();
    let (y, y_col) = run.ram(cells.y);
    run.add(read, cpu::A, Fp::ONE);
    run.add(read, cpu::C, Fp::ONE);
    run.add(y, y_col, Fp::ONE);
    run.assert_rejected(&[run.last()]);
}

#[test]
fn invalid_timestamp_delta() {
    let bits = |run: &Run| run.trace.layout.limb_bits();
    // Moving one unit between the limbs keeps the sum but not the range.
    let (mut run, _) = forgery();
    let row = run.trace.layout.cpu_start() + 20;
    run.add(row, cpu::HI, Fp::ONE);
    run.assert_rejected(&[run.last()]);
    // Declaring a previous access in the future, with its low limb exactly
    // cancelled by the high limb.
    let (mut run, _) = forgery();
    let step = Fp::from_u64(1 << bits(&run));
    run.add(row, cpu::TS, step);
    run.add(row, cpu::HI, Fp::MINUS_ONE);
    run.assert_rejected(&[run.last()]);
}

#[test]
fn forged_poseidon2_output() {
    // The permutation, the transfer and RAM agree on a wrong lane.
    let (mut run, cells) = forgery();
    let write = run.trace.layout.xp_start() + 2;
    let (at, col) = run.ram(cells.output);
    let new = xfer::CELLS + xfer::NEW;
    run.add(2, p2::OUT, Fp::ONE);
    run.add(write, new, Fp::ONE);
    run.add(at, col, Fp::ONE);
    run.assert_rejected(&[2]);
    // The permutation is honest, the transfer is not.
    run.add(2, p2::OUT, Fp::MINUS_ONE);
    run.assert_rejected(&[run.last()]);
    // Compensating in the input does not help: lanes have separate weights.
    let (mut run, _) = forgery();
    for lane in 0..7 {
        let mut shifted = run_program(&target().0, &[]);
        let stride = xfer::STRIDE * lane;
        shifted.add(write, new + stride, Fp::ONE);
        shifted.add(at, col, Fp::ONE);
        shifted.add(
            write - 2,
            xfer::CELLS + stride + xfer::STRIDE,
            Fp::MINUS_ONE,
        );
        assert_eq!(shifted.failing_rows(), [shifted.last()]);
    }
    // An extension value does not pass as an input lane.
    let read = run.trace.layout.xp_start();
    run.add(read, xfer::CELLS + 1, Fp::ONE);
    assert_eq!(run.failing_rows(), [read, run.last()]);
}

#[test]
fn forged_coset_fold_output() {
    let (mut run, cells) = forgery();
    let l = run.trace.layout;
    let (at, col) = run.ram(cells.folded);
    let transfer = l.xf_start() + 2;
    run.add(l.fold_start() + 1, fold::OUT, Fp::ONE);
    run.add(transfer, xfer::FOLDED, Fp::ONE);
    run.add(at, col, Fp::ONE);
    run.assert_rejected(&[l.fold_start()]);
    // Honest chip, forged transfer.
    run.add(l.fold_start() + 1, fold::OUT, Fp::MINUS_ONE);
    run.assert_rejected(&[run.last()]);
    // A wrong power of the inverse point.
    let (mut run, _) = forgery();
    run.add(l.fold_start() + 1, fold::XS + 1, Fp::ONE);
    assert!(run.failing_rows().contains(&(l.fold_start() + 1)));
}

#[test]
fn forged_transfer_state() {
    // Write half of the output elsewhere. All memory tuples would balance if
    // the rows of a call did not share one header.
    let (honest, cells) = forgery();
    let l = honest.trace.layout;
    for (row, header) in [
        (l.xp_start() + 1, xfer::RS1),
        (l.xp_start() + 2, xfer::RD),
        (l.xp_start() + 3, xfer::RD),
        (l.xp_start() + 3, xfer::CLK),
        (l.xf_start() + 1, xfer::RS1),
        (l.xf_start() + 2, xfer::RS2),
        (l.xf_start() + 2, xfer::RD),
    ] {
        let (mut run, _) = forgery();
        run.add(row, header, Fp::ONE);
        assert!(run.failing_rows().contains(&(row - 1)), "{row} {header}");
    }
    // A consistent header that no instruction issued.
    for (first, rows) in [(l.xp_start(), 4), (l.xf_start(), 3)] {
        for header in 0..xfer::HEADER {
            let (mut run, _) = forgery();
            for row in first..first + rows {
                run.add(row, header, Fp::ONE);
            }
            // The third entry is unused by permutation transfers.
            let unused = rows == 4 && header == xfer::RS2;
            let want: &[usize] = if unused { &[] } else { &[run.last()] };
            assert_eq!(run.failing_rows(), want);
        }
    }
    // Redirect the last eight lanes to an untouched part of RAM, moving the
    // final values along.
    let (mut run, _) = forgery();
    let row = l.xp_start() + 3;
    let end = honest.execution.ram.last().map_or(0, |c| c.0);
    let free = Var((end / 15 + 1) * 15 - 8);
    if free.0 > end {
        run.set(row, xfer::RD, small(free.0 as usize) - small(8));
        for lane in 0..8 {
            let from = run.ram(Var(cells.output.0 + 8 + lane));
            let to = run.ram(Var(free.0 + lane));
            for i in 0..4 {
                let v = run.get(from.0, from.1 + i);
                run.set(from.0, from.1 + i, Fp::ZERO);
                run.set(to.0, to.1 + i, v);
            }
        }
        run.assert_rejected(&[row - 1]);
    } else {
        unreachable!("the target program leaves eight free cells");
    }
}

#[test]
fn block_sizes_are_part_of_the_relation() {
    // An extra call without an instruction, or one call fewer.
    let (honest, _) = forgery();
    let base = honest.trace.layout;
    for i in 0..5 {
        for more in [true, false] {
            let mut l = base;
            let size = [
                &mut l.n_sys,
                &mut l.n_fold,
                &mut l.n_cpu,
                &mut l.n_ram,
                &mut l.n_instr,
            ];
            let size = size.into_iter().nth(i);
            if let Some(size) = size {
                *size = if more { *size + 1 } else { *size - 1 };
            }
            let (mut run, _) = forgery();
            run.trace.layout = l;
            assert!(l.is_valid());
            assert_ne!(run.failing_rows(), [0; 0], "{i} {more}");
        }
    }
}

#[test]
fn emulator_rejects_what_the_circuit_cannot_prove() {
    let fails = |f: &dyn Fn(&mut ProgBuilder)| {
        let mut b = builder();
        f(&mut b);
        try_run(&finish(b), &[]).err()
    };
    let zero = ProgBuilder::ZERO;
    assert_eq!(
        fails(&|b| b.const_fp(zero, Fp::ONE)),
        Some(EmuError::WriteToZero)
    );
    assert_eq!(
        fails(&|b| {
            let s = b.alloc_array(16);
            b.const_ef(s, ext(1));
            b.poseidon2(s, s);
        }),
        Some(EmuError::NotBase)
    );
    assert_eq!(
        fails(&|b| {
            let s = b.alloc_array(17);
            b.coset_fold(s, Var(s.0 + 12), Var(s.0));
        }),
        Some(EmuError::OverlappingAccess)
    );
    assert_eq!(
        fails(&|b| {
            let x = b.alloc();
            b.const_fp(x, Fp::MINUS_ONE);
            b.load_ind(x, x, 0);
        }),
        Some(EmuError::BadAddress)
    );
    assert_eq!(
        fails(&|b| {
            let l = b.label();
            b.bind(l);
            b.jump(l);
        }),
        Some(EmuError::StepLimit)
    );
    assert_eq!(
        fails(&|b| b.syscall(
            SyscallTag::CosetFold,
            zero,
            zero,
            zero,
            Fp::from_u64(3),
            Fp::ZERO
        )),
        Some(EmuError::InvalidEncoding)
    );
    // Every public word is read exactly once.
    let mut b = ProgBuilder::new();
    b.halt();
    let program = b.build().unwrap_or(Program {
        instructions: vec![],
    });
    assert_eq!(try_run(&program, &[]).err(), Some(EmuError::PublicIoCount));
}

#[test]
fn unread_public_words_are_rejected() {
    // The same program without its last public read: the circuit, not only
    // the emulator, refuses it.
    let (mut run, _) = forgery();
    let row = run.trace.layout.cpu_start() + 17;
    assert_eq!(run.get(row, cpu::SYS_PUB), Fp::ONE);
    run.set(row, cpu::SYS_PUB, Fp::ZERO);
    assert_eq!(run.failing_rows(), [row, run.last()]);
    let (mut run, _) = forgery();
    run.public.public_values_hash = encode([11, 22, 33, 45].map(Fp::from_u64));
    run.assert_rejected(&[run.last()]);
}

/// Transcript permutations of the verifier after the protocol description.
/// `soundcalc` prices the next stage with the same formula.
fn transcript_permutations(policy: Policy) -> usize {
    let p = policy.schedule().unwrap_or_else(|_| unreachable!());
    let blocks = |elements: usize| (3 * elements).div_ceil(12);
    // Draws after a message whose permutation already yields four.
    let extra = |draws: usize| draws.div_ceil(4) - 1;
    let (n, rows) = (p.log_degree as usize, policy.row_log());
    let folds: usize = p.folding_factors.iter().map(|&k| usize::from(k)).sum();
    let queries = p.num_queries.iter().map(|&q| usize::from(q));
    let rounds = p.folding_factors.len();
    // Statement, two roots, zerocheck and openings.
    3 + 2 + extra(1 + rows) + rows * blocks(DEGREE) + 2 * blocks(OPENINGS)
        // Claimed values, folds, roots with their samples, final polynomial.
        + 2 + n + 2 * (rounds - 1) + blocks(1 << (n - folds))
        // Work, positions and answers.
        + queries.map(|q| 1 + extra(1 + q) + blocks(q)).sum::<usize>()
}

/// Measured transcript permutations of a verification. The capacity of the
/// program sponge is one more, but a constant of the program.
fn measured_permutations(policy: Policy, run: &Run, proof: &[u8]) -> u64 {
    use starkryoshka_merkle::quaternary::{leaves, parents};
    use starkryoshka_transcript::poseidon2::permutations;
    let _ = policy.transcript();
    let count = || permutations() - leaves() - parents();
    let before = count();
    let _ = policy.transcript();
    let description = count() - before;
    let before = count();
    assert_eq!(verify(policy, run.public, run.trace.program, proof), Ok(()));
    count() - before - description - 1
}

#[test]
fn transcript_cost_is_exact() {
    let (program, _) = target();
    let run = run_program(&program, &[]);
    for row_log in [run.trace.layout.row_log, 11, 12] {
        let policy = Policy::insecure_test_only(row_log);
        let trace = compile(&run.execution, row_log);
        let proof = trace.and_then(|t| prove(policy, run.public, &t).ok());
        assert_eq!(
            measured_permutations(policy, &run, &proof.unwrap_or_default()),
            transcript_permutations(policy) as u64
        );
    }
    // `soundcalc/tests/test_rvm.py` pins the same counts.
    let production = [
        (Policy::ADAPTER_N24, 236),
        (Policy::SHRINK_N20, 199),
        (Policy::CORE_SHRINK_N19, 163),
    ];
    for (policy, count) in production {
        assert_eq!(transcript_permutations(policy), count);
    }
}

#[test]
#[cfg_attr(
    debug_assertions,
    ignore = "production proof of work needs a release build"
)]
fn core_shrink_production_proof() {
    let program = full_program();
    let run = run_program(&program, &[]);
    let policy = Policy::CORE_SHRINK_N19;
    let trace = compile(&run.execution, policy.row_log());
    assert!(trace.is_some());
    let Some(trace) = trace else { return };
    let proof = prove(policy, run.public, &trace).unwrap_or_default();
    assert_eq!(
        measured_permutations(policy, &run, &proof),
        transcript_permutations(policy) as u64
    );
    let mut bad = proof;
    bad[200] ^= 1;
    assert!(verify(policy, run.public, trace.program, &bad).is_err());
}

/// Recompute the rest of the first permutation after changing its state at
/// the start of the second or third row, and store the wrong output.
fn forge_permutation(row: usize) -> Run {
    let (mut run, cells) = forgery();
    run.add(row, 0, Fp::ONE);
    let mut s: [Ef; 16] = core::array::from_fn(|i| Ef::from_base(run.get(row, i)));
    let store = |run: &mut Run, row, col, s: &[Ef; 16]| {
        for (i, x) in s.iter().enumerate() {
            run.set(row, col + i, x.0[0]);
        }
    };
    if row == 1 {
        for j in 0..22 {
            s[0] = sbox(s[0] + partial_key(j));
            run.set(1, p2::PARTIAL + j, s[0].0[0]);
            internal(&mut s);
        }
        s = full(&s, 4);
        store(&mut run, 1, p2::F5, &s);
        s = full(&s, 5);
        store(&mut run, 2, p2::F6, &s);
    }
    s = full(&s, 6);
    store(&mut run, 2, p2::F7, &s);
    s = full(&s, 7);
    store(&mut run, 2, p2::OUT, &s);
    for (i, x) in (0u32..).zip(&s) {
        let (at, col) = run.ram(Var(cells.output.0 + i));
        run.set(at, col, x.0[0]);
        let i = i as usize;
        let write = run.trace.layout.xp_start() + 2 + i / 8;
        let new = xfer::CELLS + xfer::STRIDE * (i % 8) + xfer::NEW;
        run.set(write, new, x.0[0]);
    }
    run
}

#[test]
fn forged_poseidon2_rounds() {
    forge_permutation(1).assert_rejected(&[0]);
    forge_permutation(2).assert_rejected(&[1]);
}

#[test]
fn forged_fold_point() {
    // The coset point has a hidden extension limb in memory.
    let mut b = builder();
    let (leaf, params, out) = (b.alloc_array(16), b.alloc_array(5), b.alloc());
    b.hint(params);
    b.coset_fold(leaf, params, out);
    let program = finish(b);
    let mut execution = run_program(&program, &[Ef::from_u64(3)]).execution;
    let hidden = Ef([Fp::from_u64(3), Fp::ONE, Fp::ZERO]);
    let write = execution.cpu[18].accesses[3].as_mut();
    assert!(write.as_ref().is_some_and(|w| w.addr == params.0));
    if let Some(write) = write {
        write.new = hidden;
    }
    // The call reads its operand cells before the transfer does.
    let operand = execution.cpu[19].accesses[1].as_mut();
    for read in operand
        .into_iter()
        .chain([&mut execution.coset_folds[0].params[0]])
    {
        assert_eq!(read.addr, params.0);
        (read.old, read.new) = (hidden, hidden);
    }
    for cell in &mut execution.ram {
        if cell.0 == params.0 {
            cell.1 = hidden;
        }
    }
    let run = edited(execution);
    run.assert_rejected(&[run.trace.layout.xf_start() + 2]);
}

#[test]
fn forged_auxiliary_table() {
    // An unbalanced bus, hidden in the running sum or in one pair of terms.
    let (mut run, _) = forgery();
    let l = run.trace.layout;
    run.add(l.range_start(), 3, Fp::ONE);
    let words = public_words(run.public).unwrap_or_default();
    let relation = Relation::new(l, run.trace.program, &words, [ext(50), ext(60)], ext(70));
    let Some(relation) = relation else {
        unreachable!("no pole")
    };
    let aux = auxiliary(&run.trace, &relation).unwrap_or_default();
    let at = |row, col| slot(row, col, l.row_log);
    let value = |aux: &[Fp], row, col| Ef([0, 1, 2].map(|i| aux[at(row, col + i)]));
    // The honest table shows how much is missing.
    let clean = auxiliary(&forgery().0.trace, &relation).unwrap_or_default();
    let last = l.rows() - 1;
    let missing = value(&clean, last, SUM) - value(&aux, last, SUM);
    assert_ne!(missing, Ef::ZERO);
    let shift = |aux: &mut [Fp], from: usize| {
        for row in from..l.rows() {
            for i in 0..3 {
                aux[at(row, SUM + i)] += missing.0[i];
            }
        }
    };
    let check = |aux: &[Fp]| violations(&run.trace, aux, &relation);
    assert_eq!(check(&aux), [last]);
    let mut first = aux.clone();
    shift(&mut first, 0);
    assert_eq!(check(&first), [0]);
    let mut middle = aux.clone();
    shift(&mut middle, 10);
    assert_eq!(check(&middle), [9]);
    let mut pair = aux;
    shift(&mut pair, 10);
    for i in 0..3 {
        pair[at(9, INV + i)] += missing.0[i];
    }
    assert_eq!(check(&pair), [9]);
}
