//! Trace builder and a row-by-row self check.

use alloc::{vec, vec::Vec};
use rayon::prelude::*;
use starkryoshka_circuit_dsl::stage_b::air::{external, full, internal, partial_key, sbox, triple};
use starkryoshka_field::{Ef, Fp};
use starkryoshka_transcript::poseidon2::{Digest, Poseidon2};

use crate::{
    air::{Relation, Row, evaluate, terms},
    emu::{CosetFoldCall, ExecutionTrace, MemAccess, Poseidon2Call},
    isa::{SyscallTag, rom_capacity},
    layout::{
        BlockLayout, COLS, INV, MAX_ROW_LOG, NEXT_COLS, PAIRS, RAM_WIDTH, RANGE_WIDTH_LOG,
        ROM_WIDTH, SUM, cpu, fold, p2, ram, rom, selectors_at_row, slot, small, xfer,
    },
};

/// First committed table with its public statement.
#[derive(Clone, Debug)]
pub struct Trace {
    /// Column-major `main` table.
    pub main: Vec<Fp>,
    /// Public block sizes.
    pub layout: BlockLayout,
    /// Program digest.
    pub program: Digest,
}

struct Builder {
    main: Vec<Fp>,
    layout: BlockLayout,
    range: Vec<u64>,
}

impl Builder {
    fn set(&mut self, row: usize, col: usize, v: Fp) {
        self.main[slot(row, col, self.layout.row_log)] = v;
    }
    fn set_all(&mut self, row: usize, col: usize, values: &[Fp]) {
        for (i, &v) in values.iter().enumerate() {
            self.set(row, col + i, v);
        }
    }
    fn time(&mut self, row: usize, ts: usize, high: usize, a: &MemAccess) -> Option<()> {
        let elapsed = a.now.checked_sub(a.before)?.checked_sub(1)? as usize;
        let bits = self.layout.limb_bits();
        let (lo, hi) = (elapsed & ((1 << bits) - 1), elapsed >> bits);
        *self.range.get_mut(lo)? += 1;
        *self.range.get_mut(hi)? += 1;
        self.set(row, ts, small(a.before as usize));
        self.set(row, high, small(hi));
        Some(())
    }
    fn permutation(&mut self, index: usize, input: &[Fp; 16]) {
        let row = 3 * index;
        let lift = |s: &[Ef; 16]| s.map(|x| x.0[0]);
        self.set_all(row, p2::S_IN, input);
        let mut s = input.map(Ef::from_base);
        external(&mut s);
        for (r, (at_row, at)) in [
            (row, p2::F1),
            (row, p2::F2),
            (row, p2::F3),
            (row + 1, p2::F4),
        ]
        .into_iter()
        .enumerate()
        {
            s = full(&s, r);
            self.set_all(at_row, at, &lift(&s));
        }
        for j in 0..22 {
            s[0] = sbox(s[0] + partial_key(j));
            self.set(row + 1, p2::PARTIAL + j, s[0].0[0]);
            internal(&mut s);
        }
        for (r, (at_row, at)) in [
            (row + 1, p2::F5),
            (row + 2, p2::F6),
            (row + 2, p2::F7),
            (row + 2, p2::OUT),
        ]
        .into_iter()
        .enumerate()
        {
            s = full(&s, r + 4);
            self.set_all(at_row, at, &lift(&s));
        }
    }
    fn cell(&mut self, row: usize, k: usize, a: &MemAccess) -> Option<()> {
        let at = xfer::CELLS + xfer::STRIDE * k;
        self.set_all(row, at + xfer::OLD, &a.old.0);
        self.time(row, at + xfer::TS, at + xfer::HI, a)
    }
    fn poseidon2(&mut self, index: usize, call: &Poseidon2Call) -> Option<()> {
        self.permutation(index, &call.reads.map(|r| r.old.0[0]));
        let first = self.layout.xp_start() + 4 * index;
        let header = [call.writes[0].addr, call.reads[0].addr, 0, call.clock];
        for (j, cells) in call
            .reads
            .as_chunks::<8>()
            .0
            .iter()
            .chain(call.writes.as_chunks::<8>().0)
            .enumerate()
        {
            self.set_all(first + j, xfer::RD, &header.map(|x| small(x as usize)));
            for (k, a) in cells.iter().enumerate() {
                self.cell(first + j, k, a)?;
                if j >= 2 {
                    let at = xfer::CELLS + xfer::STRIDE * k + xfer::NEW;
                    self.set(first + j, at, a.new.0[0]);
                }
            }
        }
        Some(())
    }
    fn coset_fold(&mut self, index: usize, call: &CosetFoldCall) -> Option<()> {
        let row = self.layout.fold_start() + 2 * index;
        let (middle, _) = call.evaluate();
        for (i, a) in call.leaf.iter().enumerate() {
            self.set_all(row, fold::LEAF + 3 * i, &a.old.0);
        }
        for (i, v) in middle.iter().enumerate() {
            self.set_all(row, fold::MID + 3 * i, &v.0);
        }
        for (i, x) in call.points().iter().enumerate() {
            self.set(row + 1, fold::XS + i, x.0[0]);
            self.set_all(row + 1, fold::COINS + 3 * i, &call.params[i + 1].old.0);
        }
        self.set_all(row + 1, fold::OUT, &call.output.new.0);
        let first = self.layout.xf_start() + 3 * index;
        let header = [
            call.output.addr,
            call.leaf[0].addr,
            call.params[0].addr,
            call.clock,
        ];
        for j in 0..3 {
            self.set_all(first + j, xfer::RD, &header.map(|x| small(x as usize)));
        }
        for (k, a) in call.leaf.iter().enumerate() {
            self.cell(first + k / 8, k % 8, a)?;
        }
        for (k, a) in call.params.iter().chain([&call.output]).enumerate() {
            self.cell(first + 2, k, a)?;
        }
        self.set_all(first + 2, xfer::FOLDED, &call.output.new.0);
        Some(())
    }
}

/// Smallest layout of at least `min_row_log` that holds the execution.
fn fit(trace: &ExecutionTrace, min_row_log: usize) -> Option<BlockLayout> {
    let cells = trace.ram.last()?.0 as usize + 1;
    (min_row_log..=MAX_ROW_LOG)
        .map(|row_log| BlockLayout {
            row_log,
            n_sys: trace.poseidon2.len(),
            n_fold: trace.coset_folds.len(),
            n_cpu: trace.cpu.len(),
            n_ram: cells.div_ceil(RAM_WIDTH),
            n_instr: trace.program.instructions.len(),
        })
        .find(|l| l.is_valid())
}

/// Lay out an execution in the smallest trace of at least `min_row_log`.
/// Returns `None` if it does not fit.
#[must_use]
pub fn compile(trace: &ExecutionTrace, min_row_log: usize) -> Option<Trace> {
    let layout = fit(trace, min_row_log)?;
    let mut b = Builder {
        main: vec![Fp::ZERO; COLS * layout.rows()],
        layout,
        range: vec![0; 1 << layout.limb_bits()],
    };
    for (i, call) in trace.poseidon2.iter().enumerate() {
        b.poseidon2(i, call)?;
    }
    for (i, call) in trace.coset_folds.iter().enumerate() {
        b.coset_fold(i, call)?;
    }
    let mut fetches = vec![0u64; layout.n_instr];
    for (i, step) in trace.cpu.iter().enumerate() {
        let row = layout.cpu_start() + i;
        *fetches.get_mut(step.pc as usize)? += 1;
        let words = step.ins.words();
        b.set(row, cpu::PC, small(step.pc as usize));
        b.set(row, cpu::NEXT_PC, small(step.next_pc as usize));
        b.set(row, cpu::OP + step.ins.opcode.index(), Fp::ONE);
        b.set_all(row, cpu::RD, &words[1..]);
        b.set(row, cpu::ADDR, small(step.addr as usize));
        let [read1, read2, _, write] = step.accesses.map(Option::unwrap_or_default);
        b.set_all(row, cpu::A, &read1.old.0);
        b.set_all(row, cpu::B, &read2.old.0);
        b.set_all(row, cpu::C, &write.new.0);
        b.set_all(row, cpu::OLD, &write.old.0);
        for (k, a) in step.accesses.iter().enumerate() {
            if let Some(a) = a {
                b.time(row, cpu::TS + k, cpu::HI + k, a)?;
            }
        }
        match step.ins.opcode {
            crate::isa::Opcode::BranchNe if step.ins.imm[1] == Fp::ZERO => {
                if let Some(inverse) = (read1.old - read2.old).inv() {
                    b.set(row, cpu::TAKEN, Fp::ONE);
                    b.set_all(row, cpu::DIFF_INV, &inverse.0);
                }
            }
            crate::isa::Opcode::Syscall => {
                let flag = match SyscallTag::from_u64(words[4].as_u64())? {
                    SyscallTag::PublicIo => cpu::SYS_PUB,
                    SyscallTag::Halt => cpu::SYS_HALT,
                    SyscallTag::Poseidon2 | SyscallTag::CosetFold => cpu::SYS_BUS,
                };
                b.set(row, flag, Fp::ONE);
            }
            _ => {}
        }
    }
    for &(addr, value, time) in &trace.ram {
        let addr = addr as usize;
        let row = layout.ram_start() + addr / RAM_WIDTH;
        let at = ram::STRIDE * (addr % RAM_WIDTH);
        b.set_all(row, at, &value.0);
        b.set(row, at + 3, small(time as usize));
    }
    let mut capacity = rom_capacity(layout.n_instr);
    for i in 0..layout.n_rom() {
        let row = layout.rom_start() + i;
        let words = trace.program.rom_row(i);
        b.set_all(row, rom::CAP, &capacity);
        b.set_all(row, rom::WORDS, &words);
        for k in 0..ROM_WIDTH {
            let count = fetches.get(ROM_WIDTH * i + k).copied().unwrap_or(0);
            b.set(row, rom::MULT + k, Fp::from_u64(count));
        }
        let mut state = [Fp::ZERO; 16];
        state[12..].copy_from_slice(&capacity);
        for (p, (rate, at)) in [(&words[..12], rom::MID), (&words[12..], rom::OUT)]
            .into_iter()
            .enumerate()
        {
            state[..12].fill(Fp::ZERO);
            state[..rate.len()].copy_from_slice(rate);
            b.permutation(layout.n_sys + 2 * i + p, &state);
            Poseidon2::permute(&mut state);
            b.set_all(row, at, &state);
        }
        capacity.copy_from_slice(&state[12..]);
    }
    for i in 0..b.range.len() {
        let row = layout.range_start() + (i >> RANGE_WIDTH_LOG);
        let count = Fp::from_u64(b.range[i]);
        b.set(row, i % (1 << RANGE_WIDTH_LOG), count);
    }
    Some(Trace {
        main: b.main,
        layout,
        program: trace.program.program_hash(),
    })
}

/// One row of both tables.
#[must_use]
pub(crate) fn row(main: &[Fp], aux: &[Fp], index: usize, row_log: usize) -> Row {
    let next = index + 1;
    let at = |t: &[Fp], r: usize, c: usize| {
        if r >> row_log == 0 {
            Ef::from_base(t[slot(r, c, row_log)])
        } else {
            Ef::ZERO
        }
    };
    Row {
        main: core::array::from_fn(|c| at(main, index, c)),
        aux: core::array::from_fn(|c| at(aux, index, c)),
        next: core::array::from_fn::<_, NEXT_COLS, _>(|c| at(main, next, c)),
        sum_next: triple(&core::array::from_fn::<_, 3, _>(|c| at(aux, next, SUM + c))),
    }
}

/// Second table: paired lookup terms and their running sum. An unbalanced
/// bus is not detected here; it violates the constraint of the last row.
#[must_use]
pub fn auxiliary(trace: &Trace, relation: &Relation) -> Option<Vec<Fp>> {
    let l = trace.layout;
    let n = l.rows();
    let none = vec![Fp::ZERO; COLS * n];
    let pairs = (0..n)
        .into_par_iter()
        .map(|r| {
            let row = row(&trace.main, &none, r, l.row_log);
            let t = terms(&row, &selectors_at_row(l, r), relation);
            let mut out = [Ef::ZERO; PAIRS];
            let mut inverse = t.den;
            Ef::batch_inv_in_place(&mut inverse, &mut [Ef::ZERO; crate::layout::TERMS]).ok()?;
            for (k, x) in out.iter_mut().enumerate() {
                *x = t.num[2 * k] * inverse[2 * k] + t.num[2 * k + 1] * inverse[2 * k + 1];
            }
            Some(out)
        })
        .collect::<Option<Vec<_>>>()?;
    let mut aux = none;
    let mut sum = Ef::ZERO;
    for (r, row) in pairs.iter().enumerate() {
        for i in 0..3 {
            aux[slot(r, SUM + i, l.row_log)] = sum.0[i];
        }
        for (k, x) in row.iter().enumerate() {
            for i in 0..3 {
                aux[slot(r, INV + 3 * k + i, l.row_log)] = x.0[i];
            }
            sum += *x;
        }
    }
    Some(aux)
}

/// Rows whose batched constraint is nonzero.
#[must_use]
pub fn violations(trace: &Trace, aux: &[Fp], relation: &Relation) -> Vec<usize> {
    let l = trace.layout;
    (0..l.rows())
        .into_par_iter()
        .filter(|&r| {
            let row = row(&trace.main, aux, r, l.row_log);
            evaluate(&row, &selectors_at_row(l, r), relation) != Ef::ZERO
        })
        .collect()
}
