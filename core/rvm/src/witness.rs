//! Trace of a complete circuit and a row-by-row self check.

use alloc::{vec, vec::Vec};
use rayon::prelude::*;
use starkryoshka_field::{Ef, Fp};
use starkryoshka_transcript::poseidon2::{Digest, Poseidon2};

use crate::{
    RvmError,
    air::{Air, Native, PUBLIC_CELL, PUBLIC_WORDS, Relation, Row, evaluate, terms},
    circuit::{Digits, Finished, Fold, Link},
    layout::{
        COLS, INV, Layout, PAIRS, PORTS, SUM, TERMS, ctl, digits, equality, fold, p2,
        sbox as seventh, slot, small,
    },
};

// Split all columns at identical row boundaries, so every job can write
// its rows directly into the final table without a row-major copy.
fn stripes(table: &mut [Fp], height: usize, block: usize) -> Vec<Vec<&mut [Fp]>> {
    let mut jobs: Vec<_> = (0..height.div_ceil(block))
        .map(|_| Vec::with_capacity(COLS))
        .collect();
    for column in table.chunks_exact_mut(height) {
        for (job, slice) in jobs.iter_mut().zip(column.chunks_mut(block)) {
            job.push(slice);
        }
    }
    jobs
}

/// Build a column-major lookup witness with an exclusive running sum in
/// columns 0..3. The callback writes the remaining cells and returns the
/// row's contribution. Callers decide whether the final total must vanish.
///
/// # Errors
/// Rejects invalid dimensions, worker startup failures and row errors.
pub fn lookup_table(
    height: usize,
    fill: impl Fn(usize, &mut [Fp; COLS]) -> Result<Ef, RvmError> + Sync,
) -> Result<(Vec<Fp>, Ef), RvmError> {
    lookup_blocks(height, |start, rows, sums| {
        for (r, (cells, sum)) in rows.iter_mut().zip(sums).enumerate() {
            *sum = fill(start + r, cells)?;
        }
        Ok(())
    })
}

/// Batched variant of [`lookup_table`]. Fill consecutive rows and their
/// contributions together, for example to share a single inversion.
///
/// # Errors
/// Propagates invalid dimensions, worker startup failures and block errors.
pub fn lookup_blocks(
    height: usize,
    fill: impl Fn(usize, &mut [[Fp; COLS]], &mut [Ef]) -> Result<(), RvmError> + Sync,
) -> Result<(Vec<Fp>, Ef), RvmError> {
    const BLOCK: usize = 1024;
    if height == 0 || height > isize::MAX as usize / core::mem::size_of::<[Fp; COLS]>() {
        return Err(RvmError::Statement);
    }
    let mut table = vec![Fp::ZERO; height * COLS];
    let mut jobs = stripes(&mut table, height, BLOCK);
    let pool = starkryoshka_transcript::prover_pool()?;
    let totals = pool.install(|| {
        jobs.par_iter_mut()
            .enumerate()
            .map(|(block, columns)| {
                let mut sum = Ef::ZERO;
                let len = columns[0].len();
                let mut rows = vec![[Fp::ZERO; COLS]; len];
                let mut sums = vec![Ef::ZERO; len];
                fill(block * BLOCK, &mut rows, &mut sums)?;
                for (r, (mut cells, contribution)) in rows.into_iter().zip(sums).enumerate() {
                    cells[SUM..SUM + 3].copy_from_slice(&sum.0);
                    for (column, value) in columns.iter_mut().zip(cells) {
                        column[r] = value;
                    }
                    sum += contribution;
                }
                Ok(sum)
            })
            .collect::<Result<Vec<_>, RvmError>>()
    })?;
    // Prefix only the small vector of block totals in row order.
    let mut total = Ef::ZERO;
    for (columns, offset) in jobs.iter_mut().zip(totals) {
        for (column, value) in columns[SUM..SUM + 3].iter_mut().zip(total.0) {
            for cell in &mut **column {
                *cell += value;
            }
        }
        total += offset;
    }
    Ok((table, total))
}

#[test]
fn lookup_prefix_across_partial_blocks() -> Result<(), RvmError> {
    const N: usize = 2051;
    let contribution = |i| Ef([Fp::from_u64(i), Fp::MINUS_ONE, Fp::TWO]);
    let (table, total) = lookup_table(N, |i, row| {
        row[COLS - 1] = Fp::from_u64(i as u64);
        Ok(contribution(i as u64))
    })?;
    let mut sum = Ef::ZERO;
    for i in 0..N {
        assert_eq!(sum, Ef(core::array::from_fn(|k| table[k * N + i])));
        assert_eq!(table[(COLS - 1) * N + i], Fp::from_u64(i as u64));
        sum += contribution(i as u64);
    }
    assert_eq!(sum, total);
    assert_eq!(
        lookup_table(N, |i, _| if i == 1024 {
            Err(RvmError::Relation)
        } else {
            Ok(Ef::ZERO)
        }),
        Err(RvmError::Relation)
    );
    Ok(())
}

/// First committed table of a relation: the generic machine by default.
#[derive(Clone, Debug)]
pub struct Trace<M = Layout> {
    /// Column-major `main` table.
    pub main: Vec<Fp>,
    /// The relation: block sizes of the generic machine, or a dedicated AIR.
    pub layout: M,
    /// Program digest.
    pub program: Digest,
}

// Cells of the state after each full round.
const FULL: [(usize, usize); 8] = [
    (0, p2::F1),
    (0, p2::F1 + 16),
    (0, p2::F1 + 32),
    (1, p2::F4),
    (1, p2::F5),
    (2, p2::F6),
    (2, p2::F7),
    (2, p2::OUT),
];

/// Columns of the three rows of one permutation. Returns its output.
pub(crate) fn permutation(input: &[Fp; 16], mut set: impl FnMut(usize, usize, Fp)) -> [Fp; 16] {
    let (states, partial) = Poseidon2::trace(input);
    lay_out(input, &states, &partial, &mut set);
    states[7]
}

fn lay_out(
    input: &[Fp; 16],
    states: &[[Fp; 16]; 8],
    partial: &[Fp; 22],
    set: &mut impl FnMut(usize, usize, Fp),
) {
    let mut all = |row, at, values: &[Fp]| {
        for (i, &x) in values.iter().enumerate() {
            set(row, at + i, x);
        }
    };
    all(0, p2::S_IN, input);
    for ((row, at), state) in FULL.into_iter().zip(states) {
        all(row, at, state);
    }
    all(1, p2::PARTIAL, partial);
    all(1, p2::CARRY, &input[..4]);
    all(2, p2::CARRY, &input[..4]);
}

/// The same columns from the gadgets of the AIR, with an error added to one
/// lane after one round, counting all 30 rounds.
#[cfg(test)]
pub(crate) fn faulty_permutation(
    input: &[Fp; 16],
    error: Option<(usize, usize)>,
    mut set: impl FnMut(usize, usize, Fp),
) {
    use crate::gadgets::{external, full, internal, partial_key, sbox};

    let mut s = input.map(Ef::from_base);
    external(&mut s);
    let mut partial = [Fp::ZERO; 22];
    let states = core::array::from_fn(|r| {
        if r == 4 {
            for (j, y) in partial.iter_mut().enumerate() {
                s[0] = sbox(s[0] + partial_key(j));
                if error == Some((4 + j, 0)) {
                    s[0] += Ef::ONE;
                }
                *y = s[0].0[0];
                internal(&mut s);
            }
        }
        s = full(&s, r);
        let round = if r < 4 { r } else { r + 22 };
        if let Some((_, lane)) = error.filter(|e| e.0 == round) {
            s[lane] += Ef::ONE;
        }
        s.map(|x| x.0[0])
    });
    lay_out(input, &states, &partial, &mut set);
}

#[test]
fn traced_permutation_matches_the_gadgets() {
    let mut input: [Fp; 16] = core::array::from_fn(|i| Fp::from_u64(i as u64));
    for case in 0..64 {
        let mut cells = [[Fp::ZERO; COLS]; 3];
        let output = permutation(&input, |r, c, v| cells[r][c] = v);
        let mut expected = [[Fp::ZERO; COLS]; 3];
        faulty_permutation(&input, None, |r, c, v| expected[r][c] = v);
        assert_eq!(cells, expected);
        let mut state = input;
        Poseidon2::permute(&mut state);
        assert_eq!(state, output);
        input = state;
        input[case % 16] = [Fp::ZERO, Fp::MINUS_ONE][case / 16 % 2];
    }
}

struct Builder {
    main: Vec<Fp>,
    layout: Layout,
    memory: Vec<Ef>,
    reads: Vec<u64>,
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
    fn get(&self, address: usize) -> Ef {
        self.memory[address]
    }
    fn port(&mut self, row: usize, k: usize, address: usize) -> Ef {
        let v = self.memory[address];
        self.reads[address] += 1;
        self.set_all(row, 3 * k, &v.0);
        v
    }
    fn permutations(&mut self, inputs: &[[Fp; 16]]) {
        const BLOCK: usize = 256;
        let mut jobs = stripes(&mut self.main, self.layout.rows(), 3 * BLOCK);
        let write = |(columns, inputs): (&mut Vec<&mut [Fp]>, &[[Fp; 16]])| {
            for (i, input) in inputs.iter().enumerate() {
                permutation(input, |r, c, value| columns[c][3 * i + r] = value);
            }
        };
        if let Ok(pool) = starkryoshka_transcript::prover_pool() {
            pool.install(|| {
                jobs.par_iter_mut()
                    .zip(inputs.par_chunks(BLOCK))
                    .for_each(write);
            });
        } else {
            jobs.iter_mut().zip(inputs.chunks(BLOCK)).for_each(write);
        }
    }
    /// Count the reads of the block that the next permutation absorbs.
    fn block(&mut self, address: usize) {
        for reads in &mut self.reads[address..address + 4] {
            *reads += 1;
        }
    }
    fn link(&mut self, permutation: usize, link: &Link, read: Option<usize>) {
        // The previous permutation decides how this one continues.
        let row = 3 * permutation - 1;
        let address = read.unwrap_or(0);
        self.set(row, p2::READ, small(address));
        if read.is_some() {
            self.block(address);
            if link.base {
                self.reads[address + 4] += 1;
                self.reads[address + 5] += 1;
                self.set(row, p2::NEXT_GENERATOR, Fp::ONE);
            }
        }
        if let Some(b) = link.node {
            self.set(row, p2::NODE, Fp::ONE);
            self.set(row, p2::BITS, small(b & 1));
            self.set(row, p2::BITS + 1, small(b >> 1));
        } else if !link.first {
            self.set(row, p2::ABSORB, Fp::ONE);
        }
        if !link.first {
            self.set(row, p2::NEXT_POINT, link.point);
            self.set(row, p2::NEXT_GENERATOR, link.generator);
        }
        let row = row + 3;
        let state = [
            small(address + 4),
            small(usize::from(link.node.is_none() && !link.base)),
            link.index,
            link.point,
            link.generator,
            // Overwritten unless the chain ends here.
            link.point,
        ];
        self.set_all(row, p2::ADDRESS, &state);
    }
    fn fold(&mut self, row: usize, f: &Fold, control: &[[usize; PORTS]]) {
        let (first, second) = (&control[0], &control[1]);
        if f.leaves[1].is_some() {
            for k in 0..12 {
                self.port(row, k, first[12 + k / 6] + k % 6);
            }
            self.port(row, fold::BATCH_PORT, first[14]);
        } else {
            for k in 0..PORTS {
                self.port(row, k, first[12] + k);
            }
        }
        for (i, v) in f.middle.iter().enumerate() {
            self.set_all(row, fold::MID + 3 * i, &v.0);
        }
        let row = row + 1;
        for i in 0..4 {
            self.port(row, fold::COIN_PORT + i, second[12] + i);
        }
        self.port(row, fold::OUT_PORT, second[13]);
        self.port(row, fold::POINT_PORT, second[13] + 1);
        self.port(row, fold::INDEX_PORT, second[14]);
        let generator = self.port(row, fold::GENERATOR_PORT, second[15]).0[0];
        for (i, _) in f.roots.iter().enumerate().filter(|r| r.1.is_some()) {
            for j in 0..2 {
                self.port(row, fold::ROOT_PORT + 2 * i + j, second[i] + j);
            }
        }
        let index = self.get(second[14]).0[0].as_u64();
        let x = Fp::COSET_SHIFT * generator.pow(index);
        let inverse = x.inv().unwrap_or(Fp::ZERO);
        let powers = [1, 2, 4].map(|e| inverse.pow(e));
        self.set_all(row, fold::INVERSES, &powers);
        self.set(row, fold::INVERSE8, inverse.pow(8));
        self.set(row, fold::X, x);
    }
    fn digits(&mut self, row: usize, d: &Digits, control: &[usize; PORTS]) {
        let v = self.port(row, 0, control[12]).0[0].as_u64();
        self.port(row, 1, control[13]);
        debug_assert!((digits::MIN..=digits::MIN + digits::FLAGS).contains(&d.width));
        for i in 0..32 {
            self.set(row, digits::DIGITS + i, Fp::from_u64(v >> (2 * i) & 3));
        }
        let gap = Fp::from_u64(v >> 32) - Fp::from_u64((1 << 32) - 1);
        self.set(row, digits::INVERSE, gap.inv().unwrap_or(Fp::ZERO));
    }
    fn equality(&mut self, row: usize, control: &[usize; PORTS]) {
        let coins: [Ef; 8] = core::array::from_fn(|i| self.port(row, i, control[12] + i));
        let at = equality::POINT_PORT;
        let mut x = self.port(row, at, control[13]);
        let mut w = self.port(row, at + 1, control[14]);
        self.port(row, at + 2, control[15]);
        self.port(row, at + 3, control[15] + 1);
        for i in 0..3 {
            for c in &coins[2 * i..2 * i + 2] {
                w *= Ef::ONE + *c * (x - Ef::ONE);
                x = x.square();
            }
            self.set_all(row, equality::POINTS + 3 * i, &x.0);
            self.set_all(row, equality::WEIGHTS + 3 * i, &w.0);
        }
    }
}

impl Finished {
    /// Lay out the whole circuit.
    #[must_use]
    pub fn trace(&self) -> Trace {
        let (c, l) = (&self.circuit, self.layout);
        let (mut hash, state) = self.hash_states();
        let memory = self.memory(&state);
        let mut b = Builder {
            main: vec![Fp::ZERO; COLS * l.rows()],
            layout: l,
            reads: vec![0; memory.len()],
            memory,
        };
        hash.insert(0, [Fp::ZERO; 16]);
        hash.extend_from_slice(&c.blocks);
        hash.extend(c.chain.iter().map(|link| link.input));
        b.permutations(&hash);
        drop(hash);
        for i in 0..l.transcript {
            b.block(l.tape_in() + 4 * i);
            b.block(l.tape_out() + 4 * i);
        }
        let first = 1 + l.hash + l.transcript;
        for (i, link) in c.chain.iter().enumerate() {
            b.link(first + i, link, link.read.map(|v| self.address(v)));
        }

        let controls = self.controls();
        let start = l.program_start();
        for (i, control) in controls.iter().enumerate() {
            b.set_all(start + i, ctl::ADDRESS, &control.map(small));
        }
        for (i, f) in c.folds.iter().flatten().enumerate() {
            b.fold(start + 2 * i, f, &controls[2 * i..2 * i + 2]);
        }
        for (i, d) in c.digits.iter().enumerate() {
            let row = l.digits_start() + i;
            b.digits(row, d, &controls[row - start]);
        }
        for i in 0..l.equality {
            let row = l.equality_start() + i;
            b.equality(row, &controls[row - start]);
        }
        for row in l.dots_start()..l.memory_start() {
            let control = &controls[row - start];
            let wired = if (l.sboxes_start()..l.gates_start()).contains(&row) {
                for i in 0..4 {
                    let x = b.get(control[i]) + b.get(control[4 + i]);
                    b.set_all(row, seventh::CUBE + 3 * i, &(x.square() * x).0);
                }
                12
            } else {
                PORTS
            };
            for (k, &address) in control[..wired].iter().enumerate() {
                b.port(row, k, address);
            }
        }
        for reads in &mut b.reads[PUBLIC_CELL..PUBLIC_CELL + PUBLIC_WORDS] {
            *reads += 1;
        }
        for i in 0..b.memory.len() {
            let row = l.memory_start() + i / PORTS;
            let (v, reads) = (b.memory[i], b.reads[i]);
            b.set_all(row, 3 * (i % PORTS), &v.0);
            b.set(row, ctl::ADDRESS + i % PORTS, Fp::from_u64(reads));
        }
        Trace {
            main: b.main,
            layout: l,
            program: [state[0], state[1], state[2], state[3]],
        }
    }
}

/// One row of both tables.
#[must_use]
pub(crate) fn row(main: &[Fp], aux: &[Fp], index: usize, row_log: usize) -> Row<Ef> {
    let at = |t: &[Fp], r: usize, c: usize| {
        if r >> row_log == 0 {
            Ef::from_base(t[slot(r, c, row_log)])
        } else {
            Ef::ZERO
        }
    };
    Row::new(
        |c| at(main, index, c),
        |c| at(main, index + 1, c),
        |c| at(aux, index, c),
        |c| at(aux, index + 1, c),
    )
}

/// Second table: paired lookup terms and their running sum. An unbalanced
/// bus is not detected here; it violates the constraint of the last row.
#[must_use]
pub fn auxiliary<M: Air>(trace: &Trace<M>, relation: &Relation<Ef>) -> Option<Vec<Fp>> {
    let (l, row_log) = (&trace.layout, trace.layout.row_log());
    let n = 1 << row_log;
    let (aux, _) = lookup_table(n, |r, cells| {
        let at = |i, c| Ef::from_base(trace.main[slot(i, c, row_log)]);
        let row = Row::new(
            |c| at(r, c),
            |c| if r + 1 < n { at(r + 1, c) } else { Ef::ZERO },
            |_| Ef::ZERO,
            |_| Ef::ZERO,
        );
        let t = terms(l, &row, &l.selectors_at_row(r), relation);
        let mut inverse = t.den;
        Ef::batch_inv_in_place(&mut inverse, &mut [Ef::ZERO; TERMS])
            .map_err(|_| RvmError::Relation)?;
        let mut sum = Ef::ZERO;
        for k in 0..PAIRS {
            let x = t.num[2 * k] * inverse[2 * k] + t.num[2 * k + 1] * inverse[2 * k + 1];
            cells[INV + 3 * k..INV + 3 * k + 3].copy_from_slice(&x.0);
            sum += x;
        }
        Ok(sum)
    })
    .ok()?;
    Some(aux)
}

/// Rows whose batched constraint is nonzero.
#[must_use]
pub fn violations<M: Air>(trace: &Trace<M>, aux: &[Fp], relation: &Relation<Ef>) -> Vec<usize> {
    let (l, row_log) = (&trace.layout, trace.layout.row_log());
    (0..1 << row_log)
        .into_par_iter()
        .filter(|&r| {
            let row = row(&trace.main, aux, r, row_log);
            evaluate(l, &mut Native, &row, &l.selectors_at_row(r), relation) != Ef::ZERO
        })
        .collect()
}
