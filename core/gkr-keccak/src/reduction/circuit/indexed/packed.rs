//! Prover for the two index sumchecks. Rows expand from the packed words.
//! In the address sumcheck each product reads at most eight bits of a word.
//! Equal windows of such a field stay equal under folding, so every distinct
//! window is folded and multiplied once, with the sum of its equality weights.
use super::{Channel, Duplex, E, Factors, GROUPS, Game, Layout, Result, selector, sum};
use crate::prover::kernels::{
    add_product, halve, is_zero, kernel, line, mul, polynomial, reduce, wide, xor,
};
use alloc::{vec, vec::Vec};
use core::array::from_fn;
use rayon::prelude::*;
use starkryoshka_prover_isa::Wide;

// Expanded rows held in memory once incidence streaming hands over.
const STREAMED_ROWS: usize = 1 << 19;
// Id pairs up to this count are matched through a direct table.
const DIRECT: usize = 1 << 18;

fn group_range(layout: Layout, j: usize) -> (usize, usize, usize) {
    match j {
        13 => (layout.dst - 2, layout.dst, 21),
        14 => (layout.kind - 2, layout.kind, 22),
        _ => (layout.ranges()[j].0, layout.ranges()[j].1, j),
    }
}

// Tabulated values of every gate input on Boolean addresses. Each product
// group reads at most eight bits of a word.
struct Table<'a> {
    factors: &'a Factors,
    groups: Vec<(usize, usize, Vec<E>)>,
    bytes: [E; 256],
}

impl<'a> Table<'a> {
    fn new(factors: &'a Factors) -> Self {
        let groups = (0..15)
            .map(|j| {
                let (start, end, group) = group_range(factors.layout, j);
                let table = (0..1usize << (end - start))
                    .map(|x| {
                        factors.affine[start..end]
                            .iter()
                            .enumerate()
                            .fold(E::ONE, |v, (i, &(a, b))| {
                                mul(v, if x >> i & 1 == 0 { a } else { b })
                            })
                    })
                    .collect();
                (group, factors.layout.bit(start), table)
            })
            .collect();
        Self {
            factors,
            groups,
            bytes: factors.bytes(E::ONE),
        }
    }

    // One row folded from consecutive words with an equality kernel. Fields
    // that agree on all words need no products, as the kernel sums to one.
    fn row(&self, words: &[u64], weights: &[E]) -> [E; GROUPS] {
        let layout = self.factors.layout;
        let first = words[0];
        let mixed = words.iter().fold(0, |v, &w| v | (w ^ first));
        let lookup = |shift: usize, table: &[E]| {
            let index = |w: u64| usize::from((w >> shift).to_le_bytes()[0]) & (table.len() - 1);
            let at = |w: u64| table[index(w)];
            if index(mixed) == 0 {
                at(first)
            } else {
                let mut sum = Wide::default();
                for (&w, &e) in words.iter().zip(weights) {
                    sum ^= wide(at(w), e);
                }
                reduce(sum)
            }
        };
        let mut row = [E::ZERO; GROUPS];
        for (group, shift, table) in &self.groups {
            row[*group] = lookup(*shift, table);
        }
        row[20] = lookup(layout.src, &self.bytes);
        let mut select = |w: u64, e: E| {
            let flags = w >> layout.kind;
            if flags == 0 {
                return;
            }
            let i = flags.trailing_zeros() as usize;
            if layout.factored() {
                for j in [13 + i, 16 + (flags >> 3).trailing_zeros() as usize] {
                    row[j] = xor(row[j], e);
                }
            } else {
                let v = &mut row[13 + selector(i)];
                *v = xor(*v, mul(self.factors.coeff[i], e));
            }
        };
        if mixed >> layout.kind == 0 {
            select(first, E::ONE);
        } else {
            for (&w, &e) in words.iter().zip(weights) {
                select(w, e);
            }
        }
        row
    }
}

impl Factors {
    // Coefficients of the incidence gate on the line through two rows.
    pub(super) fn incidence_terms<const D: usize>(
        &self,
        a: &[E; GROUPS],
        b: &[E; GROUPS],
    ) -> [Wide; D] {
        let l = |i: usize| line(a[i], b[i]);
        let zero = |p: &[E]| p.iter().all(|&x| is_zero(x));
        let mut flags = [[E::ZERO; 3]; 7];
        if self.layout.factored() {
            for (i, &k) in self.coeff.iter().enumerate() {
                let [p, q] = [l(13 + i / 4), l(16 + i % 4)];
                if !zero(&p) && !zero(&q) {
                    let term = polynomial::<3>(&p, &q.map(|x| mul(x, k)));
                    let flag = &mut flags[selector(i)];
                    *flag = from_fn(|j| xor(flag[j], term[j]));
                }
            }
        } else {
            for (i, flag) in flags.iter_mut().enumerate() {
                flag[..2].copy_from_slice(&l(13 + i));
            }
        }
        let active = flags.map(|f| !zero(&f));
        let mut out = [Wide::default(); 13];
        if active == [false; 7] {
            return sum::skip_linear(&out);
        }
        let square = |i: usize, j: usize| polynomial::<3>(&l(i), &l(j));
        let cube = |i: usize| polynomial::<4>(&square(i, i + 1), &l(i + 2));

        let mut value = [Wide::default(); 7];
        if active[1] || active[2] {
            let src = square(6, 7);
            add_product(&mut value, &src, &flags[1]);
            if active[2] {
                let both = polynomial::<5>(&src, &square(8, 9));
                add_product(&mut value, &both, &flags[2]);
            }
        }
        for (flag, i, j) in [(3, 7, 9), (4, 9, 20), (6, 21, 22)] {
            if active[flag] {
                add_product(&mut value, &square(i, j), &flags[flag]);
            }
        }
        let mut value = value.map(reduce);
        for (v, &x) in value.iter_mut().zip(&flags[0]) {
            *v = xor(*v, x);
        }
        let mut inner = [Wide::default(); 10];
        if !zero(&value) {
            add_product(&mut inner, &cube(0), &value);
        }
        if active[5] {
            add_product(&mut inner, &cube(10), &flags[5]);
        }
        add_product(&mut out, &inner.map(reduce), &cube(3));
        sum::skip_linear(&out)
    }

    pub(super) fn incidence_prefix<const D: usize>(
        &self,
        game: &mut Game<'_, impl Channel, impl Duplex>,
        words: &[u64],
        claim: E,
    ) -> Result<(Vec<E>, E, Vec<[E; GROUPS]>)> {
        self.streamed_incidence::<D>(game, words, claim, STREAMED_ROWS)
    }
    // Each group reads at most eight bits, so all products on Boolean
    // addresses can be tabulated once per proof. Tests lower `limit` to
    // stream several rounds from a small table.
    fn streamed_incidence<const D: usize>(
        &self,
        game: &mut Game<'_, impl Channel, impl Duplex>,
        words: &[u64],
        mut claim: E,
        limit: usize,
    ) -> Result<(Vec<E>, E, Vec<[E; GROUPS]>)> {
        if words.is_empty() {
            return Ok((Vec::new(), claim, Vec::new()));
        }
        let table = Table::new(self);
        // Stream the first rounds from packed words until the expanded
        // table fits in `limit` rows, plus half that for folding.
        // Padding has no active selector, but its affine factors still
        // participate in every fold.
        let mut point = Vec::new();
        let mut width = 1;
        loop {
            let weights = kernel(&point);
            let sums = words
                .par_chunks_exact(2 * width)
                .with_min_len(64)
                .map(|chunk| {
                    if chunk.iter().all(|&word| word == 0) {
                        return [Wide::default(); D];
                    }
                    let (a, b) = chunk.split_at(width);
                    self.incidence_terms(&table.row(a, &weights), &table.row(b, &weights))
                })
                .reduce(|| [Wide::default(); D], sum::add);
            point.push(sum::advance(game, &mut claim, sums.map(reduce))?);
            width *= 2;
            if words.len() / width <= limit {
                break;
            }
        }
        let weights = kernel(&point);
        let rows = words
            .par_chunks_exact(width)
            .with_min_len(64)
            .map(|chunk| table.row(chunk, &weights))
            .collect();
        Ok((point, claim, rows))
    }
    fn bytes(&self, scale: E) -> [E; 256] {
        from_fn(|i| {
            let value = (0..8)
                .filter(|j| i >> j & 1 != 0)
                .fold(E::ZERO, |x, j| xor(x, self.byte[j]));
            mul(value, scale)
        })
    }
    // Apply the linear selectors and byte functional before folding.
    fn linear_terms(&self, words: &[u64], scales: &[E; GROUPS]) -> Vec<E> {
        let flags: [E; 12] = from_fn(|i| mul(self.coeff[i], scales[13 + selector(i)]));
        let bytes = self.bytes(scales[20]);
        words
            .par_iter()
            .map(|&w| {
                if w == 0 {
                    E::ZERO
                } else {
                    let bits = w >> self.layout.kind;
                    let i = bits.trailing_zeros() as usize;
                    let value = if self.layout.factored() {
                        xor(
                            scales[13 + i],
                            scales[16 + (bits >> 3).trailing_zeros() as usize],
                        )
                    } else {
                        flags[i]
                    };
                    xor(value, bytes[(w >> self.layout.src & 255) as usize])
                }
            })
            .collect()
    }

    pub(super) fn address<const D: usize>(
        &self,
        game: &mut Game<'_, impl Channel, impl Duplex>,
        words: &[u64],
        r: &[E],
        scales: &[E; GROUPS],
        mut claim: E,
    ) -> Result<(Vec<E>, E)> {
        if words.is_empty() {
            return Ok((Vec::new(), claim));
        }
        let mut linear = self.linear_terms(words, scales);
        let mut fields: Vec<_> = (0..15)
            .map(|j| {
                let (start, end, group) = group_range(self.layout, j);
                Field::new(
                    &self.affine[start..end],
                    self.layout.bit(start),
                    scales[group],
                )
            })
            .collect();
        let mut point = Vec::with_capacity(r.len());
        let mut prefix = E::ONE;
        let mut high = kernel(&r[1..]);
        for (i, &x) in r.iter().enumerate() {
            let pairs = || linear.as_chunks::<2>().0.par_iter().with_min_len(256);
            let mut sums = fields
                .par_iter_mut()
                .map(|f| f.round(words, &high))
                .reduce(|| [E::ZERO; 9], |a, b| from_fn(|j| xor(a[j], b[j])));
            let ends = pairs()
                .zip(&high)
                .map(|(&[a, b], &e)| line(a, b).map(|v| wide(v, e)))
                .reduce(|| [Wide::default(); 2], sum::add);
            for (v, e) in sums.iter_mut().zip(ends) {
                *v = xor(*v, reduce(e));
            }
            // Multiply by the equality factor of this variable.
            let factor = [xor(E::ONE, x), E::ONE].map(|v| mul(v, prefix));
            let sums: [_; D] = sum::skip_linear(&polynomial::<10>(&sums, &factor));
            let c = sum::advance(game, &mut claim, sums)?;
            point.push(c);
            prefix = mul(prefix, xor(xor(E::ONE, x), c));
            linear = pairs().map(|&[a, b]| xor(a, mul(c, xor(a, b)))).collect();
            fields.par_iter_mut().for_each(|f| f.fold(c));
            if i + 1 < r.len() {
                high = halve(&high);
            }
        }
        Ok((point, claim))
    }
}

// One bit field of the address with its affine factors.
struct Field<'a> {
    factors: &'a [(E, E)],
    shift: usize,
    scale: E,
    // Distinct window of each row. Before the first round this is the field
    // itself. Left empty once most windows are distinct.
    ids: Vec<u32>,
    rows: Vec<E>,
    // Distinct windows of twice the length, as pairs of ids.
    pairs: Vec<[u32; 2]>,
    first: bool,
    dense: bool,
}

impl<'a> Field<'a> {
    fn new(factors: &'a [(E, E)], shift: usize, scale: E) -> Self {
        let rows = (0..1usize << factors.len())
            .flat_map(|x| {
                factors
                    .iter()
                    .enumerate()
                    .map(move |(i, &(a, b))| if x >> i & 1 == 0 { a } else { b })
            })
            .collect();
        Self {
            factors,
            shift,
            scale,
            ids: Vec::new(),
            rows,
            pairs: Vec::new(),
            first: true,
            dense: false,
        }
    }

    // Name the windows of the next length and add up their weights.
    fn pair(&mut self, words: &[u64], high: &[E]) -> Vec<E> {
        let count = self.rows.len() / self.factors.len();
        let mask = (1 << self.factors.len()) - 1;
        let mut windows = Windows::new(count);
        let mut ids = Vec::with_capacity(high.len());
        if self.first {
            for (&[a, b], &e) in words.as_chunks::<2>().0.iter().zip(high) {
                let id = |w: u64| u32::from((w >> self.shift).to_le_bytes()[0]) & mask;
                ids.push(windows.add([id(a), id(b)], e));
            }
            self.first = false;
        } else {
            for (&pair, &e) in self.ids.as_chunks::<2>().0.iter().zip(high) {
                ids.push(windows.add(pair, e));
            }
        }
        self.dense = 4 * windows.pairs.len() > 3 * ids.len();
        self.ids = ids;
        self.pairs = windows.pairs;
        windows.weights
    }

    fn round(&mut self, words: &[u64], high: &[E]) -> [E; 9] {
        let weights = if self.dense {
            if !self.ids.is_empty() {
                // Lay the rows out in order once and drop the names.
                let k = self.factors.len();
                self.rows = self
                    .ids
                    .iter()
                    .flat_map(|&i| &self.rows[k * i as usize..][..k])
                    .copied()
                    .collect();
                self.ids = Vec::new();
                self.pairs = Vec::new();
            }
            None
        } else {
            Some(self.pair(words, high))
        };
        let weights = weights.as_deref().unwrap_or(high);
        weights
            .par_iter()
            .enumerate()
            .with_min_len(64)
            .fold(
                || [Wide::default(); 9],
                |mut sums, (i, &e)| {
                    let (a, b) = self.ends(i);
                    let mut lines = [[E::ZERO; 2]; 8];
                    for ((l, &a), &b) in lines.iter_mut().zip(a).zip(b) {
                        *l = line(a, b);
                    }
                    lines[0] = lines[0].map(|v| mul(v, e));
                    let (low, high) = lines[..a.len()].split_at(a.len().div_ceil(2));
                    let ((p, m), (q, n)) = (expand(low), expand(high));
                    add_product(&mut sums, &p[..m], &q[..n]);
                    sums
                },
            )
            .reduce(|| [Wide::default(); 9], sum::add)
            .map(|v| mul(reduce(v), self.scale))
    }

    fn ends(&self, i: usize) -> (&[E], &[E]) {
        let k = self.factors.len();
        let [a, b] = self
            .pairs
            .get(i)
            .map_or([2 * i, 2 * i + 1], |p| p.map(|x| x as usize));
        (&self.rows[k * a..][..k], &self.rows[k * b..][..k])
    }

    fn fold(&mut self, r: E) {
        let k = self.factors.len();
        let count = if self.pairs.is_empty() {
            self.rows.len() / k / 2
        } else {
            self.pairs.len()
        };
        let mut rows = vec![E::ZERO; k * count];
        rows.par_chunks_exact_mut(k)
            .enumerate()
            .with_min_len(64)
            .for_each(|(i, row)| {
                let (a, b) = self.ends(i);
                for ((v, &a), &b) in row.iter_mut().zip(a).zip(b) {
                    let d = xor(a, b);
                    *v = if is_zero(d) { a } else { xor(a, mul(r, d)) };
                }
            });
        self.rows = rows;
    }
}

// Coefficients of a product of up to four lines, and their number.
#[inline]
fn expand(l: &[[E; 2]]) -> ([E; 5], usize) {
    let mut out = [E::ZERO; 5];
    match *l {
        [] => out[0] = E::ONE,
        [a] => out[..2].copy_from_slice(&a),
        [a, b] => out[..3].copy_from_slice(&polynomial::<3>(&a, &b)),
        [a, b, c] => {
            out[..4].copy_from_slice(&polynomial::<4>(&polynomial::<3>(&a, &b), &c));
        }
        [a, b, c, d] => {
            out = polynomial(&polynomial::<3>(&a, &b), &polynomial::<3>(&c, &d));
        }
        _ => unreachable!("fields have at most eight bits"),
    }
    (out, l.len() + 1)
}

// Distinct id pairs in order of first use. The table holds their positions
// plus one.
struct Windows {
    count: usize,
    table: Vec<u32>,
    pairs: Vec<[u32; 2]>,
    weights: Vec<E>,
}

#[allow(
    clippy::cast_possible_truncation,
    reason = "ids count at most 2^26 rows, and only low hash bits are used"
)]
impl Windows {
    fn new(count: usize) -> Self {
        let len = if count * count <= DIRECT {
            count * count
        } else {
            1 << 12
        };
        Self {
            count,
            table: vec![0; len],
            pairs: Vec::new(),
            weights: Vec::new(),
        }
    }

    fn direct(&self) -> bool {
        self.count * self.count <= DIRECT
    }

    #[inline]
    fn slot(&self, pair: [u32; 2]) -> usize {
        let [a, b] = pair.map(|x| x as usize);
        if self.direct() {
            return a * self.count + b;
        }
        let key = (a as u64) << 32 | b as u64;
        let hash = key.wrapping_mul(0x9e37_79b9_7f4a_7c15);
        let mask = self.table.len() - 1;
        let mut i = ((hash ^ (hash >> 32)) as usize) & mask;
        while let Some(j) = self.table[i].checked_sub(1)
            && self.pairs[j as usize] != pair
        {
            i = (i + 1) & mask;
        }
        i
    }

    #[inline]
    fn add(&mut self, pair: [u32; 2], weight: E) -> u32 {
        let mut slot = self.slot(pair);
        if let Some(id) = self.table[slot].checked_sub(1) {
            let e = &mut self.weights[id as usize];
            *e = xor(*e, weight);
            return id;
        }
        if !self.direct() && 2 * self.pairs.len() >= self.table.len() {
            self.table = vec![0; 4 * self.table.len()];
            for i in 0..self.pairs.len() {
                let slot = self.slot(self.pairs[i]);
                self.table[slot] = i as u32 + 1;
            }
            slot = self.slot(pair);
        }
        let id = self.pairs.len() as u32;
        self.pairs.push(pair);
        self.weights.push(weight);
        self.table[slot] = id + 1;
        id
    }
}

#[cfg(test)]
mod streaming {
    use super::super::{COLS, eq_kernel};
    use super::{Channel, Duplex, E, Factors, GROUPS, Game, Layout, Result, from_fn, sum};
    use crate::binding::Ledger;
    use alloc::{vec, vec::Vec};
    use starkryoshka_leanpcs::{HashSuite, Poseidon2Goldilocks};

    struct Tape(Vec<E>);
    impl Channel for Tape {
        fn exchange<const N: usize>(&mut self, v: [E; N]) -> Result<[E; N]> {
            self.0.extend(v);
            Ok(v)
        }
    }

    struct Rng(u64);
    impl Rng {
        fn next(&mut self) -> u64 {
            self.0 ^= self.0 << 13;
            self.0 ^= self.0 >> 7;
            self.0 ^= self.0 << 17;
            self.0
        }
        fn field(&mut self) -> E {
            E::new(self.next(), self.next(), self.next())
        }
        fn point(&mut self, n: usize) -> Vec<E> {
            (0..n).map(|_| self.field()).collect()
        }
    }

    // Interpolate from the values at 0..=D and drop the linear coefficient.
    fn coefficients<const D: usize>(v: [E; D], total: E) -> [E; D] {
        let x = |i: usize| E::new(i as u64, 0, 0);
        let mut result = [E::ZERO; D];
        result[0] = v[0];
        for i in 0..=D {
            let y = match i {
                0 => v[0],
                1 => total + v[0],
                _ => v[i - 1],
            };
            let mut poly = vec![E::ZERO; D + 1];
            poly[0] = y;
            let mut denom = E::ONE;
            for j in (0..=D).filter(|&j| j != i) {
                denom *= x(i ^ j);
                for k in (1..=D).rev() {
                    poly[k] = poly[k] * x(j) + poly[k - 1];
                }
                poly[0] *= x(j);
            }
            let inv = denom.inv();
            for k in 1..D {
                result[k] += poly[k + 1] * inv;
            }
        }
        result
    }

    // Reference prover: evaluate the gate at every point of every round.
    fn dense_sum<const N: usize, const D: usize>(
        game: &mut Game<'_, impl Channel, impl Duplex>,
        mut claim: E,
        mut rows: Vec<[E; N]>,
        evaluate: impl Fn(&[E; N]) -> E,
    ) -> Result<(Vec<E>, E, [E; N])> {
        let mut point = Vec::new();
        let at = |a: &[E; N], b: &[E; N], x: E| from_fn(|j| a[j] + x * (a[j] + b[j]));
        while rows.len() > 1 {
            let values = from_fn(|i| {
                let x = E::new(if i == 0 { 0 } else { i as u64 + 1 }, 0, 0);
                rows.as_chunks::<2>()
                    .0
                    .iter()
                    .map(|[a, b]| evaluate(&at(a, b, x)))
                    .sum()
            });
            let values: [E; D] = coefficients(values, claim);
            let r = sum::advance(game, &mut claim, values)?;
            point.push(r);
            rows = rows
                .as_chunks::<2>()
                .0
                .iter()
                .map(|[a, b]| at(a, b, r))
                .collect();
        }
        Ok((point, claim, rows[0]))
    }

    type Sponge = <Poseidon2Goldilocks as HashSuite>::Sponge;
    fn game(tape: &mut Tape, n: usize) -> Result<Game<'_, Tape, Sponge>> {
        Ok(Game {
            io: tape,
            sponge: Poseidon2Goldilocks::tagged(0x5354_5245_414d, n as u64)?,
            ledger: Ledger::default(),
        })
    }

    // A valid one-hot kind over random address fields, with aligned zero
    // blocks, scattered zeros, repeated halves and a zero tail.
    fn words(layout: Layout, n: usize, rng: &mut Rng) -> Vec<u64> {
        let len = 1usize << n;
        (0..len)
            .map(|i| {
                let zero = i >= 3 * len / 4 || (64..128).contains(&i) || i % 7 == 3;
                if zero {
                    return 0;
                }
                let r = if (512..576).contains(&i) {
                    0x5bd1_e995 * (i % 4 + 1) as u64
                } else {
                    rng.next()
                };
                let kind = r % 12;
                let flags: u64 = if layout.factored() {
                    (1 << (kind / 4)) | (1 << (3 + kind % 4))
                } else {
                    1 << kind
                };
                (r.rotate_left(17) & ((1 << layout.kind) - 1)) | flags << layout.kind
            })
            .collect()
    }

    fn compare<const D: usize>(log_batch: usize, n: usize) -> Result<()> {
        let mut rng = Rng(0x9e37_79b9_7f4a_7c15 ^ log_batch as u64);
        let coeff = from_fn(|_| rng.field());
        let (alpha, beta) = (rng.field(), rng.field());
        let [slot, batch, lanes, src, dst] =
            [log_batch, log_batch, 5, 6, 6].map(|len| rng.point(len));
        let f = Factors::new(alpha, beta, &slot, &batch, &lanes, &src, &dst, &coeff);
        assert_eq!(f.layout.factored(), log_batch > crate::STANDARD_LOG_BATCH);
        let words = words(f.layout, n, &mut rng);
        // Dense rows come from the verifier terminal, not the packed tables.
        let dense: Vec<[E; GROUPS]> = words
            .iter()
            .map(|&w| {
                let bits = from_fn(|i| E::new(w >> i & 1, 0, 0));
                f.products(&f.terminal(&bits, E::ONE))
            })
            .collect();
        let claim = dense.iter().fold(E::ZERO, |a, row| a + f.incidence(row));
        let mut tape = Tape(Vec::new());
        let reference =
            dense_sum::<GROUPS, D>(&mut game(&mut tape, n)?, claim, dense, |v| f.incidence(v))?;
        assert_eq!(reference.1, f.incidence(&reference.2));
        let dense_tape = tape.0;
        assert_eq!(dense_tape.len(), n * D);

        for rounds in 1..=4 {
            let mut tape = Tape(Vec::new());
            let mut game = game(&mut tape, n)?;
            let (mut point, claim, rows) =
                f.streamed_incidence::<D>(&mut game, &words, claim, words.len() >> rounds)?;
            assert_eq!((point.len(), rows.len()), (rounds, words.len() >> rounds));
            let (suffix, end, row) =
                sum::public_sum::<GROUPS, D>(&mut game, n - rounds, claim, rows, |a, b| {
                    f.incidence_terms(a, b)
                })?;
            point.extend(suffix);
            drop(game);
            assert!(tape.0 == dense_tape, "{rounds} streamed rounds");
            assert!((point, end, row) == reference, "{rounds} streamed rounds");
        }
        Ok(())
    }

    fn compare_address<const D: usize>(log_batch: usize, n: usize) -> Result<()> {
        let mut rng = Rng(0xd1b5_4a32_d192_ed03 ^ log_batch as u64);
        let coeff = from_fn(|_| rng.field());
        let (alpha, beta) = (rng.field(), rng.field());
        let [slot, batch, lanes, src, dst] =
            [log_batch, log_batch, 5, 6, 6].map(|len| rng.point(len));
        let f = Factors::new(alpha, beta, &slot, &batch, &lanes, &src, &dst, &coeff);
        let words = words(f.layout, n, &mut rng);
        let r = rng.point(n);
        let scales = from_fn(|_| rng.field());
        let dense: Vec<[E; COLS]> = words
            .iter()
            .zip(eq_kernel(&r))
            .map(|(&w, e)| f.terminal(&from_fn(|i| E::new(w >> i & 1, 0, 0)), e))
            .collect();
        let claim = dense.iter().map(|row| f.combine(row, &scales)).sum();
        let mut tape = Tape(Vec::new());
        let reference = dense_sum::<COLS, D>(&mut game(&mut tape, n)?, claim, dense, |v| {
            f.combine(v, &scales)
        })?;
        let mut packed = Tape(Vec::new());
        let (point, end) =
            f.address::<D>(&mut game(&mut packed, n)?, &words, &r, &scales, claim)?;
        assert_eq!(packed.0, tape.0);
        assert_eq!((point, end), (reference.0, reference.1));
        Ok(())
    }

    #[test]
    fn folded_windows_match_dense_prover() -> Result<()> {
        compare_address::<8>(10, 11)?;
        compare_address::<9>(13, 11)
    }

    #[test]
    fn multi_round_streaming_matches_dense_prover() -> Result<()> {
        compare::<11>(10, 11)?;
        compare::<12>(13, 11)
    }
}
