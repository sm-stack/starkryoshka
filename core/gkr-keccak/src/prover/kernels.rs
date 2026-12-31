//! Arithmetic on untracked prover rows. Keep verifier arithmetic and its
//! witness/counter hooks out of these inner loops.
use super::super::{E, shift};
use alloc::vec::Vec;
use core::array::from_fn;
use rayon::prelude::*;
use starkryoshka_prover_isa::{Packed, Wide};

fn scalar([a, b, c]: [u64; 3]) -> E {
    E::new(a, b, c)
}

#[inline]
pub(crate) fn xor(a: E, b: E) -> E {
    let [x, y, z] = a.limbs();
    let [u, v, w] = b.limbs();
    E::new(x ^ u, y ^ v, z ^ w)
}

#[inline]
pub(crate) fn double(a: E) -> E {
    scalar(
        a.limbs()
            .map(|x| (x << 1) ^ (0x1b & 0u64.wrapping_sub(x >> 63))),
    )
}

#[inline]
pub(crate) fn wide(a: E, b: E) -> Wide {
    Wide::product(a.limbs(), b.limbs())
}

#[inline]
pub(crate) fn reduce(v: Wide) -> E {
    scalar(v.reduce())
}

#[inline]
pub(crate) fn mul(a: E, b: E) -> E {
    reduce(wide(a, b))
}

#[inline]
pub(crate) fn base(a: E, b: u64) -> E {
    match b {
        0 => E::ZERO,
        1 => a,
        2 => double(a),
        3 => xor(a, double(a)),
        _ => scalar(Wide::scaled(a.limbs(), b).reduce()),
    }
}

#[inline]
pub(crate) fn is_zero(a: E) -> bool {
    let [x, y, z] = a.limbs();
    x | y | z == 0
}

#[inline]
pub(crate) fn square(a: E) -> E {
    scalar(Wide::square(a.limbs()).reduce())
}

// Add the coefficients of p(X) q(X). Reduction waits until all products
// of a sum are in. Pass the factor that may have zero coefficients last.
#[inline]
pub(crate) fn add_product(sum: &mut [Wide], p: &[E], q: &[E]) {
    for (j, &b) in q.iter().enumerate() {
        if !is_zero(b) {
            for (v, &a) in sum[j..].iter_mut().zip(p) {
                *v ^= wide(a, b);
            }
        }
    }
}

#[inline]
pub(crate) fn polynomial<const N: usize>(p: &[E], q: &[E]) -> [E; N] {
    let mut sum = [Wide::default(); N];
    add_product(&mut sum, p, q);
    sum.map(reduce)
}

// Values at 0 and 1 as coefficients.
#[inline]
pub(crate) fn line(a: E, b: E) -> [E; 2] {
    [a, xor(a, b)]
}

// The low six challenges only fold bits within a word. A table entry
// evaluates one byte of a multilinear extension (or a shorter prefix).
pub(crate) struct BitLookup(Vec<[Limbs; 256]>);

// Table entries without the witness tag. Accumulate them as plain words.
pub(crate) type Limbs = [u64; 3];
#[inline]
pub(crate) fn add_limbs(a: &mut Limbs, b: &Limbs) {
    for (x, y) in a.iter_mut().zip(b) {
        *x ^= y;
    }
}

impl BitLookup {
    pub fn new(point: &[E]) -> Self {
        Self::weighted(&kernel(point))
    }

    // Sum of the weights selected by a word.
    pub fn weighted(weights: &[E]) -> Self {
        Self(
            weights
                .chunks(8)
                .map(|chunk| {
                    let mut lut = [[0; 3]; 256];
                    for (i, x) in chunk.iter().enumerate() {
                        for j in 0..1 << i {
                            lut[j + (1 << i)] = lut[j];
                            add_limbs(&mut lut[j + (1 << i)], &x.limbs());
                        }
                    }
                    lut
                })
                .collect(),
        )
    }

    #[inline]
    pub fn eval(&self, word: u64) -> E {
        let mut v = Packed::default();
        self.add(word, &mut v);
        scalar(v.limbs())
    }

    #[inline]
    fn add(&self, word: u64, v: &mut Packed) {
        for (table, byte) in self.0.iter().zip(word.to_le_bytes()) {
            *v ^= Packed::new(&table[usize::from(byte)]);
        }
    }
}

// Rounds computed from packed words. They cover at least the six bit
// variables. Expanded rows take over afterwards.
pub(crate) trait BitRounds<const N: usize> {
    fn rounds(&self) -> usize {
        6
    }
    fn sums(&mut self, point: &[E]) -> [E; 3];
    fn finish(&mut self, point: &[E], rows: &mut Vec<[E; N]>);
}

// Weighted sums of a quadratic at both endpoints of every bit pair and its
// leading coefficient. The latter is the product of two differences, even
// after folding.
pub(crate) struct Planes {
    pub values: [E; 64],
    pub quadratic: [E; 32],
}

impl Planes {
    pub fn new() -> Self {
        Self {
            values: [E::ZERO; 64],
            quadratic: [E::ZERO; 32],
        }
    }

    pub fn fold(&mut self, n: usize, r: E) {
        let rr = mul(r, xor(E::ONE, r));
        for z in 0..n {
            let a = self.values[2 * z];
            let b = self.values[2 * z + 1];
            self.values[z] = xor(a, xor(mul(r, xor(a, b)), mul(rr, self.quadratic[z])));
        }
    }

    // Values at 0, t and t+1 for one bit pair.
    #[inline]
    pub fn eval(&self, z: usize) -> [E; 3] {
        let a = self.values[2 * z];
        let delta = xor(a, self.values[2 * z + 1]);
        let q = self.quadratic[z];
        let b = xor(a, double(xor(delta, xor(q, double(q)))));
        [a, b, xor(b, delta)]
    }
}

// The same three values of a line.
#[inline]
pub(crate) fn line_eval(a: E, b: E) -> [E; 3] {
    let d = xor(a, b);
    let e = xor(a, double(d));
    [a, e, xor(e, d)]
}

// Weighted products of two binary differences over pairs of 2^k bits.
// Histogram short patterns first so that few field products depend on the
// number of terms.
pub(crate) fn differences(terms: &[([u64; 2], E)], point: &[E]) -> [E; 32] {
    let lut = BitLookup::new(point);
    terms
        .par_chunks(1 << 12)
        .map(|terms| match point.len() {
            0 => histogram::<1, 4>(terms, &lut),
            1 => histogram::<2, 16>(terms, &lut),
            2 => histogram::<4, 256>(terms, &lut),
            k => {
                let d = 1 << k;
                let mask = (1u64 << d) - 1;
                let mut out = [Wide::default(); 32];
                for &(words, e) in terms {
                    let [x, y] = words.map(|w| w ^ (w >> d));
                    for (z, v) in out[..32 / d].iter_mut().enumerate() {
                        let [a, b] = [x, y].map(|w| lut.eval((w >> (2 * d * z)) & mask));
                        *v ^= wide(e, mul(a, b));
                    }
                }
                out.map(reduce)
            }
        })
        .reduce(|| [E::ZERO; 32], |a, b| from_fn(|i| xor(a[i], b[i])))
}

fn histogram<const D: usize, const SIZE: usize>(
    terms: &[([u64; 2], E)],
    lut: &BitLookup,
) -> [E; 32] {
    const { assert!(D <= 4 && SIZE == 1 << (2 * D)) };
    let mask = (1 << D) - 1;
    let mut bins = alloc::vec![[[0; 3]; SIZE]; 32 / D];
    for &(words, e) in terms {
        let e = e.limbs();
        let [mut x, mut y] = words.map(|w| w ^ (w >> D));
        for row in &mut bins {
            let k = usize::from(((x & mask) | ((y & mask) << D)).to_le_bytes()[0]);
            add_limbs(&mut row[k], &e);
            x >>= 2 * D;
            y >>= 2 * D;
        }
    }
    let mut out = [E::ZERO; 32];
    for (row, out) in bins.iter().zip(&mut out) {
        // First contract the low D bits, then the high D bits.
        let mut sum = Wide::default();
        for (j, chunk) in row.chunks_exact(1 << D).enumerate().skip(1) {
            let mut inner = Wide::default();
            for (&a, &b) in lut.0[0].iter().zip(chunk) {
                inner ^= Wide::product(a, b);
            }
            sum ^= Wide::product(lut.0[0][j], inner.reduce());
        }
        *out = reduce(sum);
    }
    out
}

// Instances handled together. Bit z of every state in a block is stored as
// one block word, so a subset sum of the low equality kernel covers the
// block with one lookup per byte.
const BLOCK: usize = 128;
type Slice = [u64; BLOCK / 64];
type Sliced = [[Slice; 64]; 25];
type Subsets = [[Limbs; 256]; 8];

fn transpose(a: &mut [u64; 64]) {
    let mut j = 32;
    let mut mask = u64::MAX >> 32;
    while j != 0 {
        for base in (0..64).step_by(2 * j) {
            let (lo, hi) = a[base..base + 2 * j].split_at_mut(j);
            for (x, y) in lo.iter_mut().zip(hi) {
                let t = ((*x >> j) ^ *y) & mask;
                *y ^= t;
                *x ^= t << j;
            }
        }
        j /= 2;
        mask ^= mask << j;
    }
}

#[allow(clippy::large_stack_arrays, reason = "one block of 25 KiB")]
fn slice(states: &[[u64; 25]]) -> Sliced {
    let mut out = [[[0; BLOCK / 64]; 64]; 25];
    for (half, states) in states.chunks(64).enumerate() {
        for (l, out) in out.iter_mut().enumerate() {
            let mut words = [0; 64];
            for (w, s) in words.iter_mut().zip(states) {
                *w = s[l];
            }
            transpose(&mut words);
            for (out, w) in out.iter_mut().zip(words) {
                out[half] = w;
            }
        }
    }
    out
}

// Evaluations of a multilinear bit vector on (0, 1, sum)^k. A product of two
// such vectors determines the product of the two multilinear extensions.
fn karatsuba(bits: impl Iterator<Item = Slice>, k: usize, out: &mut [Slice; 81]) {
    for (v, bit) in out.iter_mut().zip(bits) {
        *v = bit;
    }
    let mut len = 1 << k;
    let mut done = 1;
    for _ in 0..k {
        // Expand the lowest remaining variable into the outer index.
        let src = *out;
        let half = len / 2;
        for i in 0..half {
            for j in 0..done {
                let [a, b] = [src[2 * i * done + j], src[(2 * i + 1) * done + j]];
                out[3 * i * done + j] = a;
                out[(3 * i + 1) * done + j] = b;
                out[(3 * i + 2) * done + j] = from_fn(|w| a[w] ^ b[w]);
            }
        }
        done *= 3;
        len = half;
    }
}

// Batch-weighted chi over (y, instance, z). The equality kernel of the
// instances stays factored out, which leaves quadratic round polynomials.
// One value serves all layers in turn and keeps its buffers.
#[derive(Default)]
pub(crate) struct PackedChi {
    // Lanes 4.. only count in this many instances.
    extra_rows: usize,
    states: Vec<[u64; 25]>,
    sliced: Vec<Sliced>,
    // Challenges of the instance variables.
    batch: Vec<E>,
    weights: Vec<[E; 25]>,
    planes: Vec<Planes>,
    folded: Folded,
}

// Per instance: 25 lanes, their products with the lane weight of the chi
// output they feed, and all terms linear in the lanes.
#[derive(Default)]
struct Folded {
    rows: Vec<[E; 51]>,
    scratch: Vec<[E; 51]>,
    weights: Vec<E>,
    prefix: E,
    // Coefficients of the last round.
    last: [E; 3],
}

impl PackedChi {
    pub fn load(
        &mut self,
        extra_rows: usize,
        states: &[[u64; 25]],
        batch: &[E],
        weights: Vec<[E; 25]>,
    ) {
        self.extra_rows = extra_rows;
        self.states.clear();
        self.states.extend_from_slice(states);
        states
            .par_chunks(BLOCK)
            .map(slice)
            .collect_into_vec(&mut self.sliced);
        self.batch = batch.to_vec();
        self.weights = weights;
        self.planes = (0..25).map(|_| Planes::new()).collect();
    }

    fn partial(&self) -> bool {
        self.extra_rows < self.states.len()
    }

    fn active(&self, lane: usize) -> usize {
        if lane < 4 {
            self.states.len()
        } else {
            self.extra_rows.min(self.states.len())
        }
    }

    // Subset sums over each block for all planes of one lane.
    fn planes<const N: usize>(
        &self,
        lane: usize,
        low: &[Subsets],
        high: &[E],
        fill: impl Fn(&Sliced, &mut [Slice; N]),
    ) -> [E; N] {
        let mut sums = [Wide::default(); N];
        let mut words = [[0; BLOCK / 64]; N];
        let active = self.active(lane);
        for (i, (block, &e)) in self.sliced.iter().zip(high).enumerate() {
            let count = active.saturating_sub(BLOCK * i);
            if count == 0 {
                break;
            }
            let e = Packed::new(&e.limbs());
            fill(block, &mut words);
            if count < BLOCK {
                let mask: Slice = from_fn(|half| match count.saturating_sub(64 * half) {
                    0 => 0,
                    n => u64::MAX >> (64 - n.min(64)),
                });
                for w in &mut words {
                    *w = from_fn(|half| w[half] & mask[half]);
                }
            }
            for (sum, w) in sums.iter_mut().zip(&words) {
                let mut v = Packed::default();
                for (table, half) in low.iter().zip(w) {
                    for (table, byte) in table.iter().zip(half.to_le_bytes()) {
                        v ^= Packed::new(&table[usize::from(byte)]);
                    }
                }
                *sum ^= Wide::packed(v, e);
            }
        }
        sums.map(reduce)
    }

    fn quadratics<const N: usize, const K: usize>(
        &self,
        i: usize,
        low: &[Subsets],
        high: &[E],
        point: &[E],
    ) -> [E; 32] {
        let d = 1 << K;
        let size = N * d / 32;
        let (b, c) = (shift(i, 1), shift(i, 2));
        let sums = self.planes::<N>(i, low, high, |s, out| {
            for (z, out) in out.chunks_exact_mut(size).enumerate() {
                let [x, y] = [b, c].map(|l| {
                    let (lo, hi) = s[l][2 * d * z..][..2 * d].split_at(d);
                    let mut v = [[0; BLOCK / 64]; 81];
                    let bits = lo.iter().zip(hi).map(|(a, b)| from_fn(|w| a[w] ^ b[w]));
                    karatsuba(bits, K, &mut v);
                    v
                });
                for ((v, a), b) in out.iter_mut().zip(x).zip(y) {
                    *v = from_fn(|w| a[w] & b[w]);
                }
            }
        });
        // Interpolate the square of each variable from 0, 1 and the sum.
        let mut scale = alloc::vec![E::ONE];
        for &r in point {
            let factors = [xor(E::ONE, r), r, mul(r, xor(E::ONE, r))];
            scale = factors
                .iter()
                .flat_map(|&f| scale.iter().map(move |&v| mul(v, f)))
                .collect();
        }
        let mut out = [E::ZERO; 32];
        for (v, sums) in out.iter_mut().zip(sums.chunks_exact(size)) {
            *v = dot(sums, &scale);
        }
        out
    }

    // The last bit pair. Evaluate every lane once per state.
    fn last_quadratics(&mut self, point: &[E]) {
        let lut = BitLookup::new(point);
        let batch = kernel(&self.batch);
        let sums = self
            .states
            .par_iter()
            .zip(&batch)
            .enumerate()
            .with_min_len(256)
            .fold(
                || [Wide::default(); 25],
                |mut sums, (j, (s, &e))| {
                    let lanes = if j < self.extra_rows { 25 } else { 4 };
                    let x = s.map(|w| lut.eval((w ^ (w >> 32)) & u64::from(u32::MAX)));
                    let scaled = x.map(|v| mul(v, e));
                    for (i, v) in sums[..lanes].iter_mut().enumerate() {
                        *v ^= wide(scaled[shift(i, 1)], x[shift(i, 2)]);
                    }
                    sums
                },
            )
            .reduce(|| [Wide::default(); 25], |a, b| from_fn(|i| a[i] ^ b[i]));
        for (p, v) in self.planes.iter_mut().zip(sums) {
            p.quadratic[0] = reduce(v);
        }
    }

    fn bit_sums(&mut self, point: &[E]) -> [E; 3] {
        let n = 64 >> point.len();
        if let Some(&r) = point.last() {
            for z in 0..n {
                let a = self.weights[2 * z];
                let b = self.weights[2 * z + 1];
                self.weights[z] = from_fn(|i| xor(a[i], mul(r, xor(a[i], b[i]))));
            }
            for p in &mut self.planes {
                p.fold(n, r);
            }
        }
        if point.len() < 5 {
            let split = self.batch.len().min(BLOCK.ilog2() as usize);
            let mut low = kernel(&self.batch[..split]);
            low.resize(BLOCK, E::ZERO);
            let low = BitLookup::weighted(&low);
            let low = low.0.as_chunks().0;
            let high = kernel(&self.batch[split..]);
            let mut planes = core::mem::take(&mut self.planes);
            planes.par_iter_mut().enumerate().for_each(|(i, p)| {
                p.quadratic = match point.len() {
                    0 => {
                        let (b, c) = (shift(i, 1), shift(i, 2));
                        let sums = self.planes::<96>(i, low, &high, |s, out| {
                            let (values, quadratic) = out.split_at_mut(64);
                            for (z, v) in values.iter_mut().enumerate() {
                                *v = from_fn(|w| s[i][z][w] ^ (!s[b][z][w] & s[c][z][w]));
                            }
                            for (z, v) in quadratic.iter_mut().enumerate() {
                                *v = from_fn(|w| {
                                    (s[b][2 * z][w] ^ s[b][2 * z + 1][w])
                                        & (s[c][2 * z][w] ^ s[c][2 * z + 1][w])
                                });
                            }
                        });
                        p.values.copy_from_slice(&sums[..64]);
                        from_fn(|z| sums[64 + z])
                    }
                    1 => self.quadratics::<48, 1>(i, low, &high, point),
                    2 => self.quadratics::<72, 2>(i, low, &high, point),
                    3 => self.quadratics::<108, 3>(i, low, &high, point),
                    _ => self.quadratics::<162, 4>(i, low, &high, point),
                };
            });
            self.planes = planes;
        } else {
            self.last_quadratics(point);
        }
        let mut sums = [Wide::default(); 3];
        for (i, p) in self.planes.iter().enumerate() {
            for z in 0..n / 2 {
                let w = line_eval(self.weights[2 * z][i], self.weights[2 * z + 1][i]);
                for ((sum, v), w) in sums.iter_mut().zip(p.eval(z)).zip(w) {
                    *sum ^= wide(v, w);
                }
            }
        }
        sums.map(reduce)
    }

    fn lane_weights(&self, r: E) -> [E; 25] {
        from_fn(|i| {
            let a = self.weights[0][i];
            xor(a, mul(r, xor(a, self.weights[1][i])))
        })
    }

    // w*(a + (1+b)*c) = w*(a+c) + (w*b)*c for each lane.
    fn expand(&mut self, point: &[E]) {
        let lut = BitLookup::new(point);
        let w = self.lane_weights(point[5]);
        let linear: [E; 25] = from_fn(|l| xor(w[l], w[shift(l, 3)]));
        // Folding swaps the buffers. Start from the larger one.
        let f = &mut self.folded;
        if f.rows.capacity() < f.scratch.capacity() {
            core::mem::swap(&mut f.rows, &mut f.scratch);
        }
        self.states
            .par_iter()
            .with_min_len(64)
            .map(|s| {
                let mut row = [E::ZERO; 51];
                for (v, &word) in row.iter_mut().zip(s) {
                    *v = lut.eval(word);
                }
                let (v, rest) = row.split_at_mut(25);
                for (i, x) in rest[..25].iter_mut().enumerate() {
                    *x = mul(w[i], v[shift(i, 1)]);
                }
                rest[25] = dot(v, &linear);
                row
            })
            .collect_into_vec(&mut self.folded.rows);
    }

    fn instance_sums(&mut self, point: &[E]) -> [E; 3] {
        let i = point.len() - 6;
        let p = self.batch[i];
        let known = if i == 0 {
            self.expand(point);
            self.folded.weights = kernel(&self.batch[1..]);
            self.folded.prefix = E::ONE;
            None
        } else {
            let r = point[point.len() - 1];
            let f = &mut self.folded;
            fold(&mut f.rows, &mut f.scratch, r, false);
            f.weights = halve(&f.weights);
            f.prefix = mul(f.prefix, xor(xor(E::ONE, self.batch[i - 1]), r));
            // The last round fixes (1+p)*q(0) + p*q(1).
            let [a, b, c] = f.last;
            (!is_zero(p)).then(|| xor(a, mul(r, xor(b, mul(r, c)))))
        };
        let quadratic = |x: &[E], y: &[E]| {
            let mut sum = Wide::default();
            for l in 0..25 {
                sum ^= wide(x[25 + l], y[shift(l, 2)]);
            }
            reduce(sum)
        };
        let f = &self.folded;
        let [a, b, c] = f
            .rows
            .as_chunks::<2>()
            .0
            .par_iter()
            .zip(&f.weights)
            .with_min_len(128)
            .map(|([a, b], &e)| {
                let d: [E; 51] = from_fn(|l| xor(a[l], b[l]));
                let at = |v: &[E; 51]| wide(e, xor(v[50], quadratic(v, v)));
                [
                    at(a),
                    if known.is_none() {
                        at(b)
                    } else {
                        Wide::default()
                    },
                    wide(e, quadratic(&d, &d)),
                ]
            })
            .reduce(|| [Wide::default(); 3], |a, b| from_fn(|j| a[j] ^ b[j]))
            .map(reduce);
        let b = known.map_or(b, |v| mul(xor(v, mul(xor(E::ONE, p), a)), p.inv()));
        let slope = xor(a, xor(b, c));
        self.folded.last = [a, slope, c];
        // Restore the equality factor of this variable.
        let q = xor(a, double(xor(slope, double(c))));
        let eq = line_eval(xor(E::ONE, p), p);
        let q = [a, q, xor(q, xor(slope, c))];
        from_fn(|j| mul(self.folded.prefix, mul(eq[j], q[j])))
    }
}

impl BitRounds<10> for PackedChi {
    fn rounds(&self) -> usize {
        // With a partial prefix the instance weights are not a product.
        if self.partial() {
            6
        } else {
            6 + self.batch.len()
        }
    }

    fn sums(&mut self, point: &[E]) -> [E; 3] {
        if point.len() < 6 {
            self.bit_sums(point)
        } else {
            self.instance_sums(point)
        }
    }

    // The y rows hold five lanes and their weights.
    fn finish(&mut self, point: &[E], rows: &mut Vec<[E; 10]>) {
        let w = self.lane_weights(point[5]);
        if !self.partial() {
            let r = point[point.len() - 1];
            let f = &mut self.folded;
            fold(&mut f.rows, &mut f.scratch, r, false);
            let last = self.batch[self.batch.len() - 1];
            let e = mul(f.prefix, xor(xor(E::ONE, last), r));
            rows.clear();
            rows.extend((0..5).map(|y| {
                from_fn(|i| {
                    let l = 5 * y + i % 5;
                    if i < 5 { f.rows[0][l] } else { mul(e, w[l]) }
                })
            }));
            return;
        }
        let lut = BitLookup::new(point);
        let batch = kernel(&self.batch);
        let count = self.states.len();
        (0..5 * count)
            .into_par_iter()
            .with_min_len(64)
            .map(|k| {
                let j = k % count;
                from_fn(|i| {
                    let l = 5 * (k / count) + i % 5;
                    if i < 5 {
                        lut.eval(self.states[j][l])
                    } else if l >= 4 && j >= self.extra_rows {
                        E::ZERO
                    } else {
                        mul(batch[j], w[l])
                    }
                })
            })
            .collect_into_vec(rows);
    }
}

#[inline]
pub(crate) fn chi(v: &[E; 10], _: bool) -> E {
    (0..5).fold(E::ZERO, |s, i| {
        let bc = mul(xor(E::ONE, v[shift(i, 1)]), v[shift(i, 2)]);
        xor(s, mul(v[i + 5], xor(v[i], bc)))
    })
}

pub(crate) fn kernel(point: &[E]) -> Vec<E> {
    // Expand long kernels from two factors to share the work.
    const SPLIT: usize = 10;
    if point.len() > SPLIT + 2 {
        let low = kernel(&point[..SPLIT]);
        let mut out = alloc::vec![E::ZERO; 1 << point.len()];
        out.par_chunks_exact_mut(low.len())
            .zip(kernel(&point[SPLIT..]))
            .for_each(|(row, e)| {
                for (v, &x) in row.iter_mut().zip(&low) {
                    *v = mul(x, e);
                }
            });
        return out;
    }
    let mut out = alloc::vec![E::ZERO; 1 << point.len()];
    out[0] = E::ONE;
    for (i, &r) in point.iter().enumerate() {
        let (a, b) = out[..2 << i].split_at_mut(1 << i);
        for (v, x) in a.iter_mut().zip(b) {
            *x = mul(*v, r);
            *v = xor(*v, *x);
        }
    }
    out
}

// Sum out one variable of an equality kernel, lowest first.
pub(crate) fn halve(e: &[E]) -> Vec<E> {
    e.as_chunks::<2>()
        .0
        .par_iter()
        .with_min_len(1024)
        .map(|&[a, b]| xor(a, b))
        .collect()
}

pub(crate) fn dot(a: &[E], b: &[E]) -> E {
    let mut sum = Wide::default();
    for (&x, &y) in a.iter().zip(b) {
        sum ^= wide(x, y);
    }
    reduce(sum)
}

pub(crate) fn ring_weights(p: &[E], coins: &[E; 16]) -> Vec<E> {
    // The ring map is a sum of 64 Frobenius powers with fixed coefficients,
    // hence linear over GF(2). Tabulate it on the bytes of eq(p,x).
    let mut coefficients = Vec::with_capacity(64);
    let mut g: [E; 8] = from_fn(|i| coins[8 + i]);
    for &f in &coins[..8] {
        for b in &mut g {
            coefficients.push(mul(f, *b));
            for _ in 0..8 {
                *b = square(*b);
            }
        }
    }
    let images: Vec<E> = (0..192)
        .into_par_iter()
        .map(|i| {
            let mut limbs = [0; 3];
            limbs[i / 64] = 1 << (i % 64);
            let mut power = scalar(limbs);
            let mut sum = Wide::default();
            for &c in &coefficients {
                sum ^= wide(c, power);
                power = square(power);
            }
            reduce(sum)
        })
        .collect();
    let maps: Vec<_> = images.chunks(64).map(BitLookup::weighted).collect();
    let mut out = kernel(p);
    out.par_iter_mut().with_min_len(256).for_each(|v| {
        let mut sum = Packed::default();
        for (map, limb) in maps.iter().zip(v.limbs()) {
            map.add(limb, &mut sum);
        }
        *v = scalar(sum.limbs());
    });
    out
}

// Sum of the weights at every bit position of one word per row.
pub(crate) fn slices<T: Sync>(
    rows: &[T],
    word: impl Fn(&T) -> u64 + Sync,
    weights: &[E],
) -> [E; 64] {
    rows.par_chunks(1 << 13)
        .zip(weights.par_chunks(1 << 13))
        .map(|(rows, weights)| {
            let mut bytes = Bytes::new();
            for (row, &e) in rows.iter().zip(weights) {
                let word = word(row);
                if word != 0 {
                    bytes.add(word, e);
                }
            }
            bytes.bits()
        })
        .reduce(|| [E::ZERO; 64], |a, b| from_fn(|i| xor(a[i], b[i])))
}

// Bucket weights by the bytes of a word, then marginalize each bit.
pub(crate) struct Bytes(Vec<[Limbs; 256]>);

impl Bytes {
    pub fn new() -> Self {
        Self(alloc::vec![[[0; 3]; 256]; 8])
    }

    #[inline]
    pub fn add(&mut self, word: u64, e: E) {
        let e = e.limbs();
        for (row, byte) in self.0.iter_mut().zip(word.to_le_bytes()) {
            add_limbs(&mut row[usize::from(byte)], &e);
        }
    }

    pub fn bits(mut self) -> [E; 64] {
        let mut out = [E::ZERO; 64];
        for (row, out) in self.0.iter_mut().zip(out.as_chunks_mut::<8>().0) {
            marginals(row, out);
        }
        out
    }
}

// Total weight of the entries with each index bit set.
pub(crate) fn marginals(row: &mut [Limbs], out: &mut [E]) {
    for (bit, out) in out.iter_mut().enumerate().rev() {
        let (lo, hi) = row[..2 << bit].split_at_mut(1 << bit);
        let mut sum = [0; 3];
        for (a, b) in lo.iter_mut().zip(hi) {
            add_limbs(&mut sum, b);
            add_limbs(a, b);
        }
        *out = scalar(sum);
    }
}

pub(crate) fn wiring(v: &[E; 65], mix: &[E; 73], first: bool) -> E {
    let product = |a: E, b: E| {
        if first {
            base(a, b.limbs()[0])
        } else {
            mul(a, b)
        }
    };
    let mut linear = E::ZERO;
    let mut boolean = E::ZERO;
    for i in 0..30 {
        linear = xor(linear, product(v[32 + i], v[i]));
        boolean = xor(boolean, product(product(mix[i], v[i]), xor(v[i], E::ONE)));
    }
    let mux = (0..4).fold(E::ZERO, |a, i| {
        xor(a, product(mix[61 + i], xor(v[i], v[i + 4])))
    });
    xor(linear, mul(v[64], xor(boolean, product(mux, v[25]))))
}

pub(crate) fn sums<const N: usize>(
    rows: &[[E; N]],
    cubic: bool,
    f: impl Fn(&[E; N]) -> E + Sync,
) -> [E; 3] {
    let contribution = |[a, c]: &[[E; N]; 2]| {
        let d: [E; N] = from_fn(|i| xor(a[i], c[i]));
        let b = from_fn(|i| xor(a[i], double(d[i])));
        [
            f(a),
            f(&b),
            if cubic {
                f(&from_fn(|i| xor(b[i], d[i])))
            } else {
                E::ZERO
            },
        ]
    };
    let add = |a: [E; 3], b: [E; 3]| from_fn(|i| xor(a[i], b[i]));
    let pairs = rows.as_chunks::<2>().0;
    if pairs.len() >= 128 {
        pairs
            .par_iter()
            .with_min_len(16)
            .map(contribution)
            .reduce(|| [E::ZERO; 3], add)
    } else {
        pairs.iter().map(contribution).fold([E::ZERO; 3], add)
    }
}

pub(crate) fn fold<const N: usize>(
    rows: &mut Vec<[E; N]>,
    scratch: &mut Vec<[E; N]>,
    r: E,
    first: bool,
) {
    let fold_pair = |[a, b]: &[[E; N]; 2]| {
        from_fn(|i| {
            let d = xor(a[i], b[i]);
            let scaled = if first && let [k, 0, 0] = d.limbs() {
                base(r, k)
            } else {
                mul(r, d)
            };
            xor(a[i], scaled)
        })
    };
    // Tasks below a few thousand products cost more to hand out than to run.
    let min = (1 << 12) / N;
    if rows.len() >= 4 * min {
        rows.as_chunks::<2>()
            .0
            .par_iter()
            .with_min_len(min)
            .map(fold_pair)
            .collect_into_vec(scratch);
        core::mem::swap(rows, scratch);
    } else {
        for k in 0..rows.len() / 2 {
            rows[k] = fold_pair(&rows.as_chunks::<2>().0[k]);
        }
        rows.truncate(rows.len() / 2);
    }
}

#[test]
fn products_match_scalar_field() {
    use rand_chacha::{
        ChaCha12Rng,
        rand_core::{RngCore, SeedableRng},
    };
    use starkryoshka_leanpcs::K;
    let mut rng = ChaCha12Rng::from_seed([13; 32]);
    let mut sample = || E::new(rng.next_u64(), rng.next_u64(), rng.next_u64());
    for _ in 0..256 {
        let a = sample();
        let b = sample();
        assert_eq!(xor(a, b), a + b);
        assert_eq!(mul(a, b), a * b);
        assert_eq!(square(a), a * a);
        assert_eq!(double(a), a * K(2));
        for k in [0, 1, 2, 3, u64::MAX, b.limbs()[0]] {
            assert_eq!(base(a, k), a * K(k));
        }
    }
}

#[test]
fn ring_weights_match_frobenius_sum() {
    use rand_chacha::{
        ChaCha12Rng,
        rand_core::{RngCore, SeedableRng},
    };
    let mut rng = ChaCha12Rng::from_seed([23; 32]);
    let mut field = || E::new(rng.next_u64(), rng.next_u64(), rng.next_u64());
    for n in [3, 14] {
        let point: Vec<_> = (0..n).map(|_| field()).collect();
        let coins: [E; 16] = from_fn(|_| field());
        let eq = crate::eq_kernel(&point);
        assert_eq!(kernel(&point), eq);
        let weights = ring_weights(&point, &coins);
        for x in (0..1 << n).step_by(if n == 3 { 1 } else { 1021 }) {
            let (mut power, mut sum) = (eq[x], E::ZERO);
            let mut g: [E; 8] = from_fn(|i| coins[8 + i]);
            for &f in &coins[..8] {
                for b in &mut g {
                    sum += f * *b * power;
                    power = power.square();
                    for _ in 0..8 {
                        *b = b.square();
                    }
                }
            }
            assert_eq!(weights[x], sum);
        }
        let words: Vec<_> = (0..1 << n).map(|i: u64| i * i * 0x9e37_79b9).collect();
        let bits = slices(&words, |&word| word, &eq);
        for (i, &v) in bits.iter().enumerate() {
            let sum = words
                .iter()
                .zip(&eq)
                .filter(|&(&w, _)| w >> i & 1 != 0)
                .map(|(_, &e)| e)
                .sum();
            assert_eq!(v, sum);
        }
    }
}

#[test]
fn packed_rounds_match_dense_chi() {
    use rand_chacha::{
        ChaCha12Rng,
        rand_core::{RngCore, SeedableRng},
    };
    let mut layer = PackedChi::default();
    for (log, extra) in [(2, 4), (3, 3), (6, 64), (7, 70), (8, 131), (8, 256)] {
        let count = 1usize << log;
        let mut rng = ChaCha12Rng::from_seed([19; 32]);
        let states: Vec<_> = (0..count).map(|_| from_fn(|_| rng.next_u64())).collect();
        let mut field = || E::new(rng.next_u64(), rng.next_u64(), rng.next_u64());
        let batch: Vec<_> = (0..log).map(|_| field()).collect();
        let weights: Vec<[E; 25]> = (0..64).map(|_| from_fn(|_| field())).collect();
        let eq = kernel(&batch);
        let mut rows: Vec<[E; 10]> = (0..5 * count * 64)
            .map(|k| {
                let j = k / 64 % count;
                let z = k % 64;
                from_fn(|i| {
                    let l = k / (64 * count) * 5 + i % 5;
                    if i < 5 {
                        crate::bit(states[j][l], z)
                    } else if l < 4 || j < extra {
                        eq[j] * weights[z][l]
                    } else {
                        E::ZERO
                    }
                })
            })
            .collect();
        layer.load(extra, &states, &batch, weights);
        assert_eq!(layer.rounds(), if extra < count { 6 } else { 6 + log });
        let mut point = Vec::new();
        for _ in 0..layer.rounds() {
            assert_eq!(layer.sums(&point), sums(&rows, true, |row| chi(row, false)));
            let r = field();
            point.push(r);
            fold(&mut rows, &mut Vec::new(), r, false);
        }
        let mut packed = Vec::new();
        layer.finish(&point, &mut packed);
        assert_eq!(packed, rows);
    }
}
