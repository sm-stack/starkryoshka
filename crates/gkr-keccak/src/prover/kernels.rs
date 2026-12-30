//! Arithmetic on untracked prover rows. Keep verifier arithmetic and its
//! witness/counter hooks out of these inner loops.
use super::super::{E, shift};
use alloc::vec::Vec;
use core::array::from_fn;
use rayon::prelude::*;
use starkryoshka_leanpcs::K;
use starkryoshka_prover_isa::products;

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

// Reduce modulo x^64 + x^4 + x^3 + x + 1, including the four overflow bits.
#[allow(
    clippy::cast_possible_truncation,
    reason = "low half of carry-less product"
)]
fn reduce(p: u128) -> u64 {
    let hi = (p >> 64) as u64;
    let v = hi ^ (hi >> 63) ^ (hi >> 61) ^ (hi >> 60);
    p as u64 ^ v ^ (v << 1) ^ (v << 3) ^ (v << 4)
}

#[inline]
pub(crate) fn mul(a: E, b: E) -> E {
    let extend = |[x, y, z]: [u64; 3]| [x, y, z, x ^ y, x ^ z, y ^ z];
    let Some([p, q, r, s, t, u]) = products(extend(a.limbs()), extend(b.limbs())) else {
        return a * b;
    };
    // Karatsuba followed by Y^3 = Y + 1.
    E::new(reduce(p ^ u ^ q ^ r), reduce(s ^ p ^ u), reduce(t ^ p ^ q))
}

#[inline]
pub(crate) fn base(a: E, b: u64) -> E {
    match b {
        0 => E::ZERO,
        1 => a,
        2 => double(a),
        3 => xor(a, double(a)),
        _ => products(a.limbs(), [b; 3]).map_or_else(|| a * K(b), |p| scalar(p.map(reduce))),
    }
}

// The low six challenges only fold bits within a word. A table entry
// evaluates one byte of a multilinear extension (or a shorter prefix).
pub(crate) struct BitLookup(Vec<[E; 256]>);

impl BitLookup {
    pub fn new(point: &[E]) -> Self {
        Self(
            kernel(point)
                .chunks(8)
                .map(|chunk| {
                    let mut lut = [E::ZERO; 256];
                    for (i, &x) in chunk.iter().enumerate() {
                        for j in 0..1 << i {
                            lut[j + (1 << i)] = xor(lut[j], x);
                        }
                    }
                    lut
                })
                .collect(),
        )
    }

    #[inline]
    pub fn eval(&self, mut word: u64) -> E {
        let mut v = E::ZERO;
        for table in &self.0 {
            v = xor(v, table[(word & 255) as usize]);
            word >>= 8;
        }
        v
    }
}

pub(crate) trait BitRounds<const N: usize> {
    fn sums(&mut self, point: &[E]) -> [E; 3];
    fn finish(&self, point: &[E], rows: &mut Vec<[E; N]>);
}

pub(crate) struct PackedChi {
    pub extra_rows: usize,
    pub states: Vec<[u64; 25]>,
    pub batch: Vec<E>,
    pub weights: Vec<[E; 25]>,
    pub planes: Vec<Planes>,
}

// Batch-weighted chi at both endpoints and its quadratic coefficient.
// The latter is the product of two differences, even after folding.
pub(crate) struct Planes {
    values: [E; 64],
    quadratic: [E; 32],
}

impl Planes {
    fn fold(&mut self, n: usize, r: E) {
        let rr = mul(r, xor(E::ONE, r));
        for z in 0..n {
            let a = self.values[2 * z];
            let b = self.values[2 * z + 1];
            self.values[z] = xor(a, xor(mul(r, xor(a, b)), mul(rr, self.quadratic[z])));
        }
    }
}

// Histogram a small pair of binary differences before evaluating the
// product. This makes the number of field products independent of B.
fn differences<const D: usize, const SIZE: usize>(
    states: &[[u64; 25]],
    batch: &[E],
    b: usize,
    c: usize,
    lut: &BitLookup,
    out: &mut [E; 32],
) {
    const { assert!(D <= 4 && SIZE == 1 << (2 * D)) };
    let mask = (1 << D) - 1;
    let mut bins = alloc::vec![[E::ZERO; SIZE]; 32/D];
    for (s, &e) in states.iter().zip(batch) {
        let mut x = s[b] ^ (s[b] >> D);
        let mut y = s[c] ^ (s[c] >> D);
        for row in &mut bins {
            let k = usize::from(((x & mask) | ((y & mask) << D)).to_le_bytes()[0]);
            row[k] = xor(row[k], e);
            x >>= 2 * D;
            y >>= 2 * D;
        }
    }
    for (i, row) in bins.iter().enumerate() {
        let mut sum = E::ZERO;
        // First contract the low D bits, then the high D bits.
        for (j, chunk) in row.chunks_exact(1 << D).enumerate().skip(1) {
            let mut inner = E::ZERO;
            for (k, &v) in chunk.iter().enumerate().skip(1) {
                inner = xor(inner, mul(lut.0[0][k], v));
            }
            sum = xor(sum, mul(lut.0[0][j], inner));
        }
        out[i] = sum;
    }
}

impl PackedChi {
    fn initial(&self, i: usize) -> Planes {
        let mut p = Planes {
            values: [E::ZERO; 64],
            quadratic: [E::ZERO; 32],
        };
        let (b, c) = (shift(i, 1), shift(i, 2));
        let count = if i < 4 {
            self.states.len()
        } else {
            self.extra_rows.min(self.states.len())
        };
        // Each nibble supplies four chi outputs and two coefficients.
        // Bucket their common batch factor once, then marginalize each bit.
        let mut bins = alloc::vec![[E::ZERO; 64]; 16];
        for (s, &e) in self.states.iter().zip(&self.batch).take(count) {
            let mut out = s[i] ^ (!s[b] & s[c]);
            let mut q = (s[b] ^ (s[b] >> 1)) & (s[c] ^ (s[c] >> 1));
            for row in &mut bins {
                let k =
                    usize::from(((out & 15) | ((q & 1) << 4) | ((q & 4) << 3)).to_le_bytes()[0]);
                row[k] = xor(row[k], e);
                out >>= 4;
                q >>= 4;
            }
        }
        for (j, row) in bins.iter_mut().enumerate() {
            for bit in (0..6).rev() {
                let (lo, hi) = row[..2 << bit].split_at_mut(1 << bit);
                let mut sum = E::ZERO;
                for (a, &b) in lo.iter_mut().zip(hi.iter()) {
                    sum = xor(sum, b);
                    *a = xor(*a, b);
                }
                if bit < 4 {
                    p.values[4 * j + bit] = sum;
                } else {
                    p.quadratic[2 * j + bit - 4] = sum;
                }
            }
        }
        p
    }
}

impl BitRounds<10> for PackedChi {
    fn sums(&mut self, point: &[E]) -> [E; 3] {
        let d = 1 << point.len();
        let n = 64 / d;
        if let Some(&r) = point.last() {
            for z in 0..n {
                let a = self.weights[2 * z];
                let b = self.weights[2 * z + 1];
                self.weights[z] = from_fn(|i| xor(a[i], mul(r, xor(a[i], b[i]))));
            }
            let lut = BitLookup::new(point);
            self.planes.par_iter_mut().enumerate().for_each(|(i, p)| {
                p.fold(n, r);
                let (b, c) = (shift(i, 1), shift(i, 2));
                let count = if i < 4 {
                    self.states.len()
                } else {
                    self.extra_rows.min(self.states.len())
                };
                let states = &self.states[..count];
                let q = &mut p.quadratic;
                match d {
                    2 => differences::<2, 16>(states, &self.batch, b, c, &lut, q),
                    4 => differences::<4, 256>(states, &self.batch, b, c, &lut, q),
                    _ => {
                        q.fill(E::ZERO);
                        let mask = (1u64 << d) - 1;
                        for (s, &e) in states.iter().zip(&self.batch) {
                            let x = s[b] ^ (s[b] >> d);
                            let y = s[c] ^ (s[c] >> d);
                            for (z, v) in q[..n / 2].iter_mut().enumerate() {
                                let off = 2 * d * z;
                                let a = lut.eval((x >> off) & mask);
                                let b = lut.eval((y >> off) & mask);
                                *v = xor(*v, mul(e, mul(a, b)));
                            }
                        }
                    }
                }
            });
        } else {
            self.planes = (0..25).into_par_iter().map(|i| self.initial(i)).collect();
        }
        let mut sums = [E::ZERO; 3];
        for (i, p) in self.planes.iter().enumerate() {
            for z in 0..n / 2 {
                let a = p.values[2 * z];
                let delta = xor(a, p.values[2 * z + 1]);
                let q = p.quadratic[z];
                let eval = xor(a, double(xor(delta, xor(q, double(q)))));
                let w = self.weights[2 * z][i];
                let dw = xor(w, self.weights[2 * z + 1][i]);
                let w2 = xor(w, double(dw));
                sums[0] = xor(sums[0], mul(a, w));
                sums[1] = xor(sums[1], mul(eval, w2));
                sums[2] = xor(sums[2], mul(xor(eval, delta), xor(w2, dw)));
            }
        }
        sums
    }

    fn finish(&self, point: &[E], rows: &mut Vec<[E; 10]>) {
        let lut = BitLookup::new(point);
        let count = self.states.len();
        let w: [E; 25] = from_fn(|i| {
            let a = self.weights[0][i];
            xor(a, mul(point[5], xor(a, self.weights[1][i])))
        });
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
                        mul(self.batch[j], w[l])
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

pub(crate) fn ring_weights(p: &[E], coins: &[E; 16]) -> Vec<E> {
    // Phi(eq(p,x)) is a sum of 64 separable kernels. Split each
    // kernel in half so expansion needs only 128 temporary entries.
    let mut powers = p.to_vec();
    let mut g = coins[8..].to_vec();
    let mut factors = Vec::with_capacity(64);
    for &f in &coins[..8] {
        for b in &mut g {
            let c = mul(f, *b);
            let mut hi = kernel(&powers[6..]);
            for a in &mut hi {
                *a = mul(*a, c);
            }
            factors.push((kernel(&powers[..6]), hi));
            for x in &mut powers {
                *x = x.square();
            }
            for _ in 0..8 {
                *b = b.square();
            }
        }
    }
    let mut a = alloc::vec![E::ZERO; 1<<p.len()];
    a.par_chunks_mut(64).enumerate().for_each(|(j, row)| {
        for (lo, hi) in &factors {
            for (dst, &x) in row.iter_mut().zip(lo) {
                *dst = xor(*dst, mul(x, hi[j]));
            }
        }
    });
    a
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
    if rows.len() >= 512 {
        rows.as_chunks::<2>()
            .0
            .par_iter()
            .with_min_len(32)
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
    let mut rng = ChaCha12Rng::from_seed([13; 32]);
    let mut sample = || E::new(rng.next_u64(), rng.next_u64(), rng.next_u64());
    for _ in 0..256 {
        let a = sample();
        let b = sample();
        assert_eq!(xor(a, b), a + b);
        assert_eq!(mul(a, b), a * b);
        assert_eq!(double(a), a * K(2));
        for k in [0, 1, 2, 3, u64::MAX, b.limbs()[0]] {
            assert_eq!(base(a, k), a * K(k));
        }
    }
}

#[test]
fn packed_rounds_match_dense_chi() {
    use rand_chacha::{
        ChaCha12Rng,
        rand_core::{RngCore, SeedableRng},
    };
    let mut rng = ChaCha12Rng::from_seed([19; 32]);
    let states: Vec<_> = (0..8).map(|_| from_fn(|_| rng.next_u64())).collect();
    let mut field = || E::new(rng.next_u64(), rng.next_u64(), rng.next_u64());
    let mut layer = PackedChi {
        states,
        batch: (0..8).map(|_| field()).collect(),
        weights: (0..64).map(|_| from_fn(|_| field())).collect(),
        extra_rows: 3,
        planes: Vec::new(),
    };
    let mut rows: Vec<[E; 10]> = (0..5 * 8 * 64)
        .map(|k| {
            let j = k / 64 % 8;
            let z = k % 64;
            from_fn(|i| {
                let l = k / 512 * 5 + i % 5;
                if i < 5 {
                    crate::bit(layer.states[j][l], z)
                } else if l < 4 || j < 3 {
                    layer.batch[j] * layer.weights[z][l]
                } else {
                    E::ZERO
                }
            })
        })
        .collect();
    let mut point = Vec::new();
    for _ in 0..6 {
        assert_eq!(layer.sums(&point), sums(&rows, true, |row| chi(row, false)));
        let r = field();
        point.push(r);
        fold(&mut rows, &mut Vec::new(), r, false);
    }
    let mut packed = Vec::new();
    layer.finish(&point, &mut packed);
    assert_eq!(packed, rows);
}
