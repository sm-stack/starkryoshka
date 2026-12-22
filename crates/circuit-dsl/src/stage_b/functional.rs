//! Closed forms of the Stage A linear claim and point weights.
//!
//! Absolute witness index `a` has the weight `eq(a, r)` and, in the private
//! profile, also `7^a eq(a, r)`. The second system replaces each one-factor
//! `r_j` by `7^(2^j) r_j`. Every table entry of the second system is a
//! constant multiple of the first, so only sums need extra products.
#![expect(
    clippy::many_single_char_names,
    reason = "match the algebraic notation of the verifier"
)]
use super::engine::E;
use crate::{LANES, MASK, matrix};
use starkryoshka_field::{Ef, Fp};

/// Low-bit-first equality table, using `lo = v - hi`.
pub(super) fn eq_wires<'a>(point: &[E<'a>]) -> Vec<E<'a>> {
    let Some(first) = point.first() else {
        return Vec::new();
    };
    let mut t = vec![E::one(first.e())];
    for &x in point {
        let hi: Vec<E> = t.iter().map(|&v| v * x).collect();
        let lo: Vec<E> = t.iter().zip(&hi).map(|(&v, &h)| v - h).collect();
        t = lo.into_iter().chain(hi).collect();
    }
    t
}
/// The scale `7^a` of the second system.
fn sc(a: u64) -> Fp {
    Fp::PRIMITIVE_ROOT.pow_u64(a)
}
/// One-factor scale of coordinate `j` in the second system.
fn g(j: usize) -> Fp {
    sc(1 << j)
}
fn pow_table(x: E<'_>, n: usize) -> Vec<E<'_>> {
    let mut out = vec![E::one(x.e())];
    for i in 1..n {
        out.push(out[i - 1] * x);
    }
    out
}
fn product<'a>(items: &[E<'a>]) -> E<'a> {
    items
        .iter()
        .copied()
        .reduce(|a, b| a * b)
        .unwrap_or_else(|| E::one(items[0].e()))
}

pub(super) struct Factors<'a> {
    r: Vec<E<'a>>,
}
impl<'a> Factors<'a> {
    pub fn new(low: &[E<'a>]) -> Self {
        Self { r: low.to_vec() }
    }
    fn one(&self) -> E<'a> {
        E::one(self.r[0].e())
    }
    fn zero_factor(&self, j: usize) -> E<'a> {
        self.one() - self.r[j]
    }
    /// The batched transition and boundary weights at `GATED + 512 blk + 16 t + l`.
    pub fn wiring(&self, [a, b]: [E<'a>; 2], zk: bool) -> [E<'a>; 2] {
        let r = &self.r;
        let one = self.one();
        let lam = eq_wires(&r[..4]);
        let bp = pow_table(b, LANES);
        let combine = |kind: bool, l: usize| {
            bp.iter().enumerate().fold(E::zero(b.e()), |acc, (i, &x)| {
                acc + x.scale(matrix(kind, i, l))
            })
        };
        let px: Vec<E> = (0..LANES).map(|l| bp[l] * lam[l]).collect();
        let pe: Vec<E> = (0..LANES).map(|l| combine(false, l) * lam[l]).collect();
        let pi: Vec<E> = (0..LANES).map(|l| combine(true, l) * lam[l]).collect();
        // T(t) on bits 4..8 for t in the full rounds and 30, 31.
        let r45 = r[4] * r[5];
        let lo2 = [one - r[4] - r[5] + r45, r[4] - r45, r[5] - r45, r45];
        let r78 = r[7] * r[8];
        let h7 = r[6] * r78;
        let hi3 = |q: usize| match q {
            0 => self.zero_factor(6) * (one - r[7] - r[8] + r78),
            6 => r78 - h7,
            _ => h7,
        };
        let (h0, h6) = (hi3(0), hi3(6));
        let tval = |t: usize| {
            let h = match t >> 2 {
                0 => h0,
                6 => h6,
                _ => h7,
            };
            lo2[t & 3] * h
        };
        // Powers a^1..a^4 and a^24..a^32.
        let a2 = a.square();
        let a3 = a2 * a;
        let a4 = a2.square();
        let a8 = a4.square();
        let a16 = a8.square();
        let a24 = a16 * a8;
        let a27 = a24 * a3;
        let a28 = a24 * a4;
        let a29 = a28 * a;
        let a30 = a29 * a;
        let a31 = a30 * a;
        let a32 = a16.square();
        let full = [0usize, 1, 2, 3, 26, 27, 28, 29];
        let apow = [a, a2, a3, a4, a27, a28, a29, a30];
        let q: Vec<E> = full.iter().zip(apow).map(|(&t, x)| x * tval(t)).collect();
        let q30 = a31 * tval(30);
        let q31 = a32 * tval(31);
        let out_a = a * q30;
        let ra: Vec<E> = [a, a2, a4, a8, a16]
            .iter()
            .enumerate()
            .map(|(m, &x)| r[4 + m] * x)
            .collect();
        let mut h = r[15];
        for j in 10..15 {
            h = h * self.zero_factor(j);
        }
        let bk0 = self.zero_factor(9);
        let system = |s1: bool| -> E<'a> {
            let s = |x: u64| if s1 { sc(x) } else { Fp::ONE };
            let lanes = |v: &[E<'a>], range: core::ops::Range<usize>| {
                range.fold(E::zero(a.e()), |acc, l| acc + v[l].scale(s(l as u64)))
            };
            let xb = lanes(&px, 0..LANES);
            let out4 = lanes(&px, 0..4);
            let ec = lanes(&pe, 0..LANES);
            let i0 = pi[0];
            let irest = lanes(&pi, 1..LANES);
            let factors: Vec<E> = (0..5)
                .map(|m| {
                    let f1 = if s1 { g(4 + m) } else { Fp::ONE };
                    self.zero_factor(4 + m) + ra[m].scale(f1)
                })
                .collect();
            let a1 = a * product(&factors) - q31.scale(s(16 * 31));
            let sum_f = full.iter().zip(&q).fold(E::zero(a.e()), |acc, (&t, &x)| {
                acc + x.scale(s(16 * t as u64))
            });
            let a2f = a * sum_f;
            let a2p = a * (a1 - sum_f - q30.scale(s(480)));
            let low = xb * a1 - a2p * irest + out4 * out_a.scale(s(480));
            let high = ec * a2f + a2p * i0;
            let hs = h.scale(s(crate::GATED as u64));
            hs * (bk0 * low - (r[9] * high).scale(s(512)))
        };
        let s0 = system(false);
        let s1 = if zk { system(true) } else { E::zero(a.e()) };
        [s0, s1]
    }
    /// The deferred mask functional at `MASK + 32 j + 4 (t - 1) + c`.
    pub fn mask(&self, z: &[E<'a>], eta: E<'a>) -> [E<'a>; 2] {
        let r = &self.r;
        let one = self.one();
        let r01 = r[0] * r[1];
        let l2 = [one - r[0] - r[1] + r01, r[0] - r01, r[1] - r01];
        let u = Ef([Fp::ZERO, Fp::ONE, Fp::ZERO]);
        let jt = eq_wires(&r[5..9]);
        let mut hm = self.zero_factor(15);
        for &x in &r[9..15] {
            hm = hm * x;
        }
        let t3_zero = self.zero_factor(2) * self.zero_factor(3) * self.zero_factor(4);
        let tail = t3_zero * jt[12];
        let sum_t3_private = product(
            &(2..5)
                .map(|b| self.zero_factor(b) + r[b].scale(g(b)))
                .collect::<Vec<_>>(),
        );
        let mut terms = [E::zero(eta.e()); 2];
        for (j, &x) in z.iter().enumerate() {
            let x2 = x.square();
            let x4 = x2.square();
            let rx = [r[2] * x, r[3] * x2, r[4] * x4];
            let y = jt[j] * x;
            for (s1, out) in terms.iter_mut().enumerate() {
                let p: Vec<E> = (0..3)
                    .map(|b| {
                        let f1 = if s1 == 1 { g(2 + b) } else { Fp::ONE };
                        self.zero_factor(2 + b) + rx[b].scale(f1)
                    })
                    .collect();
                let scale = if s1 == 1 { sc(32 * j as u64) } else { Fp::ONE };
                *out += (y * product(&p)).scale(scale);
            }
        }
        let half = Ef::from_u64(1 << (crate::ROW_LOG - 1));
        let system = |s1: bool| -> E<'a> {
            let s = |x: u64| if s1 { sc(x) } else { Fp::ONE };
            let uu = (0..3).fold(E::zero(eta.e()), |acc, c| {
                let mut uc = Ef::ONE;
                for _ in 0..c {
                    uc *= u;
                }
                acc + l2[c].scale(s(c as u64)).mul_k(uc)
            });
            let sj = (0..12).fold(E::zero(eta.e()), |acc, j| {
                acc + jt[j].scale(s(32 * j as u64))
            });
            let st = if s1 { sum_t3_private } else { one };
            let inner = (st * sj).mul_k(half)
                + eta * terms[usize::from(s1)]
                + (eta + E::k(eta.e(), Ef::from_u64(4096))) * tail.scale(s(32 * 12));
            (hm.scale(s(MASK as u64)) * uu) * inner
        };
        [system(false), system(true)]
    }
    /// Batched weights of the eight column claims.
    pub fn points(&self, z: &[E<'a>], beta: E<'a>, zk: bool) -> [E<'a>; 2] {
        let r = &self.r;
        let coords: Vec<(usize, E)> = (0..9)
            .map(|j| (j, z[j]))
            .chain((0..3).map(|m| (12 + m, z[9 + m])))
            .collect();
        let zr: Vec<E> = coords.iter().map(|&(j, x)| x * r[j]).collect();
        let b2 = beta.square();
        let b4 = b2.square();
        let rb = [r[9] * beta, r[10] * b2, r[11] * b4];
        let system = |s1: bool| -> E<'a> {
            let phi: Vec<E> = coords
                .iter()
                .zip(&zr)
                .map(|(&(j, x), &p)| {
                    let c = if s1 { Fp::ONE + g(j) } else { Fp::TWO };
                    self.zero_factor(j) - x + p.scale(c)
                })
                .collect();
            let selectors: Vec<E> = (0..3)
                .map(|b| {
                    let f1 = if s1 { g(9 + b) } else { Fp::ONE };
                    self.zero_factor(9 + b) + rb[b].scale(f1)
                })
                .collect();
            let last = if s1 { g(15) } else { Fp::ONE };
            product(&phi) * (r[15] * product(&selectors)).scale(last)
        };
        let s0 = system(false);
        let s1 = if zk { system(true) } else { E::zero(beta.e()) };
        [s0, s1]
    }
}
