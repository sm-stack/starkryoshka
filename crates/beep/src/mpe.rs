//! Multipoint evaluation at arbitrary points with subproduct trees.
//!
//! The transposed algorithm of Bostan, Lecerf and Schost: the evaluation map
//! is the transpose of `v -> (sum_i v_i / (1 - a_i X)) mod X^n`. One
//! multiplication by `1 / rev(T)` at the root, then one middle product per
//! child on the way down, each a cyclic convolution against cached
//! transforms of the subproduct tree. The tree is shared by all polynomials
//! evaluated at the same block of points.
#![allow(
    clippy::many_single_char_names,
    reason = "transform and polynomial notation"
)]
use crate::{Error, Result};
use alloc::{vec, vec::Vec};
use starkryoshka_field::Fp;

/// Radix-2 transforms with twiddles for every size up to `2^log_max`.
pub(crate) struct Ntt {
    tw: Vec<Fp>,
    itw: Vec<Fp>,
}

impl Ntt {
    pub(crate) fn new(log_max: u32) -> Result<Self> {
        let n = 1usize << log_max;
        let mut tw = vec![Fp::ONE; n];
        let mut itw = vec![Fp::ONE; n];
        let mut h = 1;
        while h < n {
            let log = (2 * h).trailing_zeros();
            let w = Fp::two_adic_root_of_unity(log).map_err(|_| Error::Params)?;
            let iw = Fp::inv_two_adic_root_of_unity(log).map_err(|_| Error::Params)?;
            let (mut a, mut b) = (Fp::ONE, Fp::ONE);
            for j in 0..h {
                tw[h + j] = a;
                itw[h + j] = b;
                a *= w;
                b *= iw;
            }
            h *= 2;
        }
        Ok(Self { tw, itw })
    }

    /// Decimation in frequency: natural order in, bit-reversed order out.
    pub(crate) fn forward(&self, x: &mut [Fp]) {
        let mut h = x.len() / 2;
        while h >= 1 {
            let tw = &self.tw[h..2 * h];
            for block in x.chunks_exact_mut(2 * h) {
                let (lo, hi) = block.split_at_mut(h);
                for ((a, b), &w) in lo.iter_mut().zip(hi.iter_mut()).zip(tw) {
                    let s = *a + *b;
                    *b = (*a - *b) * w;
                    *a = s;
                }
            }
            h /= 2;
        }
    }

    /// Decimation in time: bit-reversed order in, natural order out, times
    /// the length (no `1/n` scaling).
    pub(crate) fn inverse(&self, x: &mut [Fp]) {
        let n = x.len();
        let mut h = 1;
        while h < n {
            let tw = &self.itw[h..2 * h];
            for block in x.chunks_exact_mut(2 * h) {
                let (lo, hi) = block.split_at_mut(h);
                for ((a, b), &w) in lo.iter_mut().zip(hi.iter_mut()).zip(tw) {
                    let v = *b * w;
                    let u = *a;
                    *a = u + v;
                    *b = u - v;
                }
            }
            h *= 2;
        }
    }
}

fn inv_len(n: usize) -> Fp {
    Fp::HALF.pow(u64::from(n.trailing_zeros()))
}

fn scale(x: &mut [Fp], s: Fp) {
    for v in x {
        *v *= s;
    }
}

/// `1 / a mod X^n` by Newton iteration, for `a[0] = 1`.
fn inverse_series(ntt: &Ntt, a: &[Fp]) -> Vec<Fp> {
    let n = a.len();
    let mut g = vec![Fp::ONE];
    let mut m = 1;
    while m < n {
        let size = 4 * m;
        let s = inv_len(size);
        let mut ga = vec![Fp::ZERO; size];
        ga[..m].copy_from_slice(&g);
        ntt.forward(&mut ga);
        let mut e = vec![Fp::ZERO; size];
        e[..2 * m].copy_from_slice(&a[..2 * m]);
        ntt.forward(&mut e);
        for (x, y) in e.iter_mut().zip(&ga) {
            *x *= *y;
        }
        ntt.inverse(&mut e);
        // a g = 1 mod X^m; keep the next m coefficients.
        let mut h = vec![Fp::ZERO; size];
        for (dst, src) in h.iter_mut().zip(&e[m..2 * m]) {
            *dst = *src * s;
        }
        ntt.forward(&mut h);
        for (x, y) in h.iter_mut().zip(&ga) {
            *x *= *y;
        }
        ntt.inverse(&mut h);
        g.extend(h[..m].iter().map(|&x| -(x * s)));
        m *= 2;
    }
    g
}

/// Subproduct tree of one block of `n = 2^log` points.
pub(crate) struct Tree {
    log: u32,
    points: Vec<Fp>,
    // `cache[c]` for `1 <= c < log`: transforms of size `2^(c+1)` of the
    // level-`c` node polynomials, scaled by `2^-(c+1)`.
    cache: Vec<Vec<Fp>>,
    // Transform of size `2n` of `1 / rev(T) mod X^n`, scaled by `1/(2n)`.
    root: Vec<Fp>,
}

impl Tree {
    pub(crate) fn new(ntt: &Ntt, points: Vec<Fp>) -> Self {
        let n = points.len();
        let log = n.trailing_zeros();
        // Low coefficients of the monic level-c nodes, concatenated.
        let mut lower = vec![Fp::ZERO; n];
        for (k, pair) in points.as_chunks::<2>().0.iter().enumerate() {
            lower[2 * k] = pair[0] * pair[1];
            lower[2 * k + 1] = -(pair[0] + pair[1]);
        }
        let mut cache = vec![Vec::new(); log as usize];
        for (c, slot) in cache.iter_mut().enumerate().skip(1) {
            let s = 1usize << c;
            let size = 2 * s;
            let inv = inv_len(size);
            let mut cc = vec![Fp::ZERO; 2 * n];
            for (k, dst) in cc.chunks_exact_mut(size).enumerate() {
                dst[..s].copy_from_slice(&lower[k * s..(k + 1) * s]);
                dst[s] = Fp::ONE;
                ntt.forward(dst);
                scale(dst, inv);
            }
            let up = Fp::from_u64(size as u64);
            let mut next = vec![Fp::ZERO; n];
            for (k, dst) in next.chunks_exact_mut(size).enumerate() {
                let l = &cc[2 * k * size..(2 * k + 1) * size];
                let r = &cc[(2 * k + 1) * size..(2 * k + 2) * size];
                for ((d, &x), &y) in dst.iter_mut().zip(l).zip(r) {
                    *d = x * y;
                }
                ntt.inverse(dst);
                scale(dst, up);
                // The product is X^size + lower; the cycle folds X^size to one.
                dst[0] -= Fp::ONE;
            }
            *slot = cc;
            lower = next;
        }
        // rev(T) = 1 + sum_k lower[n - k] X^k.
        let mut rev = vec![Fp::ZERO; n];
        rev[0] = Fp::ONE;
        for k in 1..n {
            rev[k] = lower[n - k];
        }
        let inv = inverse_series(ntt, &rev);
        let mut root = vec![Fp::ZERO; 2 * n];
        root[..n].copy_from_slice(&inv);
        ntt.forward(&mut root);
        scale(&mut root, inv_len(2 * n));
        Self {
            log,
            points,
            cache,
            root,
        }
    }

    /// Transform of size `2n` of the reversed coefficients of `f`.
    pub(crate) fn reversed(ntt: &Ntt, f: &[Fp]) -> Vec<Fp> {
        let n = f.len();
        let mut v = vec![Fp::ZERO; 2 * n];
        for (dst, src) in v.iter_mut().zip(f.iter().rev()) {
            *dst = *src;
        }
        ntt.forward(&mut v);
        v
    }

    /// Evaluate `f`, given as `reversed(f)`, at every point of the block.
    pub(crate) fn eval(&self, ntt: &Ntt, rev: &[Fp], out: &mut [Fp], scratch: &mut Scratch) {
        let n = self.points.len();
        let Scratch { cur, next, a, b } = scratch;
        for ((d, &x), &y) in a.iter_mut().zip(rev).zip(&self.root) {
            *d = x * y;
        }
        ntt.inverse(&mut a[..2 * n]);
        for (k, c) in cur[..n].iter_mut().enumerate() {
            *c = a[n - 1 - k];
        }
        for l in (2..=self.log as usize).rev() {
            let h = 1usize << (l - 1);
            let size = 2 * h;
            let cc = &self.cache[l - 1];
            for k in 0..n / size {
                let q = &cur[k * size..(k + 1) * size];
                a[..size].copy_from_slice(q);
                ntt.forward(&mut a[..size]);
                let left = &cc[2 * k * size..(2 * k + 1) * size];
                let right = &cc[(2 * k + 1) * size..(2 * k + 2) * size];
                for (half, sibling) in [(0, right), (h, left)] {
                    for ((d, &x), &y) in b[..size].iter_mut().zip(&a[..size]).zip(sibling) {
                        *d = x * y;
                    }
                    ntt.inverse(&mut b[..size]);
                    next[k * size + half..k * size + half + h].copy_from_slice(&b[h..size]);
                }
            }
            core::mem::swap(cur, next);
        }
        for (k, (pair, dst)) in self
            .points
            .as_chunks::<2>()
            .0
            .iter()
            .zip(out.as_chunks_mut::<2>().0)
            .enumerate()
        {
            let (q0, q1) = (cur[2 * k], cur[2 * k + 1]);
            dst[0] = q0 - pair[1] * q1;
            dst[1] = q0 - pair[0] * q1;
        }
    }
}

/// Reusable buffers of one evaluation.
pub(crate) struct Scratch {
    cur: Vec<Fp>,
    next: Vec<Fp>,
    a: Vec<Fp>,
    b: Vec<Fp>,
}

impl Scratch {
    pub(crate) fn new(n: usize) -> Self {
        Self {
            cur: vec![Fp::ZERO; n],
            next: vec![Fp::ZERO; n],
            a: vec![Fp::ZERO; 2 * n],
            b: vec![Fp::ZERO; 2 * n],
        }
    }
}
