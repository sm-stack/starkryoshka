//! Multipoint evaluation at arbitrary points with subproduct trees.
//!
//! The transposed algorithm of Bostan, Lecerf and Schost: the evaluation map
//! is the transpose of `v -> (sum_i v_i / (1 - a_i X)) mod X^n`. One
//! multiplication by `1 / rev(T)` at the root, then one middle product per
//! child on the way down, each a cyclic convolution against cached
//! transforms of the subproduct tree. The tree is shared by all polynomials
//! evaluated at the same block of points.
//!
//! Remainders stay in the transform domain between levels: the next level's
//! transform of a child comes from two half-size transforms of the parent's
//! product (see `Tree::halve`), and the root folds its coefficient reversal
//! into precomputed spectra. The lowest levels use direct middle products
//! on coefficients. Every step is exact field arithmetic, so the values, and
//! hence the commitments, do not depend on the schedule.
#![allow(
    clippy::many_single_char_names,
    reason = "transform and polynomial notation"
)]
use crate::{Error, Result};
use alloc::{vec, vec::Vec};
use starkryoshka_field::{
    Fp,
    packed::{self, Packed},
};

// The nontrivial transform stages have a power-of-two half-width >= 4.
#[inline]
fn butterflies<const INVERSE: bool>(lo: &mut [Fp], hi: &mut [Fp], tw: &[Fp]) {
    if packed::ENABLED {
        for ((a, b), &w) in lo
            .as_chunks_mut::<4>()
            .0
            .iter_mut()
            .zip(hi.as_chunks_mut::<4>().0)
            .zip(tw.as_chunks::<4>().0)
        {
            packed::butterfly::<INVERSE>(a, b, w);
        }
    } else {
        let (a, b) = (lo[0], hi[0]);
        lo[0] = a + b;
        hi[0] = a - b;
        for ((a, b), &w) in lo[1..].iter_mut().zip(&mut hi[1..]).zip(&tw[1..]) {
            let v = if INVERSE { *b * w } else { *b };
            *b = if INVERSE { *a - v } else { (*a - v) * w };
            *a += v;
        }
    }
}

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
        let n = x.len();
        let mut h = n / 2;
        while h >= 4 {
            let tw = &self.tw[h..2 * h];
            for block in x.chunks_exact_mut(2 * h) {
                let (lo, hi) = block.split_at_mut(h);
                butterflies::<false>(lo, hi, tw);
            }
            h /= 2;
        }
        if n >= 4 {
            let w = self.tw[3];
            for q in x.as_chunks_mut::<4>().0 {
                let (s0, s2) = (q[0] + q[2], q[0] - q[2]);
                let (s1, s3) = (q[1] + q[3], (q[1] - q[3]) * w);
                *q = [s0 + s1, s0 - s1, s2 + s3, s2 - s3];
            }
        } else if n == 2 {
            let (a, b) = (x[0], x[1]);
            x[0] = a + b;
            x[1] = a - b;
        }
    }

    /// Decimation in time: bit-reversed order in, natural order out, times
    /// the length (no `1/n` scaling).
    pub(crate) fn inverse(&self, x: &mut [Fp]) {
        let n = x.len();
        if n >= 4 {
            let w = self.itw[3];
            for q in x.as_chunks_mut::<4>().0 {
                let (s0, s1) = (q[0] + q[1], q[0] - q[1]);
                let (s2, s3) = (q[2] + q[3], (q[2] - q[3]) * w);
                *q = [s0 + s2, s1 + s3, s0 - s2, s1 - s3];
            }
        } else if n == 2 {
            let (a, b) = (x[0], x[1]);
            x[0] = a + b;
            x[1] = a - b;
        }
        let mut h = 4;
        while h < n {
            let tw = &self.itw[h..2 * h];
            for block in x.chunks_exact_mut(2 * h) {
                let (lo, hi) = block.split_at_mut(h);
                butterflies::<true>(lo, hi, tw);
            }
            h *= 2;
        }
    }
}

/// `P` with its low `log` bits reversed.
fn bit_reverse(log: u32, p: usize) -> usize {
    if log == 0 {
        0
    } else {
        p.reverse_bits() >> (usize::BITS - log)
    }
}

/// Bit-reversed position of `-K mod n` for the bit-reversed position `P`
/// of `K`: reversing coefficients maps the value at `w^K` to `w^-K`.
fn mirror(log: u32, p: usize) -> usize {
    let n = 1usize << log;
    bit_reverse(log, (n - bit_reverse(log, p)) & (n - 1))
}

fn inv_len(n: usize) -> Fp {
    Fp::HALF.pow(u64::from(n.trailing_zeros()))
}

fn product<const ADD: bool>(dst: &mut [Fp], a: &[Fp], b: &[Fp]) {
    if packed::ENABLED && dst.len().is_multiple_of(4) {
        for ((z, &x), &y) in dst
            .as_chunks_mut::<4>()
            .0
            .iter_mut()
            .zip(a.as_chunks::<4>().0)
            .zip(b.as_chunks::<4>().0)
        {
            let p = Packed::new(x) * Packed::new(y);
            *z = if ADD { Packed::new(*z) + p } else { p }.unpack();
        }
    } else {
        for ((z, &x), &y) in dst.iter_mut().zip(a).zip(b) {
            *z = if ADD { *z + x * y } else { x * y };
        }
    }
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
        // deg(a*g) <= 3m-2, so cyclic wrap can only land below
        // degree m. The second product has degree at most 2m-2.
        let size = 2 * m;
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

/// Levels at or below this one use direct middle products on coefficients.
const DIRECT: usize = 4;

/// Coefficients `[h, 2h)` of `q s` for `q` of length `2h` and the monic `s`
/// of degree `h = H` given by its `h` low coefficients.
#[inline]
#[allow(
    clippy::cast_possible_truncation,
    reason = "Split a double-width product into words"
)]
fn middle<const H: usize>(q: &[Fp], s: &[Fp], out: &mut [Fp]) {
    let (q, s, out) = (&q[..2 * H], &s[..H], &mut out[..H]);
    for (m, dst) in out.iter_mut().enumerate() {
        // Accumulate unreduced products as `hi 2^64 + lo`, both below 2^68.
        let mut lo = u128::from(q[m].as_u64());
        let mut hi = 0u128;
        for (j, c) in s.iter().enumerate() {
            let p = u128::from(q[m + H - j].as_u64()) * u128::from(c.as_u64());
            lo += u128::from(p as u64);
            hi += p >> 64;
        }
        // 2^64 = 2^32 - 1 modulo p.
        *dst = Fp::from_u128(hi * 0xffff_ffff + lo);
    }
}

/// One level of direct middle products: node `k` of `cur` (length `2h`)
/// yields children `2k` and `2k + 1` against their siblings in `nodes`.
fn direct_level<const H: usize>(cur: &[Fp], nodes: &[Fp], next: &mut [Fp]) {
    for (k, (q, dst)) in cur
        .chunks_exact(2 * H)
        .zip(next.chunks_exact_mut(2 * H))
        .enumerate()
    {
        let (left, right) = nodes[2 * k * H..(2 * k + 2) * H].split_at(H);
        let (d0, d1) = dst.split_at_mut(H);
        middle::<H>(q, right, d0);
        middle::<H>(q, left, d1);
    }
}

/// Subproduct tree of one block of `n = 2^log` points.
pub(crate) struct Tree {
    log: u32,
    points: Vec<Fp>,
    // `nodes[c]` for `1 <= c < DIRECT`: low coefficients of the monic
    // level-`c` node polynomials, concatenated.
    nodes: Vec<Vec<Fp>>,
    // `cache[c]` for `DIRECT <= c < log`: transforms of size `2^(c+1)` of the
    // level-`c` node polynomials, scaled by `2^-(c+1)`. Above `DIRECT` the
    // first (even) half of each transform is scaled by a further `2^c`.
    cache: Vec<Vec<Fp>>,
    // Transform of size `2n` of `1 / rev(T) mod X^n`, scaled by `1/(2n)`;
    // the even half is mirrored and scaled further, see `eval`.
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
        let mut nodes = vec![Vec::new(); DIRECT.min(log as usize)];
        let mut cache = vec![Vec::new(); log as usize];
        for c in 1..log as usize {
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
            if c < DIRECT {
                nodes[c] = core::mem::replace(&mut lower, next);
            } else {
                if c > DIRECT {
                    let h = Fp::from_u64(s as u64);
                    for t in cc.chunks_exact_mut(size) {
                        scale(&mut t[..s], h);
                    }
                }
                cache[c] = cc;
                lower = next;
            }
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
        // Even half: mirrored and scaled by `n w_n^-K`, see `eval`.
        let up = Fp::from_u64(n as u64);
        let even: Vec<Fp> = (0..n)
            .map(|p| {
                let k = bit_reverse(log, p);
                let w = if k < n / 2 {
                    ntt.itw[n / 2 + k]
                } else {
                    -ntt.itw[k]
                };
                up * w * root[mirror(log, p)]
            })
            .collect();
        root[..n].copy_from_slice(&even);
        Self {
            log,
            points,
            nodes,
            cache,
            root,
        }
    }

    /// Transform of size `2n` of the reversed coefficients of `f`, with the
    /// even half mirrored (position `P` holds position `mirror(P)`).
    pub(crate) fn reversed(ntt: &Ntt, f: &[Fp]) -> Vec<Fp> {
        let n = f.len();
        let mut v = vec![Fp::ZERO; 2 * n];
        for (dst, src) in v.iter_mut().zip(f.iter().rev()) {
            *dst = *src;
        }
        ntt.forward(&mut v);
        let even: Vec<Fp> = (0..n).map(|p| v[mirror(n.trailing_zeros(), p)]).collect();
        v[..n].copy_from_slice(&even);
        v
    }

    /// One transform-domain step at level `l > DIRECT + 1` for node `k`:
    /// from the size-`2h` transform `a` of its remainder to the size-`h`
    /// transforms of its two children in `dst`.
    ///
    /// The upper half `c` of the cyclic product `b` with transform `B`
    /// satisfies `DFT_h(c) = h B_even - DFT_h(w^-m IDFT_h(B_odd))`, so each
    /// child costs two half-size transforms instead of a full-size inverse
    /// followed by the next level's forward transform.
    fn halve(&self, ntt: &Ntt, l: usize, k: usize, a: &[Fp], dst: &mut [Fp], y: &mut [Fp]) {
        let h = 1usize << (l - 1);
        // h >= 32. Each of the three spectral products has complete lanes.
        debug_assert_eq!(h % 4, 0);
        let size = 2 * h;
        let cc = &self.cache[l - 1];
        let twist = &ntt.itw[h..size];
        let y = &mut y[..h];
        let (ae, ao) = a.split_at(h);
        let left = &cc[2 * k * size..(2 * k + 1) * size];
        let right = &cc[(2 * k + 1) * size..(2 * k + 2) * size];
        for (d, sibling) in dst.chunks_exact_mut(h).zip([right, left]) {
            let (se, so) = sibling.split_at(h);
            if packed::ENABLED {
                for ((t, &x), &z) in y
                    .as_chunks_mut::<4>()
                    .0
                    .iter_mut()
                    .zip(ao.as_chunks::<4>().0)
                    .zip(so.as_chunks::<4>().0)
                {
                    *t = (Packed::new(x) * Packed::new(z)).unpack();
                }
            } else {
                for ((t, &x), &z) in y.iter_mut().zip(ao).zip(so) {
                    *t = x * z;
                }
            }
            ntt.inverse(y);
            if packed::ENABLED {
                for (t, &w) in y
                    .as_chunks_mut::<4>()
                    .0
                    .iter_mut()
                    .zip(twist.as_chunks::<4>().0)
                {
                    *t = (Packed::new(*t) * Packed::new(w)).unpack();
                }
            } else {
                for (t, &w) in y.iter_mut().zip(twist) {
                    *t *= w;
                }
            }
            ntt.forward(y);
            if packed::ENABLED {
                for (((t, &x), &z), &v) in d
                    .as_chunks_mut::<4>()
                    .0
                    .iter_mut()
                    .zip(ae.as_chunks::<4>().0)
                    .zip(se.as_chunks::<4>().0)
                    .zip(y.as_chunks::<4>().0)
                {
                    *t = (Packed::new(x) * Packed::new(z) - Packed::new(v)).unpack();
                }
            } else {
                for (((t, &x), &z), &v) in d.iter_mut().zip(ae).zip(se).zip(y.iter()) {
                    *t = x * z - v;
                }
            }
        }
    }

    /// The last transform-domain step, at level `DIRECT + 1` for node `k`:
    /// children of the remainder with transform `q` in coefficients.
    fn unfold(&self, ntt: &Ntt, k: usize, q: &[Fp], dst: &mut [Fp], b: &mut [Fp]) {
        let h = 1usize << DIRECT;
        let size = 2 * h;
        let cc = &self.cache[DIRECT];
        let b = &mut b[..size];
        let left = &cc[2 * k * size..(2 * k + 1) * size];
        let right = &cc[(2 * k + 1) * size..(2 * k + 2) * size];
        for (d, sibling) in dst.chunks_exact_mut(h).zip([right, left]) {
            for ((t, &x), &y) in b.iter_mut().zip(q).zip(sibling) {
                *t = x * y;
            }
            ntt.inverse(b);
            d.copy_from_slice(&b[h..size]);
        }
    }

    /// The root step: the transform of size `n` of the remainder of the
    /// whole block, or its coefficients when no transform level follows.
    fn top(&self, ntt: &Ntt, rev: &[Fp], cur: &mut [Fp], b: &mut [Fp]) {
        let n = self.points.len();
        let (b, cur) = (&mut b[..n], &mut cur[..n]);
        // The lower half `c` of the size-2n cyclic product `a` with spectrum
        // `A` is `IDFT_n(A_even) + w_2n^-m IDFT_n(A_odd)`. Its reversal in
        // the size-n transform domain: the even part becomes the mirrored
        // `n w_n^-K A_even`, folded into `reversed` and `root`; the odd part
        // is reversed in coefficients and transformed.
        let (re, ro) = rev.split_at(n);
        let (te, to) = self.root.split_at(n);
        product::<false>(b, ro, to);
        ntt.inverse(b);
        let twist = &ntt.itw[n..2 * n];
        for ((c, &y), &w) in cur.iter_mut().zip(b.iter().rev()).zip(twist.iter().rev()) {
            *c = y * w;
        }
        ntt.forward(cur);
        product::<true>(cur, re, te);
        if self.log as usize <= DIRECT {
            ntt.inverse(cur);
            scale(cur, inv_len(n));
        }
    }

    /// Evaluate every polynomial `f`, given as `reversed(f)`, at every point
    /// of the block, level by level with all polynomials at each node.
    pub(crate) fn eval(
        &self,
        ntt: &Ntt,
        revs: &[Vec<Fp>],
        outs: &mut [Vec<Fp>],
        scratch: &mut Scratch,
    ) {
        let n = self.points.len();
        let log = self.log as usize;
        let Scratch { cur, next, b } = scratch;
        for (rev, c) in revs.iter().zip(cur.chunks_exact_mut(n)) {
            self.top(ntt, rev, c, b);
        }
        let polys = revs.len();
        if log > DIRECT {
            for l in (DIRECT + 2..=log).rev() {
                let size = 1usize << l;
                for k in 0..n / size {
                    for p in 0..polys {
                        let at = p * n + k * size;
                        let a = &cur[at..at + size];
                        self.halve(ntt, l, k, a, &mut next[at..at + size], b);
                    }
                }
                core::mem::swap(cur, next);
            }
            let size = 2usize << DIRECT;
            for k in 0..n / size {
                for p in 0..polys {
                    let at = p * n + k * size;
                    self.unfold(ntt, k, &cur[at..at + size], &mut next[at..at + size], b);
                }
            }
            core::mem::swap(cur, next);
        }
        for l in (2..=log.min(DIRECT)).rev() {
            let nodes = &self.nodes[l - 1];
            for (c, d) in cur
                .chunks_exact(n)
                .zip(next.chunks_exact_mut(n))
                .take(polys)
            {
                match l {
                    2 => direct_level::<2>(c, nodes, d),
                    3 => direct_level::<4>(c, nodes, d),
                    4 => direct_level::<8>(c, nodes, d),
                    _ => unreachable!("DIRECT is at most 4"),
                }
            }
            core::mem::swap(cur, next);
        }
        for (c, out) in cur.chunks_exact(n).zip(outs.iter_mut()) {
            if packed::ENABLED && n >= 4 {
                for ((&[u, v, w, x], &[a, b, d, e]), dst) in self
                    .points
                    .as_chunks::<4>()
                    .0
                    .iter()
                    .zip(c.as_chunks::<4>().0)
                    .zip(out.as_chunks_mut::<4>().0)
                {
                    *dst = (Packed::new([a, a, d, d])
                        - Packed::new([v, u, x, w]) * Packed::new([b, b, e, e]))
                    .unpack();
                }
                continue;
            }
            for ((pair, q), dst) in self
                .points
                .as_chunks::<2>()
                .0
                .iter()
                .zip(c.as_chunks::<2>().0)
                .zip(out.as_chunks_mut::<2>().0)
            {
                dst[0] = q[0] - pair[1] * q[1];
                dst[1] = q[0] - pair[0] * q[1];
            }
        }
    }
}

/// Reusable buffers of the evaluation of `polys` polynomials.
pub(crate) struct Scratch {
    cur: Vec<Fp>,
    next: Vec<Fp>,
    b: Vec<Fp>,
}

impl Scratch {
    pub(crate) fn new(n: usize, polys: usize) -> Self {
        Self {
            cur: vec![Fp::ZERO; n * polys],
            next: vec![Fp::ZERO; n * polys],
            b: vec![Fp::ZERO; n],
        }
    }
}

/// Public evaluation data for batched implementations of the transposed
/// product tree. One plan covers all point blocks of the same length.
pub struct EvaluationPlan {
    ntt: Ntt,
    n: usize,
}

impl EvaluationPlan {
    /// Construct the plan for a production row width.
    ///
    /// # Errors
    /// Rejects other lengths.
    pub fn new(n: usize) -> Result<Self> {
        if !matches!(n, crate::WIDTH0 | crate::WIDTH1) {
            return Err(Error::Params);
        }
        Ok(Self {
            ntt: Ntt::new(n.ilog2() + 1)?,
            n,
        })
    }

    /// Forward and inverse twiddles, each indexed by half-width plus offset.
    #[must_use]
    pub fn twiddles(&self) -> (&[Fp], &[Fp]) {
        (&self.ntt.tw, &self.ntt.itw)
    }

    /// Mirrored spectrum of one reversed polynomial.
    ///
    /// # Errors
    /// Rejects a polynomial of the wrong length.
    pub fn reversed(&self, poly: &[Fp]) -> Result<Vec<Fp>> {
        if poly.len() != self.n {
            return Err(Error::Params);
        }
        Ok(Tree::reversed(&self.ntt, poly))
    }

    /// Points, low monic coefficients (sizes 2, 4, 8), scaled spectra
    /// (sizes 16 through n/2), then the mirrored root. No witness data.
    ///
    /// # Errors
    /// Rejects a block of the wrong length.
    pub fn spectra(&self, points: Vec<Fp>) -> Result<Vec<Fp>> {
        if points.len() != self.n {
            return Err(Error::Params);
        }
        let tree = Tree::new(&self.ntt, points);
        let mut data = tree.points;
        data.extend(tree.nodes.into_iter().flatten());
        data.extend(tree.cache.into_iter().flatten());
        data.extend(tree.root);
        Ok(data)
    }
}
