//! Eight interleaved width-16 permutations on NEON.
//!
//! A lane is held as two signed 64-bit limbs, `lo + hi * 2^32`, so the linear
//! layers are plain additions. S-boxes run in the integer unit, which has the
//! only 64-bit multipliers, and are staggered against the linear layers of the
//! other half of the batch.
//!
//! Two identities modulo p remove most reductions. A seventh power takes six
//! Montgomery factors `2^-64`, and `2^384 = 1`, so Montgomery products return
//! it exactly. Scaling the state by 32 in each partial round makes the
//! diagonal integral, except for `2^-32 = 1 - 2^32`, which only moves limbs.
//! The scale is a power of two, known in advance, and leaves with the output.
use core::arch::aarch64::{
    int64x2_t, uint64x2_t, vaddq_s64, vaddq_u64, vandq_s64, vandq_u64, vcgtq_u64, vcombine_u64,
    vcreate_u64, vdupq_n_s64, vdupq_n_u64, vgetq_lane_u64, vreinterpretq_s64_u64,
    vreinterpretq_u64_s64, vshlq_n_s64, vshlq_n_u64, vshrq_n_s64, vshrq_n_u64, vsraq_n_s64,
    vsraq_n_u64, vsubq_s64, vsubq_u64,
};

const MODULUS: u64 = 0xffff_ffff_0000_0001;
const PARTIAL: usize = 22;
const LOW: u64 = 0xffff_ffff;
/// Multiple of p that keeps the high limb positive before a merge.
const BIAS: u64 = 1 << 24;
/// Exponent of the scale after all partial rounds.
const SCALE: usize = 5 * PARTIAL;

/// `2^e mod p`. The order of two is 192 and `2^96 = -1`.
const fn power(e: usize) -> u64 {
    let e = e % 192;
    let (e, negative) = (e % 96, e >= 96);
    let x = if e < 64 {
        (1u128 << e) % MODULUS as u128
    } else {
        // 2^64 = 2^32 - 1.
        ((1u128 << (e - 32)) - (1u128 << (e - 64))) % MODULUS as u128
    };
    #[allow(clippy::cast_possible_truncation, reason = "reduced modulo p")]
    let x = x as u64;
    if negative { MODULUS - x } else { x }
}

/// A round key times `2^e`, plus the bias, in limbs.
const fn key(k: u64, e: usize) -> [i64; 2] {
    let x = (k as u128 * power(e) as u128 + BIAS as u128) % MODULUS as u128;
    [
        (x & LOW as u128) as i64,
        ((x >> 32) as u64 + BIAS * LOW) as i64,
    ]
}

/// Scale exponents before each full round and in the output.
const FULL_SCALE: [usize; 9] = {
    let mut e = [0; 9];
    let mut r = 4;
    e[4] = SCALE;
    while r < 8 {
        e[r + 1] = 7 * e[r] % 192;
        r += 1;
    }
    e
};

/// Round keys of the width-16 permutation in the form of the packed kernel.
pub struct Keys {
    full: [[[i64; 2]; 16]; 8],
    /// Key and output correction of each partial round. With `s = 32^t`, the
    /// S-box maps `s x` to `s^7 x^7`. The product by `s^-6` is not reduced
    /// and still takes the Montgomery factor `2^-64`.
    inner: [([i64; 2], u64); PARTIAL],
}
impl Keys {
    /// Four full rounds, the partial rounds, then four full rounds.
    #[must_use]
    pub const fn new(keys: &[u64; 128 + PARTIAL]) -> Self {
        let mut out = Self {
            full: [[[0; 2]; 16]; 8],
            inner: [([0; 2], 0); PARTIAL],
        };
        let mut i = 0;
        while i < 128 {
            let r = i / 16;
            let at = if r < 4 { i } else { i + PARTIAL };
            out.full[r][i % 16] = key(keys[at], FULL_SCALE[r]);
            i += 1;
        }
        let mut t = 0;
        while t < PARTIAL {
            out.inner[t] = (key(keys[64 + t], 5 * t), power(192 * 4 + 64 - 30 * t));
            t += 1;
        }
        out
    }
}

/// `a * b / 2^64` as a `u64` representative, with `p` the modulus.
///
/// Compilers vectorize pairs of these reductions, which moves every operand
/// across register files, or trade the third product for more carries. Both
/// cost a third of the throughput, so fix the instructions.
#[inline]
fn mont(a: u64, b: u64, p: u64) -> u64 {
    let r;
    // SAFETY: plain arithmetic on the named registers. With 2^32 + 1 the
    // inverse of p, the low words of a * b and m * p agree, and the
    // difference of the high words is the quotient up to one multiple of p.
    unsafe {
        core::arch::asm!(
            "mul {m}, {a}, {b}",
            "umulh {r}, {a}, {b}",
            "add {m}, {m}, {m}, lsl #32",
            "umulh {m}, {m}, {p}",
            "subs {r}, {r}, {m}",
            "csel {m}, {p}, xzr, lo",
            "add {r}, {r}, {m}",
            a = in(reg) a, b = in(reg) b, p = in(reg) p,
            m = out(reg) _, r = out(reg) r,
            options(pure, nomem, nostack)
        );
    }
    r
}

/// Removes the final scale by a Montgomery product.
const UNSCALE: u64 = power(192 + 64 - FULL_SCALE[8]);
/// The bias of a merge without a key.
const PLAIN: [i64; 2] = key(0, 0);

#[derive(Clone, Copy)]
struct Lane {
    lo: int64x2_t,
    hi: int64x2_t,
}

#[inline]
#[target_feature(enable = "neon")]
fn pair(a: u64, b: u64) -> uint64x2_t {
    vcombine_u64(vcreate_u64(a), vcreate_u64(b))
}

impl Lane {
    #[inline]
    #[target_feature(enable = "neon")]
    fn split(x: uint64x2_t) -> Self {
        Self {
            lo: vreinterpretq_s64_u64(vandq_u64(x, vdupq_n_u64(LOW))),
            hi: vreinterpretq_s64_u64(vshrq_n_u64::<32>(x)),
        }
    }
    #[inline]
    #[target_feature(enable = "neon")]
    fn add(self, o: Self) -> Self {
        Self {
            lo: vaddq_s64(self.lo, o.lo),
            hi: vaddq_s64(self.hi, o.hi),
        }
    }
    #[inline]
    #[target_feature(enable = "neon")]
    fn sub(self, o: Self) -> Self {
        Self {
            lo: vsubq_s64(self.lo, o.lo),
            hi: vsubq_s64(self.hi, o.hi),
        }
    }
    #[inline]
    #[target_feature(enable = "neon")]
    fn shl<const K: i32>(self) -> Self {
        Self {
            lo: vshlq_n_s64::<K>(self.lo),
            hi: vshlq_n_s64::<K>(self.hi),
        }
    }
    /// Bring both limbs back to about 32 bits.
    #[inline]
    #[target_feature(enable = "neon")]
    fn carry(self) -> Self {
        let mask = vdupq_n_s64(LOW as i64);
        // 2^64 = 2^32 - 1.
        let top = vshrq_n_s64::<32>(self.hi);
        let lo = vsubq_s64(self.lo, top);
        let hi = vaddq_s64(vandq_s64(self.hi, mask), top);
        Self {
            lo: vandq_s64(lo, mask),
            hi: vsraq_n_s64::<32>(hi, lo),
        }
    }
    /// Add a biased key and return a `u64` representative. The limbs must be
    /// below `2^55` in magnitude.
    #[inline]
    #[target_feature(enable = "neon")]
    fn merge(self, k: &[i64; 2]) -> [u64; 2] {
        let lo = vreinterpretq_u64_s64(vaddq_s64(self.lo, vdupq_n_s64(k[0])));
        let hi = vreinterpretq_u64_s64(vaddq_s64(self.hi, vdupq_n_s64(k[1])));
        let top = vshrq_n_u64::<32>(hi);
        let base = vsubq_u64(vaddq_u64(lo, vandq_u64(hi, vdupq_n_u64(!LOW))), top);
        let sum = vaddq_u64(base, vshlq_n_u64::<32>(hi));
        let r = vsraq_n_u64::<32>(sum, vcgtq_u64(base, sum));
        [vgetq_lane_u64::<0>(r), vgetq_lane_u64::<1>(r)]
    }
    /// Two 128-bit products times `2^-64`, using `2^-32 = 1 - 2^32`.
    #[inline]
    #[target_feature(enable = "neon")]
    #[allow(clippy::cast_possible_truncation, reason = "split into words")]
    fn product(p: [u128; 2]) -> Self {
        let l = Self::split(pair(p[0] as u64, p[1] as u64));
        let h = Self::split(pair((p[0] >> 64) as u64, (p[1] >> 64) as u64));
        Self {
            lo: vaddq_s64(h.lo, l.hi),
            hi: vsubq_s64(vsubq_s64(h.hi, l.lo), l.hi),
        }
    }
}

/// Seventh powers of one lane of all states, times `fix` unless it is one.
/// Each step runs across all eight values before the next one starts, so the
/// long multiplication chains do not fill the scheduler.
#[inline]
#[target_feature(enable = "neon")]
fn sbox<const FIX: bool>(s: &mut [State; 4], i: usize, k: &[i64; 2], fix: u64) {
    let q = MODULUS;
    let x: [[u64; 2]; 4] = core::array::from_fn(|p| s[p][i].merge(k));
    let x2 = x.map(|v| v.map(|x| mont(x, x, q)));
    let x3: [[u64; 2]; 4] =
        core::array::from_fn(|p| core::array::from_fn(|l| mont(x2[p][l], x[p][l], q)));
    let x4 = x2.map(|v| v.map(|x| mont(x, x, q)));
    for (p, v) in s.iter_mut().enumerate() {
        v[i] = Lane::product(core::array::from_fn(|l| {
            if FIX {
                u128::from(mont(x4[p][l], x3[p][l], q)) * u128::from(fix)
            } else {
                u128::from(x4[p][l]) * u128::from(x3[p][l])
            }
        }));
    }
}

type State = [Lane; 16];

#[inline]
#[target_feature(enable = "neon")]
fn external(s: &State) -> State {
    let mut b = *s;
    for v in b.as_chunks_mut::<4>().0 {
        let [a, b, c, d] = *v;
        let ab = a.add(b);
        let cd = c.add(d);
        let sum = ab.add(cd);
        let (l, r) = (sum.add(b), sum.add(d));
        *v = [
            l.add(ab),
            l.add(c.shl::<1>()),
            r.add(cd),
            r.add(a.shl::<1>()),
        ];
    }
    let t: [Lane; 4] = core::array::from_fn(|j| b[j].add(b[4 + j]).add(b[8 + j].add(b[12 + j])));
    core::array::from_fn(|i| b[i].add(t[i % 4]))
}

/// 32 times the internal layer. Limbs grow by a factor of at most 640.
#[inline]
#[target_feature(enable = "neon")]
fn internal(x: &mut State) {
    // Lane zero arrives last.
    let mut s = x[1];
    for &v in &x[2..] {
        s = s.add(v);
    }
    let s = s.add(x[0]);
    let t = s.shl::<5>();
    let last = x[15];
    let swapped = Lane {
        lo: vaddq_s64(last.lo, last.hi),
        hi: vsubq_s64(vdupq_n_s64(0), last.lo),
    };
    let triple = |v: Lane| v.add(v.shl::<1>());
    *x = [
        t.sub(x[0].shl::<6>()),
        s.add(x[1]).shl::<5>(),
        t.add(x[2].shl::<6>()),
        t.add(x[3].shl::<4>()),
        s.add(triple(x[4])).shl::<5>(),
        t.add(x[5].shl::<7>()),
        t.sub(x[6].shl::<4>()),
        s.sub(triple(x[7])).shl::<5>(),
        t.sub(x[8].shl::<7>()),
        t.add(x[9].shl::<2>()),
        t.add(x[10].shl::<1>()),
        t.add(x[11]),
        t.sub(x[12].shl::<2>()),
        t.sub(x[13].shl::<1>()),
        t.sub(x[14]),
        s.add(swapped).shl::<5>(),
    ];
}

#[inline]
#[target_feature(enable = "neon")]
fn full(s: &mut [State; 4], keys: &[[i64; 2]; 16]) {
    for (i, k) in keys.iter().enumerate() {
        sbox::<false>(s, i, k, 1);
    }
    for v in s {
        *v = external(v);
    }
}

/// The partial rounds, leaving the state scaled by `2^SCALE`.
#[inline]
#[target_feature(enable = "neon")]
fn partial(s: &mut [State; 4], keys: &Keys) {
    for (t, (k, fix)) in keys.inner.iter().enumerate() {
        sbox::<true>(s, 0, k, *fix);
        for v in s.iter_mut() {
            internal(v);
            if t % 3 == 1 && t + 2 < PARTIAL {
                *v = v.map(|x| x.carry());
            }
        }
    }
}

/// Permute eight states and return the four lanes from `FIRST` on.
#[target_feature(enable = "neon")]
pub(super) fn permute<const FIRST: usize>(input: &[[u64; 8]; 16], keys: &Keys) -> [[u64; 8]; 4] {
    const { assert!(FIRST <= 12, "four lanes must follow FIRST") };
    let mut s: [State; 4] = core::array::from_fn(|p| {
        external(&core::array::from_fn(|i| {
            Lane::split(pair(input[i][2 * p], input[i][2 * p + 1]))
        }))
    });
    for k in &keys.full[..4] {
        full(&mut s, k);
    }
    partial(&mut s, keys);
    for k in &keys.full[4..] {
        full(&mut s, k);
    }
    let mut out = [[0; 8]; 4];
    for (p, v) in s.iter().enumerate() {
        for (row, x) in out.iter_mut().zip(&v[FIRST..]) {
            let x = x.merge(&PLAIN).map(|x| {
                let x = mont(x, UNSCALE, MODULUS);
                if x < MODULUS { x } else { x - MODULUS }
            });
            row[2 * p..2 * p + 2].copy_from_slice(&x);
        }
    }
    out
}
