//! Products in GF(2^64)[Y] / (Y^3 + Y + 1) that stay in vector registers.
//! GF(2^64) is taken modulo X^64 + X^4 + X^3 + X + 1.
use crate::has_products;

// Four primitives per target: build a vector from two words, add, and
// multiply both low or both high words without carries.
#[cfg(target_arch = "aarch64")]
mod arch {
    use std::arch::aarch64::*;
    pub type V = uint64x2_t;
    #[inline]
    pub fn pair(a: u64, b: u64) -> V {
        // SAFETY: NEON is part of the AArch64 baseline.
        unsafe { vcombine_u64(vcreate_u64(a), vcreate_u64(b)) }
    }
    #[inline]
    pub fn load(a: &[u64; 3]) -> [V; 2] {
        // SAFETY: as above. The first load covers two of the three words.
        unsafe {
            [
                vld1q_u64(a.as_ptr()),
                vcombine_u64(vcreate_u64(a[2]), vcreate_u64(0)),
            ]
        }
    }
    #[inline]
    pub fn words(v: V) -> [u64; 2] {
        // SAFETY: as above.
        unsafe { [vgetq_lane_u64::<0>(v), vgetq_lane_u64::<1>(v)] }
    }
    #[inline]
    pub fn xor(a: V, b: V) -> V {
        // SAFETY: as above.
        unsafe { veorq_u64(a, b) }
    }
    /// The words of `a` exchanged.
    #[inline]
    pub fn swap(a: V) -> V {
        // SAFETY: as above.
        unsafe { vextq_u64::<1>(a, a) }
    }
    #[inline]
    #[target_feature(enable = "aes")]
    pub fn low(a: V, b: V) -> V {
        vreinterpretq_u64_p128(vmull_p64(vgetq_lane_u64::<0>(a), vgetq_lane_u64::<0>(b)))
    }
    #[inline]
    #[target_feature(enable = "aes")]
    pub fn high(a: V, b: V) -> V {
        vreinterpretq_u64_p128(vmull_high_p64(
            vreinterpretq_p64_u64(a),
            vreinterpretq_p64_u64(b),
        ))
    }
}
#[cfg(target_arch = "x86_64")]
mod arch {
    use std::arch::x86_64::*;
    pub type V = __m128i;
    #[inline]
    pub fn pair(a: u64, b: u64) -> V {
        // SAFETY: SSE2 is part of the x86-64 baseline.
        unsafe { _mm_set_epi64x(b as i64, a as i64) }
    }
    #[inline]
    pub fn load(a: &[u64; 3]) -> [V; 2] {
        // SAFETY: as above. The first load covers two of the three words.
        unsafe {
            [
                _mm_loadu_si128(a.as_ptr().cast()),
                _mm_loadl_epi64(a[2..].as_ptr().cast()),
            ]
        }
    }
    #[inline]
    pub fn words(v: V) -> [u64; 2] {
        // SAFETY: as above.
        unsafe {
            [
                _mm_cvtsi128_si64(v) as u64,
                _mm_cvtsi128_si64(_mm_unpackhi_epi64(v, v)) as u64,
            ]
        }
    }
    #[inline]
    pub fn xor(a: V, b: V) -> V {
        // SAFETY: as above.
        unsafe { _mm_xor_si128(a, b) }
    }
    /// The words of `a` exchanged.
    #[inline]
    pub fn swap(a: V) -> V {
        // SAFETY: as above.
        unsafe { _mm_shuffle_epi32::<0x4e>(a) }
    }
    #[inline]
    #[target_feature(enable = "pclmulqdq")]
    pub fn low(a: V, b: V) -> V {
        _mm_clmulepi64_si128::<0x00>(a, b)
    }
    #[inline]
    #[target_feature(enable = "pclmulqdq")]
    pub fn high(a: V, b: V) -> V {
        _mm_clmulepi64_si128::<0x11>(a, b)
    }
}
#[cfg(not(any(target_arch = "aarch64", target_arch = "x86_64")))]
mod arch {
    pub type V = [u64; 2];
    #[inline]
    pub fn pair(a: u64, b: u64) -> V {
        [a, b]
    }
    #[inline]
    pub fn load(a: &[u64; 3]) -> [V; 2] {
        [[a[0], a[1]], [a[2], 0]]
    }
    #[inline]
    pub fn words(v: V) -> [u64; 2] {
        v
    }
    #[inline]
    pub fn xor(a: V, b: V) -> V {
        [a[0] ^ b[0], a[1] ^ b[1]]
    }
    #[inline]
    pub fn swap(a: V) -> V {
        [a[1], a[0]]
    }
    // Only called when `has_products` holds, which is never.
    pub unsafe fn low(a: V, b: V) -> V {
        super::soft(a[0], b[0])
    }
    pub unsafe fn high(a: V, b: V) -> V {
        super::soft(a[1], b[1])
    }
}
use arch::{V, pair, swap, words, xor};

/// Carry-less product by integer multiplication on bits spaced four apart.
#[cold]
fn soft(a: u64, b: u64) -> V {
    let half = |a: u64, b: u64| {
        let part = |x: u64, i: u32| x & (0x1111_1111_1111_1111 << i);
        (0..4).fold(0, |sum, k| {
            let z = (0..4).fold(0, |z, i| {
                z ^ part(a, i).wrapping_mul(part(b, (4 + k - i) % 4))
            });
            sum | part(z, k)
        })
    };
    let high = half(a.reverse_bits(), b.reverse_bits()).reverse_bits() >> 1;
    pair(half(a, b), high)
}

#[inline]
fn low(a: V, b: V) -> V {
    if has_products() {
        // SAFETY: carry-less multiplication was detected.
        unsafe { arch::low(a, b) }
    } else {
        soft(words(a)[0], words(b)[0])
    }
}
#[inline]
fn high(a: V, b: V) -> V {
    if has_products() {
        // SAFETY: carry-less multiplication was detected.
        unsafe { arch::high(a, b) }
    } else {
        soft(words(a)[1], words(b)[1])
    }
}

/// An extension element in vector registers. Sums of table entries stay
/// there until the next product.
#[derive(Clone, Copy)]
pub struct Packed([V; 2]);

impl Default for Packed {
    #[inline]
    fn default() -> Self {
        Self([pair(0, 0); 2])
    }
}

impl Packed {
    /// Load one element.
    #[inline]
    #[must_use]
    pub fn new(a: &[u64; 3]) -> Self {
        Self(arch::load(a))
    }

    /// Store one element.
    #[inline]
    #[must_use]
    pub fn limbs(self) -> [u64; 3] {
        let ([a, b], [c, _]) = (words(self.0[0]), words(self.0[1]));
        [a, b, c]
    }
}

impl core::ops::BitXorAssign for Packed {
    #[inline]
    fn bitxor_assign(&mut self, other: Self) {
        self.0 = [xor(self.0[0], other.0[0]), xor(self.0[1], other.0[1])];
    }
}

/// A sum of products before reduction modulo the degree-64 polynomial.
#[derive(Clone, Copy)]
pub struct Wide([V; 3]);

impl Default for Wide {
    #[inline]
    fn default() -> Self {
        Self([pair(0, 0); 3])
    }
}

impl Wide {
    /// The product of two extension elements.
    #[inline]
    #[must_use]
    pub fn product(a: [u64; 3], b: [u64; 3]) -> Self {
        let (z, w) = (pair(a[2], a[2]), pair(b[2], b[2]));
        Self::karatsuba(pair(a[0], a[1]), z, pair(b[0], b[1]), w)
    }

    /// The product of two packed elements.
    #[inline]
    #[must_use]
    pub fn packed(Packed([x, z]): Packed, Packed([y, w]): Packed) -> Self {
        Self::karatsuba(x, xor(z, swap(z)), y, xor(w, swap(w)))
    }

    // The upper coefficients come duplicated.
    #[inline]
    fn karatsuba(x: V, z: V, y: V, w: V) -> Self {
        // Six products, then Y^3 = Y + 1.
        let (xz, yw) = (xor(x, z), xor(y, w));
        let p = low(x, y);
        let q = high(x, y);
        let r = low(z, w);
        let s = low(xor(x, swap(x)), xor(y, swap(y)));
        let t = low(xz, yw);
        let pu = xor(p, high(xz, yw));
        Self([xor(pu, xor(q, r)), xor(pu, s), xor(t, xor(p, q))])
    }

    /// The square of an extension element.
    #[inline]
    #[must_use]
    pub fn square(a: [u64; 3]) -> Self {
        // Y^4 = Y^2 + Y.
        let x = pair(a[0], a[1]);
        let z = pair(a[2], a[2]);
        let (p, q, r) = (low(x, x), high(x, x), low(z, z));
        Self([p, r, xor(q, r)])
    }

    /// The product of an extension element and a base element.
    #[inline]
    #[must_use]
    pub fn scaled(a: [u64; 3], k: u64) -> Self {
        let (x, k) = (pair(a[0], a[1]), pair(k, k));
        Self([low(x, k), high(x, k), low(pair(a[2], a[2]), k)])
    }

    /// Reduce to one word per coefficient.
    #[inline]
    #[must_use]
    pub fn reduce(self) -> [u64; 3] {
        // The high word wraps by 0x1b. Its own overflow of four bits wraps
        // once more.
        let k = pair(0x1b, 0x1b);
        let [a, b, c] = self.0.map(|v| {
            let once = high(v, k);
            words(xor(xor(v, once), high(once, k)))[0]
        });
        [a, b, c]
    }
}

impl core::ops::BitXor for Wide {
    type Output = Self;
    #[inline]
    fn bitxor(self, other: Self) -> Self {
        let ([a, b, c], [x, y, z]) = (self.0, other.0);
        Self([xor(a, x), xor(b, y), xor(c, z)])
    }
}
impl core::ops::BitXorAssign for Wide {
    #[inline]
    fn bitxor_assign(&mut self, other: Self) {
        *self = *self ^ other;
    }
}

#[test]
fn cubic_products_match_shift_and_xor() {
    fn base(a: u64, b: u64) -> u64 {
        let (mut a, mut out) = (a, 0);
        for bit in 0..64 {
            out ^= a & 0u64.wrapping_sub(b >> bit & 1);
            a = (a << 1) ^ ((a >> 63) * 0x1b);
        }
        out
    }
    fn reference(a: [u64; 3], b: [u64; 3]) -> [u64; 3] {
        let mut c = [0; 5];
        for i in 0..3 {
            for j in 0..3 {
                c[i + j] ^= base(a[i], b[j]);
            }
        }
        [c[0] ^ c[3], c[1] ^ c[3] ^ c[4], c[2] ^ c[4]]
    }
    #[cfg(all(target_arch = "x86_64", target_feature = "pclmulqdq"))]
    assert!(has_products(), "PCLMULQDQ build took the scalar fallback");
    let mut state = 0x91b4_fd31_5fac_0913u64;
    let mut next = || {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        match state % 7 {
            0 => 0,
            1 => u64::MAX,
            2 => 1 << 63,
            _ => state,
        }
    };
    let mut sum = Wide::default();
    let mut expected = [0; 3];
    for _ in 0..512 {
        let [a, b]: [[u64; 3]; 2] = core::array::from_fn(|_| core::array::from_fn(|_| next()));
        let product = reference(a, b);
        assert_eq!(Wide::product(a, b).reduce(), product);
        let [mut x, y] = [&a, &b].map(Packed::new);
        assert_eq!(Wide::packed(x, y).reduce(), product);
        x ^= y;
        assert_eq!(x.limbs(), core::array::from_fn(|i| a[i] ^ b[i]));
        assert_eq!(Wide::square(a).reduce(), reference(a, a));
        assert_eq!(Wide::scaled(a, b[0]).reduce(), reference(a, [b[0], 0, 0]));
        assert_eq!(
            words(soft(a[0], b[0])),
            words(low(pair(a[0], 0), pair(b[0], 0)))
        );
        sum ^= Wide::product(a, b);
        expected = core::array::from_fn(|i| expected[i] ^ product[i]);
        assert_eq!(sum.reduce(), expected);
    }
}
