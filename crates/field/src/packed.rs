//! Prover kernels for four independent Goldilocks lanes.
use super::{Ef, Fp};
use core::ops::{Add, Mul, Sub};
use wide::u64x4;

/// Enable packed prover kernels for NEON and AVX2 builds.
pub const ENABLED: bool = cfg!(any(
    all(target_arch = "aarch64", target_feature = "neon"),
    all(target_arch = "x86_64", target_feature = "avx2")
));

const MASK: u64x4 = u64x4::splat(0xffff_ffff);

/// Four canonical base elements in input order.
#[derive(Clone, Copy)]
pub struct Packed(u64x4);

// Adding 2^32 - 1 to the canonical right operand cannot overflow.
// A carry in the biased sum means we already subtracted p.
#[inline]
fn add(left: u64x4, right: u64x4) -> u64x4 {
    let sum = left + (right + MASK);
    sum - (sum.simd_ge(left) >> 32)
}

#[inline]
fn sub(left: u64x4, right: u64x4) -> u64x4 {
    (left - right) - (left.simd_lt(right) >> 32)
}

impl Packed {
    /// Pack four independent elements.
    #[inline]
    #[must_use]
    pub fn new(lanes: [Fp; 4]) -> Self {
        Self(u64x4::from_array(lanes.map(Fp::as_u64)))
    }

    /// Broadcast one element.
    #[inline]
    #[must_use]
    pub fn splat(x: Fp) -> Self {
        Self(u64x4::splat(x.as_u64()))
    }

    /// Return the four elements in lane order.
    #[inline]
    #[must_use]
    pub fn unpack(self) -> [Fp; 4] {
        self.0.to_array().map(Fp)
    }

    /// Accumulate both 32-bit limbs before reducing once.
    #[inline]
    #[must_use]
    pub fn sum16(values: &[Self; 16]) -> Self {
        let mut lo = u64x4::splat(0);
        let mut hi = u64x4::splat(0);
        for x in values {
            lo += x.0 & MASK;
            hi += x.0 >> 32;
        }
        Self(add(lo + ((hi >> 32) << 32) - (hi >> 32), hi << 32))
    }

    /// Divide by 2^K using the sparse Poseidon2 diagonal.
    #[inline]
    #[must_use]
    pub fn div_pow2<const K: u32>(self) -> Self {
        const {
            assert!(K >= 1 && K <= 32);
        }
        // 2^-K = -(2^32 - 1) * 2^(32-K) modulo p.
        let rem = (self.0 << (32 - K)) & MASK;
        let adjustment = (rem << 32) - rem;
        Self(sub(self.0 >> K, adjustment))
    }
}

impl Add for Packed {
    type Output = Self;
    #[inline]
    fn add(self, other: Self) -> Self {
        Self(add(self.0, other.0))
    }
}

impl Sub for Packed {
    type Output = Self;
    #[inline]
    fn sub(self, other: Self) -> Self {
        Self(sub(self.0, other.0))
    }
}

impl Mul for Packed {
    type Output = Self;
    #[inline]
    #[allow(
        clippy::cast_possible_truncation,
        reason = "split each product into low and high halves"
    )]
    fn mul(self, other: Self) -> Self {
        // AArch64 has a scalar MUL/UMULH pair but no packed 64-bit multiply.
        // Let the scalar units form full products while NEON reduces them.
        // B = 2^32, so p = B² - B + 1.
        let x = self.0.to_array();
        let y = other.0.to_array();
        let p: [u128; 4] = core::array::from_fn(|i| u128::from(x[i]) * u128::from(y[i]));
        let lo = u64x4::from_array(p.map(|x| x as u64));
        let hi = u64x4::from_array(p.map(|x| (x >> 64) as u64));
        // B³ = -1 and B² = B - 1. The left term is at most B²-1.
        // The right is at most (B-1)², so the sum is below 2p.
        let left = sub(lo, hi >> 32);
        // Low limb h times (B-1), biased by B-1, is h*B + (B-1-h).
        let biased: u64x4 = (hi << 32) | ((!hi) & MASK);
        let sum = left + biased;
        Self(sum - (sum.simd_ge(left) >> 32))
    }
}

/// Pack four cubic elements by coefficient.
#[inline]
fn pack(values: [Ef; 4]) -> [Packed; 3] {
    core::array::from_fn(|k| Packed::new(values.map(|v| v.0[k])))
}

#[inline]
fn unpack(values: [Packed; 3]) -> [Ef; 4] {
    let lanes = values.map(Packed::unpack);
    core::array::from_fn(|i| Ef(lanes.map(|v| v[i])))
}

/// Four independent extension-field interpolations at the same challenge.
#[inline]
#[must_use]
#[allow(
    clippy::many_single_char_names,
    reason = "coefficients of the two cubic operands"
)]
fn interpolate(left: [Ef; 4], right: [Ef; 4], coin: Ef) -> [Ef; 4] {
    let x = pack(left);
    let y = pack(right);
    let [a, b, c]: [Packed; 3] = core::array::from_fn(|i| y[i] - x[i]);
    let [d, e, f] = coin.0.map(Packed::splat);
    // Six products followed by reduction modulo u^3 - u - 1.
    let ad = a * d;
    let be = b * e;
    let cf = c * f;
    let cross = (b + c) * (e + f) - be;
    unpack([
        x[0] + ad + cross - cf,
        x[1] + (a + b) * (d + e) - ad - be + cross,
        x[2] + (a + c) * (d + f) - ad + be,
    ])
}

/// Add successive zerocheck differences to four openings at once.
///
/// # Panics
/// Panics if the row and its differences have different lengths.
#[inline]
pub fn advance(row: &mut [Ef], step: &[Ef]) {
    assert_eq!(row.len(), step.len());
    if !ENABLED {
        for (x, &d) in row.iter_mut().zip(step) {
            *x += d;
        }
        return;
    }
    let (dst, tail) = row.as_chunks_mut::<4>();
    let (src, rest) = step.as_chunks::<4>();
    for (x, &d) in dst.iter_mut().zip(src) {
        // Group adjacent limbs to avoid transposing both cubic inputs.
        let mut a = x.map(|v| v.0);
        let b = d.map(|v| v.0);
        for (lo, &hi) in a
            .as_flattened_mut()
            .as_chunks_mut::<4>()
            .0
            .iter_mut()
            .zip(b.as_flattened().as_chunks::<4>().0)
        {
            *lo = (Packed::new(*lo) + Packed::new(hi)).unpack();
        }
        *x = a.map(Ef);
    }
    for (x, &d) in tail.iter_mut().zip(rest) {
        *x += d;
    }
}

/// Four DIF butterflies with distinct twiddles.
#[inline]
pub(crate) fn dif_ext(lo: &mut [Ef; 4], hi: &mut [Ef; 4], tw: [Fp; 4]) {
    // Keep the limbs contiguous. Each twiddle spans three coefficients.
    let mut left = lo.map(|v| v.0);
    let mut right = hi.map(|v| v.0);
    let [a, b, c, d] = tw;
    let roots = [[a, a, a, b], [b, b, c, c], [c, d, d, d]];
    for ((lower, upper), w) in left
        .as_flattened_mut()
        .as_chunks_mut::<4>()
        .0
        .iter_mut()
        .zip(right.as_flattened_mut().as_chunks_mut::<4>().0)
        .zip(roots)
    {
        butterfly::<false>(lower, upper, w);
    }
    *lo = left.map(Ef);
    *hi = right.map(Ef);
}

/// Four independent base-field DIF or inverse DIT butterflies.
#[inline]
pub fn butterfly<const INVERSE: bool>(lo: &mut [Fp; 4], hi: &mut [Fp; 4], tw: [Fp; 4]) {
    let a = Packed::new(*lo);
    let b = Packed::new(*hi);
    // AArch64 DIF can leave the product in scalar registers all the
    // way to the store. Only the sum and difference need NEON.
    #[cfg(target_arch = "aarch64")]
    if !INVERSE {
        *lo = (a + b).unpack();
        let diff = (a - b).unpack();
        *hi = core::array::from_fn(|j| diff[j] * tw[j]);
        return;
    }
    let w = Packed::new(tw);
    let v = if INVERSE { b * w } else { b };
    *lo = (a + v).unpack();
    *hi = if INVERSE { a - v } else { (a - v) * w }.unpack();
}

/// Evaluate four adjacent multilinear pairs at the same coordinate.
#[inline]
#[must_use]
pub fn fold4(values: &[Ef; 8], coin: Ef) -> [Ef; 4] {
    interpolate(
        core::array::from_fn(|i| values[2 * i]),
        core::array::from_fn(|i| values[2 * i + 1]),
        coin,
    )
}

/// Fold adjacent pairs into the first half of a table.
/// The input may be any even length.
#[inline]
pub fn fold_in_place(table: &mut [Ef], coin: Ef) {
    let count = table.len() / 2;
    let mut pos = 0;
    if ENABLED {
        while pos + 4 <= count {
            let folded = fold4(&table.as_chunks::<8>().0[pos / 4], coin);
            table[pos..pos + 4].copy_from_slice(&folded);
            pos += 4;
        }
    }
    for j in pos..count {
        table[j] = table[2 * j] + coin * (table[2 * j + 1] - table[2 * j]);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    #[allow(clippy::many_single_char_names, reason = "field operands and twiddles")]
    fn paired_arithmetic() {
        let edges = [
            Fp::ZERO,
            Fp::ONE,
            Fp::MINUS_ONE,
            Fp::HALF,
            Fp::from_u64(1 << 32),
            Fp::from_u64(0xffff_ffff),
        ];
        let mut seed = 0x32f3_9a67_91ef_ba13u64;
        let mut random = || {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            Fp::from_u64(seed)
        };
        for i in 0..8192 {
            let left = [edges[i % edges.len()], random(), Fp::MINUS_ONE, random()];
            let right = [
                edges[i / edges.len() % edges.len()],
                random(),
                random(),
                Fp::ONE,
            ];
            let a = Packed::new(left);
            let b = Packed::new(right);
            assert_eq!(
                (a + b).unpack(),
                core::array::from_fn(|j| left[j] + right[j])
            );
            assert_eq!(
                (a - b).unpack(),
                core::array::from_fn(|j| left[j] - right[j])
            );
            assert_eq!(
                (a * b).unpack(),
                core::array::from_fn(|j| left[j] * right[j])
            );
            assert_eq!(a.div_pow2::<1>().unpack(), left.map(|x| x * Fp::HALF));
            assert_eq!(
                a.div_pow2::<32>().unpack(),
                left.map(|x| x * Fp::HALF.pow(32))
            );
            assert_eq!(
                Packed::sum16(&[a; 16]).unpack(),
                left.map(|v| v * Fp::from_u64(16))
            );
            let w = [random(), random(), Fp::ONE, Fp::MINUS_ONE];
            let (mut lo, mut hi) = (left, right);
            butterfly::<false>(&mut lo, &mut hi, w);
            assert_eq!(lo, core::array::from_fn(|j| left[j] + right[j]));
            assert_eq!(hi, core::array::from_fn(|j| (left[j] - right[j]) * w[j]));
            let (mut lo, mut hi) = (left, right);
            butterfly::<true>(&mut lo, &mut hi, w);
            assert_eq!(lo, core::array::from_fn(|j| left[j] + right[j] * w[j]));
            assert_eq!(hi, core::array::from_fn(|j| left[j] - right[j] * w[j]));

            let mut cubic = || Ef([random(), random(), random()]);
            let x = [Ef([left[0], right[0], w[0]]), cubic(), Ef::ZERO, Ef::ONE];
            let y = [cubic(), cubic(), Ef::MINUS_ONE, cubic()];
            let coin = cubic();
            let pairs = core::array::from_fn(|j| if j % 2 == 0 { x[j / 2] } else { y[j / 2] });
            assert_eq!(
                fold4(&pairs, coin),
                core::array::from_fn(|j| x[j] + (y[j] - x[j]) * coin)
            );
            let mut inputs = [pairs[0]; 10];
            inputs[..8].copy_from_slice(&pairs);
            inputs[9] = y[1];
            let expected: [Ef; 5] = core::array::from_fn(|j| {
                inputs[2 * j] + coin * (inputs[2 * j + 1] - inputs[2 * j])
            });
            fold_in_place(&mut inputs, coin);
            assert_eq!(inputs[..5], expected);
            let mut actual = [x[0], x[1], x[2], x[3], coin];
            let step = [y[0], y[1], y[2], y[3], coin];
            let expected = core::array::from_fn(|j| actual[j] + step[j]);
            advance(&mut actual, &step);
            assert_eq!(actual, expected);
            let (mut lo, mut hi) = (x, y);
            dif_ext(&mut lo, &mut hi, w);
            assert_eq!(lo, core::array::from_fn(|j| x[j] + y[j]));
            assert_eq!(hi, core::array::from_fn(|j| (x[j] - y[j]) * w[j]));
        }
    }
}
