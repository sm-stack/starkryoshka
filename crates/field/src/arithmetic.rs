//! Radix 2^64 arithmetic. Limb arrays are always least significant first.

use crate::{MODULUS_LIMBS, Proth191};
use core::iter::{Product, Sum};
use core::ops::{Add, AddAssign, Mul, MulAssign, Neg, Sub, SubAssign};

#[cfg(feature = "metrics")]
std::thread_local! { static PRODUCTS: core::cell::Cell<u64> = const {core::cell::Cell::new(0)}; }

type Limbs = [u64; 3];

#[inline]
fn add([lhs0, lhs1, lhs2]: Limbs, [rhs0, rhs1, rhs2]: Limbs) -> Limbs {
    let (lo, carry) = lhs0.overflowing_add(rhs0);
    let (mid, carry) = lhs1.carrying_add(rhs1, carry);
    let (hi, _) = lhs2.carrying_add(rhs2, carry);
    [lo, mid, hi]
}

#[inline]
pub(super) fn subtract([lhs0, lhs1, lhs2]: Limbs, [rhs0, rhs1, rhs2]: Limbs) -> (Limbs, bool) {
    let (lo, borrow) = lhs0.overflowing_sub(rhs0);
    let (mid, borrow) = lhs1.borrowing_sub(rhs1, borrow);
    let (hi, borrow) = lhs2.borrowing_sub(rhs2, borrow);
    ([lo, mid, hi], borrow)
}

/// Requires x < 2p. Select the original value on underflow.
#[inline]
fn sub_if_ge_modulus(x: Limbs) -> Limbs {
    let (diff, borrow) = subtract(x, MODULUS_LIMBS);
    let mask = 0u64.wrapping_sub(u64::from(borrow));
    core::array::from_fn(|i| (x[i] & mask) | (diff[i] & !mask))
}

/// Cancel one low limb. The previous step's overflow belongs at this
/// window's fourth limb, so no carry chain across the untouched suffix is needed.
#[inline]
fn cancel([t0, t1, t2]: Limbs, t3: u64, overflow: bool) -> (Limbs, bool) {
    let q = t0.wrapping_neg();
    // q * (3 << 61) = (q << 61) + (q << 62) in two limbs.
    let (low, carry) = (q << 61).overflowing_add(q << 62);
    let high = (q >> 3) + (q >> 2) + u64::from(carry) + u64::from(overflow);
    // t0 + q is either zero or exactly 2^64. The middle modulus limb is zero.
    let (t1, carry) = t1.overflowing_add(u64::from(t0 != 0));
    let (t2, carry) = t2.carrying_add(low, carry);
    let (t3, carry) = t3.carrying_add(high, carry);
    ([t1, t2, t3], carry)
}

/// REDC for 0 <= t < pR. Since t + qp < 2pR < R^2 for q < R,
/// the last carry is zero and a single conditional subtraction suffices.
#[inline]
pub(super) fn reduce([t0, t1, t2, t3, t4, t5]: [u64; 6]) -> Limbs {
    let (t, carry) = cancel([t0, t1, t2], t3, false);
    let (t, carry) = cancel(t, t4, carry);
    let (t, _) = cancel(t, t5, carry);
    sub_if_ge_modulus(t)
}

/// Three rows of three widening products with fused accumulation.
#[inline]
pub(super) fn multiply([lhs0, lhs1, lhs2]: Limbs, [rhs0, rhs1, rhs2]: Limbs) -> Limbs {
    let (t0, carry) = lhs0.carrying_mul(rhs0, 0);
    let (t1, carry) = lhs0.carrying_mul(rhs1, carry);
    let (t2, t3) = lhs0.carrying_mul(rhs2, carry);

    let (t1, carry) = lhs1.carrying_mul(rhs0, t1);
    let (t2, carry) = lhs1.carrying_mul_add(rhs1, t2, carry);
    let (t3, t4) = lhs1.carrying_mul_add(rhs2, t3, carry);

    let (t2, carry) = lhs2.carrying_mul(rhs0, t2);
    let (t3, carry) = lhs2.carrying_mul_add(rhs1, t3, carry);
    let (t4, t5) = lhs2.carrying_mul_add(rhs2, t4, carry);
    reduce([t0, t1, t2, t3, t4, t5])
}

impl Proth191 {
    /// Thread-local product and square count, excluding encoding conversions.
    #[cfg(feature = "metrics")]
    #[must_use]
    pub fn products() -> u64 {
        PRODUCTS.get()
    }

    /// Double this element modulo p.
    #[inline]
    pub fn double(&self) -> Self {
        *self + *self
    }

    /// Square using three off-diagonal and three diagonal products.
    #[inline]
    pub fn square(&self) -> Self {
        #[cfg(feature = "metrics")]
        PRODUCTS.set(PRODUCTS.get().wrapping_add(1));
        let [a, b, c] = self.0;
        // First form ab + ac B + bc B², B = 2^64. The top bit of x4
        // is clear because c < 2^63. Double before adding the diagonal.
        let (x1, carry) = a.carrying_mul(b, 0);
        let (x2, carry) = a.carrying_mul(c, carry);
        let (x3, x4) = b.carrying_mul(c, carry);
        let (t0, t1) = a.carrying_mul(a, 0);
        let (t1, carry) = t1.overflowing_add(x1 << 1);
        let (t2, t3) = b.carrying_mul_add(b, (x2 << 1) | (x1 >> 63), u64::from(carry));
        let (t3, carry) = t3.overflowing_add((x3 << 1) | (x2 >> 63));
        let (t4, t5) = c.carrying_mul_add(c, (x4 << 1) | (x3 >> 63), u64::from(carry));
        Self(reduce([t0, t1, t2, t3, t4, t5]))
    }
}

impl Add for Proth191 {
    type Output = Self;
    #[inline]
    fn add(self, rhs: Self) -> Self {
        // The spare bit guarantees the sum fits in three limbs.
        Self(sub_if_ge_modulus(add(self.0, rhs.0)))
    }
}

impl Sub for Proth191 {
    type Output = Self;
    #[inline]
    fn sub(self, rhs: Self) -> Self {
        let (diff, borrow) = subtract(self.0, rhs.0);
        let mask = 0u64.wrapping_sub(u64::from(borrow));
        Self(add(diff, [mask & 1, 0, mask & MODULUS_LIMBS[2]]))
    }
}

impl Neg for Proth191 {
    type Output = Self;
    #[inline]
    fn neg(self) -> Self {
        Self::ZERO - self
    }
}

impl Mul for Proth191 {
    type Output = Self;
    #[inline]
    fn mul(self, rhs: Self) -> Self {
        #[cfg(feature = "metrics")]
        PRODUCTS.set(PRODUCTS.get().wrapping_add(1));
        Self(multiply(self.0, rhs.0))
    }
}

impl AddAssign for Proth191 {
    #[inline]
    fn add_assign(&mut self, rhs: Self) {
        *self = *self + rhs;
    }
}
impl SubAssign for Proth191 {
    #[inline]
    fn sub_assign(&mut self, rhs: Self) {
        *self = *self - rhs;
    }
}
impl MulAssign for Proth191 {
    #[inline]
    fn mul_assign(&mut self, rhs: Self) {
        *self = *self * rhs;
    }
}

impl Sum for Proth191 {
    fn sum<I: Iterator<Item = Self>>(iter: I) -> Self {
        iter.fold(Self::ZERO, Add::add)
    }
}
impl Product for Proth191 {
    fn product<I: Iterator<Item = Self>>(iter: I) -> Self {
        iter.fold(Self::ONE, Mul::mul)
    }
}
impl<'a> Sum<&'a Self> for Proth191 {
    fn sum<I: Iterator<Item = &'a Self>>(iter: I) -> Self {
        iter.copied().sum()
    }
}
impl<'a> Product<&'a Self> for Proth191 {
    fn product<I: Iterator<Item = &'a Self>>(iter: I) -> Self {
        iter.copied().product()
    }
}
