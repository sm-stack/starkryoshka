use super::{Ef, Fp, MODULUS};
use core::ops::{Add, AddAssign, Mul, MulAssign, Neg, Sub, SubAssign};

// 2^64 = epsilon and 2^96 = -1 in Fp.
const EPSILON: u64 = 0xffff_ffff;
impl Fp {
    /// Reduce a machine word.
    #[must_use]
    pub const fn from_u64(x: u64) -> Self {
        Self(if x >= MODULUS { x - MODULUS } else { x })
    }
    /// Canonical unsigned representative.
    #[must_use]
    pub const fn as_u64(self) -> u64 {
        self.0
    }
    /// Reduce a double-width product without division.
    #[must_use]
    #[allow(
        clippy::cast_possible_truncation,
        reason = "Extract the low word of the product"
    )]
    pub fn from_u128(x: u128) -> Self {
        let hi = (x >> 64) as u64;
        let (lo, borrow) = (x as u64).overflowing_sub(hi >> 32);
        let adjusted = lo - u64::from(borrow) * EPSILON;
        Self::from_u64(adjusted) + Self((hi & EPSILON) * EPSILON)
    }
}
impl Add for Fp {
    type Output = Self;
    fn add(self, r: Self) -> Self {
        let (x, carry) = self.0.overflowing_add(r.0);
        if carry {
            Self(x + EPSILON)
        } else {
            Self::from_u64(x)
        }
    }
}
impl Sub for Fp {
    type Output = Self;
    fn sub(self, r: Self) -> Self {
        let (x, borrow) = self.0.overflowing_sub(r.0);
        Self(x - u64::from(borrow) * EPSILON)
    }
}
impl Mul for Fp {
    type Output = Self;
    fn mul(self, r: Self) -> Self {
        Self::from_u128(u128::from(self.0) * u128::from(r.0))
    }
}
impl Add for Ef {
    type Output = Self;
    fn add(self, r: Self) -> Self {
        Self(core::array::from_fn(|i| self.0[i] + r.0[i]))
    }
}
impl Sub for Ef {
    type Output = Self;
    fn sub(self, r: Self) -> Self {
        Self(core::array::from_fn(|i| self.0[i] - r.0[i]))
    }
}
impl Mul for Ef {
    type Output = Self;
    #[allow(
        clippy::many_single_char_names,
        reason = "Standard cubic coefficient notation"
    )]
    fn mul(self, r: Self) -> Self {
        let [a, b, c] = self.0;
        let [d, e, f] = r.0;
        let (ad, be, cf) = (a * d, b * e, c * f);
        let t1 = (a + b) * (d + e) - ad - be;
        let t2 = (a + c) * (d + f) - ad - cf + be;
        let t3 = (b + c) * (e + f) - be - cf;
        Self([ad + t3, t1 + t3 + cf, t2 + cf])
    }
}
impl From<Fp> for Ef {
    fn from(x: Fp) -> Self {
        Self::from_base(x)
    }
}
impl Add<Fp> for Ef {
    type Output = Self;
    fn add(mut self, r: Fp) -> Self {
        self.0[0] += r;
        self
    }
}
impl Sub<Fp> for Ef {
    type Output = Self;
    fn sub(mut self, r: Fp) -> Self {
        self.0[0] -= r;
        self
    }
}
impl Mul<Fp> for Ef {
    type Output = Self;
    fn mul(self, r: Fp) -> Self {
        Self(self.0.map(|x| x * r))
    }
}
macro_rules! assign {
    ($t:ty,$r:ty) => {
        impl AddAssign<$r> for $t {
            fn add_assign(&mut self, r: $r) {
                *self = *self + r;
            }
        }
        impl SubAssign<$r> for $t {
            fn sub_assign(&mut self, r: $r) {
                *self = *self - r;
            }
        }
        impl MulAssign<$r> for $t {
            fn mul_assign(&mut self, r: $r) {
                *self = *self * r;
            }
        }
    };
}
assign!(Fp, Fp);
assign!(Ef, Ef);
assign!(Ef, Fp);
impl Neg for Fp {
    type Output = Self;
    fn neg(self) -> Self {
        Self::ZERO - self
    }
}
impl Neg for Ef {
    type Output = Self;
    fn neg(self) -> Self {
        Self::ZERO - self
    }
}
