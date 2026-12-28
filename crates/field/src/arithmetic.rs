use super::{Ef, Fp, MODULUS};
use core::ops::{Add, AddAssign, Mul, MulAssign, Neg, Sub, SubAssign};

// 2^64 = epsilon and 2^96 = -1 in Fp.
const EPSILON: u64 = 0xffff_ffff;
impl Fp {
    /// Reduce a machine word.
    #[inline]
    #[must_use]
    pub const fn from_u64(x: u64) -> Self {
        Self(if x >= MODULUS { x - MODULUS } else { x })
    }
    /// Canonical unsigned representative.
    #[inline]
    #[must_use]
    pub const fn as_u64(self) -> u64 {
        self.0
    }
    /// Reduce a double-width product without division.
    #[inline]
    #[must_use]
    #[allow(
        clippy::cast_possible_truncation,
        reason = "Extract the low word of the product"
    )]
    pub const fn from_u128(x: u128) -> Self {
        let lo = x as u64;
        let hi = (x >> 64) as u64;
        let (mut t0, borrow) = lo.overflowing_sub(hi >> 32);
        if borrow {
            t0 = t0.wrapping_sub(EPSILON);
        }
        let t1 = (hi & EPSILON) * EPSILON;
        let (mut res, carry) = t0.overflowing_add(t1);
        if carry {
            res = res.wrapping_add(EPSILON);
        }
        Self::from_u64(res)
    }
}
impl Add for Fp {
    type Output = Self;
    #[inline]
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
    #[inline]
    fn sub(self, r: Self) -> Self {
        let (x, borrow) = self.0.overflowing_sub(r.0);
        Self(x - u64::from(borrow) * EPSILON)
    }
}
impl Mul for Fp {
    type Output = Self;
    #[inline]
    fn mul(self, r: Self) -> Self {
        Self::from_u128(u128::from(self.0) * u128::from(r.0))
    }
}
impl Add for Ef {
    type Output = Self;
    #[inline]
    fn add(self, r: Self) -> Self {
        Self([self.0[0] + r.0[0], self.0[1] + r.0[1], self.0[2] + r.0[2]])
    }
}
impl Sub for Ef {
    type Output = Self;
    #[inline]
    fn sub(self, r: Self) -> Self {
        Self([self.0[0] - r.0[0], self.0[1] - r.0[1], self.0[2] - r.0[2]])
    }
}
impl Mul for Ef {
    type Output = Self;
    #[inline]
    #[allow(
        clippy::many_single_char_names,
        reason = "Standard cubic coefficient notation"
    )]
    fn mul(self, r: Self) -> Self {
        // Fold the high half of each product once using 2^64 = EPSILON.
        // Each representative is below 2^96. After u^3 = u + 1 the
        // largest coefficient has five terms, so a u128 suffices and
        // we need only three canonical reductions per cubic product.
        #[inline]
        fn product(x: Fp, y: Fp) -> u128 {
            let p = u128::from(x.0) * u128::from(y.0);
            (p & u128::from(u64::MAX)) + (p >> 64) * u128::from(EPSILON)
        }
        let [a, b, c] = self.0;
        let [d, e, f] = r.0;
        let cubic = product(b, f) + product(c, e);
        let quartic = product(c, f);
        Self([
            Fp::from_u128(product(a, d) + cubic),
            Fp::from_u128(product(a, e) + product(b, d) + cubic + quartic),
            Fp::from_u128(product(a, f) + product(b, e) + product(c, d) + quartic),
        ])
    }
}
impl From<Fp> for Ef {
    #[inline]
    fn from(x: Fp) -> Self {
        Self::from_base(x)
    }
}
impl Add<Fp> for Ef {
    type Output = Self;
    #[inline]
    fn add(mut self, r: Fp) -> Self {
        self.0[0] += r;
        self
    }
}
impl Sub<Fp> for Ef {
    type Output = Self;
    #[inline]
    fn sub(mut self, r: Fp) -> Self {
        self.0[0] -= r;
        self
    }
}
impl Mul<Fp> for Ef {
    type Output = Self;
    #[inline]
    fn mul(self, r: Fp) -> Self {
        Self([self.0[0] * r, self.0[1] * r, self.0[2] * r])
    }
}
macro_rules! assign {
    ($t:ty,$r:ty) => {
        impl AddAssign<$r> for $t {
            #[inline]
            fn add_assign(&mut self, r: $r) {
                *self = *self + r;
            }
        }
        impl SubAssign<$r> for $t {
            #[inline]
            fn sub_assign(&mut self, r: $r) {
                *self = *self - r;
            }
        }
        impl MulAssign<$r> for $t {
            #[inline]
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
    #[inline]
    fn neg(self) -> Self {
        Self::ZERO - self
    }
}
impl Neg for Ef {
    type Output = Self;
    #[inline]
    fn neg(self) -> Self {
        Self::ZERO - self
    }
}
