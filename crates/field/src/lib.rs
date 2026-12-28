//! Canonical Goldilocks arithmetic and its cubic extension.
#![no_std]
#[cfg(any(feature = "alloc", test))]
extern crate alloc;
#[cfg(test)]
extern crate std;

mod arithmetic;
mod encoding;
pub mod ntt;
#[cfg(feature = "prover")]
pub mod packed;
/// Plonky3 Goldilocks parameters.
pub mod poseidon2_keys;
#[cfg(test)]
mod tests;
use core::fmt;
pub use ntt::*;

/// First invalid big-endian base word.
pub const MODULUS_BE_BYTES: [u8; 8] = MODULUS.to_be_bytes();
/// Prime characteristic.
pub const MODULUS: u64 = 0xffff_ffff_0000_0001;
/// Bytes per canonical base element.
pub const BASE_BYTES: usize = 8;
/// Bytes per canonical extension element.
pub const EXT_BYTES: usize = 24;
/// Maximum radix-two domain logarithm.
pub const TWO_ADICITY: u32 = 32;
/// Poseidon2 power map.
pub const POSEIDON2_SBOX_EXP: u64 = 7;
/// Failure of a field operation or transform.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum FieldError {
    /// The domain is empty, too large or not a power of two.
    InvalidDomainSize,
    /// A multiplicative coset requires a nonzero shift.
    ZeroCosetShift,
    /// Batch inversion encountered a zero element.
    ZeroInverse,
    /// Batch inversion needs one scratch element per input.
    ScratchLengthMismatch,
    /// An allocating helper could not reserve its output or scratch space.
    #[cfg(feature = "alloc")]
    AllocationFailed,
}

impl fmt::Display for FieldError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::InvalidDomainSize => "invalid power-of-two domain size",
            Self::ZeroCosetShift => "coset shift is zero",
            Self::ZeroInverse => "cannot invert zero",
            Self::ScratchLengthMismatch => "scratch length differs from input length",
            #[cfg(feature = "alloc")]
            Self::AllocationFailed => "field buffer allocation failed",
        })
    }
}

impl core::error::Error for FieldError {}
/// Canonical residue strictly less than the modulus.
#[derive(Default, Copy, Clone, PartialEq, Eq, Debug, Hash)]
#[repr(transparent)]
pub struct Fp(u64);

/// Coefficients in ascending order modulo u³ − u − 1.
#[derive(Default, Copy, Clone, PartialEq, Eq, Debug, Hash)]
#[repr(transparent)]
pub struct Ef(pub [Fp; 3]);

impl Fp {
    /// Two.
    pub const TWO: Self = Self(2);
    /// Additive inverse of one.
    pub const MINUS_ONE: Self = Self(MODULUS - 1);
    /// Inverse of two.
    pub const HALF: Self = Self(MODULUS / 2 + 1);
    /// Multiplicative generator.
    pub const PRIMITIVE_ROOT: Self = Self(7);
    /// Outside every supported two-adic subgroup.
    pub const COSET_SHIFT: Self = Self::PRIMITIVE_ROOT;
    /// Canonical root of order 2^k.
    /// # Errors
    /// Rejects k above 32.
    pub fn two_adic_root_of_unity(k: u32) -> Result<Self, FieldError> {
        if k > TWO_ADICITY {
            return Err(FieldError::InvalidDomainSize);
        }
        Ok(Self::PRIMITIVE_ROOT.pow((MODULUS - 1) >> k))
    }
    /// Inverse root of order 2^k.
    /// # Errors
    /// Rejects k above 32.
    pub fn inv_two_adic_root_of_unity(k: u32) -> Result<Self, FieldError> {
        if k > TWO_ADICITY {
            return Err(FieldError::InvalidDomainSize);
        }
        Ok(Self::PRIMITIVE_ROOT.pow(MODULUS - 1 - ((MODULUS - 1) >> k)))
    }
    /// Multiplicative inverse for nonzero inputs.
    #[must_use]
    pub fn inv(self) -> Option<Self> {
        (self != Self::ZERO).then(|| self.pow(MODULUS - 2))
    }
}

impl Ef {
    /// Two.
    pub const TWO: Self = Self::from_base(Fp::TWO);
    /// Negative one.
    pub const MINUS_ONE: Self = Self::from_base(Fp::MINUS_ONE);
    /// Inverse of two.
    pub const HALF: Self = Self::from_base(Fp::HALF);
    /// Embedded base generator.
    pub const BASE_GENERATOR: Self = Self::from_base(Fp::PRIMITIVE_ROOT);
    /// Embed an integer.
    #[must_use]
    pub const fn from_u64(x: u64) -> Self {
        Self::from_base(Fp::from_u64(x))
    }

    /// Embed a constant.
    #[must_use]
    pub const fn from_base(x: Fp) -> Self {
        Self([x, Fp::ZERO, Fp::ZERO])
    }
    /// Invert via the adjugate of multiplication and one base inversion.
    #[must_use]
    #[allow(
        clippy::many_single_char_names,
        reason = "Standard cubic coefficient notation"
    )]
    pub fn inv(self) -> Option<Self> {
        let [a, b, c] = self.0;
        let d = a + c;
        let x = d.square() - b * (b + c);
        let y = c * (b + c) - b * d;
        let z = b.square() - c * d;
        let norm = a * x + c * y + b * z;
        Some(Self([x, y, z]) * norm.inv()?)
    }
}
macro_rules! common {
    ($t:ty,$zero:expr,$one:expr) => {
        impl core::iter::Sum for $t {
            fn sum<I: Iterator<Item = Self>>(i: I) -> Self {
                i.fold(Self::ZERO, core::ops::Add::add)
            }
        }
        impl core::iter::Product for $t {
            fn product<I: Iterator<Item = Self>>(i: I) -> Self {
                i.fold(Self::ONE, core::ops::Mul::mul)
            }
        }
        impl $t {
            /// Double this element.
            #[inline]
            #[must_use]
            pub fn double(self) -> Self {
                self + self
            }

            /// Additive identity.
            pub const ZERO: Self = $zero;
            /// Multiplicative identity.
            pub const ONE: Self = $one;
            /// Square this element.
            #[inline]
            #[must_use]
            pub fn square(self) -> Self {
                self * self
            }
            /// Raise to a public exponent.
            #[must_use]
            pub fn pow(self, mut n: u64) -> Self {
                let mut result = Self::ONE;
                let mut base = self;
                while n != 0 {
                    if n & 1 == 1 {
                        result *= base;
                    }
                    base = base.square();
                    n >>= 1;
                }
                result
            }
            /// Raise to a public u64 exponent.
            #[must_use]
            pub fn pow_u64(self, n: u64) -> Self {
                self.pow(n)
            }
            /// Invert a batch with one inversion and caller-provided prefix storage.
            /// An empty batch succeeds. On error, the input values are unchanged.
            ///
            /// # Errors
            /// Returns [`FieldError::ScratchLengthMismatch`] for unequal lengths or
            /// [`FieldError::ZeroInverse`] if any element is zero.
            pub fn batch_inv_in_place(
                values: &mut [Self],
                scratch: &mut [Self],
            ) -> Result<(), FieldError> {
                if values.len() != scratch.len() {
                    return Err(FieldError::ScratchLengthMismatch);
                }
                let Some((first, tail)) = values.split_first_mut() else {
                    return Ok(());
                };
                let mut product = *first;
                for (&value, prefix) in tail.iter().zip(scratch.iter_mut()) {
                    *prefix = product;
                    product *= value;
                }
                let mut inverse = product.inv().ok_or(FieldError::ZeroInverse)?;
                for (value, &prefix) in tail.iter_mut().zip(scratch.iter()).rev() {
                    let original = *value;
                    *value = inverse * prefix;
                    inverse *= original;
                }
                *first = inverse;
                Ok(())
            }

            /// Invert a batch without modifying the original slice.
            ///
            /// # Errors
            /// Returns [`FieldError::ZeroInverse`] for a zero element or
            /// [`FieldError::AllocationFailed`] if buffer reservation fails.
            #[cfg(feature = "alloc")]
            pub fn batch_inv(values: &[Self]) -> Result<alloc::vec::Vec<Self>, FieldError> {
                let mut result = Self::buffer(values.len())?;
                result.copy_from_slice(values);
                let mut scratch = Self::buffer(values.len())?;
                Self::batch_inv_in_place(&mut result, &mut scratch)?;
                Ok(result)
            }

            #[cfg(feature = "alloc")]
            fn buffer(len: usize) -> Result<alloc::vec::Vec<Self>, FieldError> {
                let mut buffer = alloc::vec::Vec::new();
                buffer
                    .try_reserve_exact(len)
                    .map_err(|_| FieldError::AllocationFailed)?;
                buffer.resize(len, Self::ZERO);
                Ok(buffer)
            }
        }
    };
}
common!(Fp, Self(0), Self(1));
common!(Ef, Self([Fp::ZERO; 3]), Self::from_base(Fp::ONE));
pub use encoding::Element;
