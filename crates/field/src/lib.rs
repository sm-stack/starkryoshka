//! Arithmetic in the prime field of order 3 · 2^189 + 1.
//!
//! Elements are reduced Montgomery residues. Public encodings are canonical,
//! big endian on the wire and least-significant limb first in memory. The
//! arithmetic uses fixed limb schedules. Exponentiation takes public exponents.
#![cfg_attr(not(feature = "std"), no_std)]

#[cfg(any(feature = "alloc", test))]
extern crate alloc;

mod arithmetic;
mod encoding;
pub mod ntt;
/// Stage A parameter table.
pub mod poseidon2_keys;

use core::fmt;

#[cfg(feature = "alloc")]
pub use ntt::coset_lde;
pub use ntt::{coset_intt_in_place, coset_ntt_in_place, intt_in_place, ntt_in_place};

/// Size of one canonical field element on the wire.
pub const FIELD_BYTES: usize = 24;
/// Modulus p in little-endian limbs.
pub const MODULUS_LIMBS: [u64; 3] = [1, 0, 0x6000_0000_0000_0000];
/// Modulus p as a big-endian integer, the first invalid field encoding.
pub const MODULUS_BE_BYTES: [u8; FIELD_BYTES] = {
    let mut bytes = [0; FIELD_BYTES];
    bytes[0] = 0x60;
    bytes[FIELD_BYTES - 1] = 1;
    bytes
};
/// Highest supported log order of a power-of-two subgroup.
pub const TWO_ADICITY: u32 = 189;
/// Exponent for the Poseidon2 S-box permutation.
pub const POSEIDON2_SBOX_EXP: u64 = 5;
/// 2^192 mod p in little-endian limbs.
pub const R: [u64; 3] = [u64::MAX - 1, u64::MAX, 0x3fff_ffff_ffff_ffff];
/// 2^384 mod p in little-endian limbs.
pub const R2: [u64; 3] = [
    0x5555_5555_5555_555d,
    0x5555_5555_5555_5555,
    0x3555_5555_5555_5555,
];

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

/// A reduced element of the prime field `Proth191_3`.
#[derive(Clone, Copy, Default, Eq, PartialEq, Hash)]
#[must_use]
pub struct Proth191([u64; 3]);

/// Short name for the wrapper's base field.
pub type Fp = Proth191;

impl fmt::Debug for Proth191 {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let [lo, mid, hi] = self.to_canonical_limbs();
        write!(f, "Fp(0x{hi:016x}{mid:016x}{lo:016x})")
    }
}

impl Proth191 {
    // R mod p is even, so dividing its integer representative by two is exact.
    /// Inverse of two.
    pub const HALF: Self = Self([u64::MAX, u64::MAX, 0x1fff_ffff_ffff_ffff]);
    /// Additive identity.
    pub const ZERO: Self = Self([0; 3]);
    /// Multiplicative identity.
    pub const ONE: Self = Self(R);
    /// The residue of 2.
    pub const TWO: Self = Self([u64::MAX - 4, u64::MAX, 0x1fff_ffff_ffff_ffff]);
    /// Additive inverse of one.
    pub const MINUS_ONE: Self = Self([3, 0, 0x2000_0000_0000_0000]);
    /// The element 5 has exact order 2^189.
    pub const TWO_ADIC_GENERATOR: Self = Self([u64::MAX - 12, u64::MAX, 0x1fff_ffff_ffff_ffff]);
    /// The smallest generator of the entire multiplicative group is 10.
    pub const PRIMITIVE_ROOT: Self = Self([u64::MAX - 25, u64::MAX, 0x3fff_ffff_ffff_ffff]);
    /// Shift 2 lies outside every power-of-two subgroup.
    pub const COSET_SHIFT: Self = Self::TWO;

    /// Raise to a public 64-bit exponent. Zero to the zeroth power is one.
    pub fn pow_u64(&self, exponent: u64) -> Self {
        self.pow_limbs(&[exponent, 0, 0])
    }

    /// Raise to a public unsigned exponent in least-significant-first limbs.
    pub fn pow_limbs(&self, exponent: &[u64; 3]) -> Self {
        let mut result = Self::ONE;
        let mut started = false;
        for &limb in exponent.iter().rev() {
            let bits = if started {
                64
            } else if limb == 0 {
                continue;
            } else {
                // Account for the leading one without a square or multiply.
                started = true;
                result = *self;
                limb.ilog2()
            };
            for bit in (0..bits).rev() {
                result = result.square();
                if limb & (1 << bit) != 0 {
                    result *= *self;
                }
            }
        }
        result
    }

    fn square_n(mut self, n: u32) -> Self {
        for _ in 0..n {
            self = self.square();
        }
        self
    }

    /// Return the multiplicative inverse, or `None` for zero.
    ///
    /// For y = x³, form A(k) = y^(2^k − 1) by concatenating runs of
    /// one bits. Then A(189) · x² = x^(3 · 2^189 − 1) = x^(p − 2).
    /// The nonzero path takes 189 squares and 12 multiplications.
    #[must_use]
    pub fn inv(&self) -> Option<Self> {
        if *self == Self::ZERO {
            return None;
        }
        let x2 = self.square();
        let a1 = x2 * *self;
        let a2 = a1.square() * a1;
        let a3 = a2.square() * a1;
        let a6 = a3.square_n(3) * a3;
        let a7 = a6.square() * a1;
        let a14 = a7.square_n(7) * a7;
        let a28 = a14.square_n(14) * a14;
        let a56 = a28.square_n(28) * a28;
        let a63 = a56.square_n(7) * a7;
        let a126 = a63.square_n(63) * a63;
        let a189 = a126.square_n(63) * a63;
        Some(a189 * x2)
    }

    /// Invert a batch with one inversion and caller-provided prefix storage.
    /// An empty batch succeeds. On error, the input values are unchanged.
    ///
    /// # Errors
    /// Returns [`FieldError::ScratchLengthMismatch`] for unequal lengths or
    /// [`FieldError::ZeroInverse`] if any element is zero.
    pub fn batch_inv_in_place(values: &mut [Self], scratch: &mut [Self]) -> Result<(), FieldError> {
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

    /// Return the order-2^`log_n` root 5^(2^(189 − `log_n`)).
    ///
    /// # Errors
    /// Returns [`FieldError::InvalidDomainSize`] if `log_n` exceeds 189.
    pub fn two_adic_root_of_unity(log_n: u32) -> Result<Self, FieldError> {
        let steps = TWO_ADICITY
            .checked_sub(log_n)
            .ok_or(FieldError::InvalidDomainSize)?;
        Ok(Self::TWO_ADIC_GENERATOR.square_n(steps))
    }

    /// Return the inverse of [`Self::two_adic_root_of_unity`].
    ///
    /// # Errors
    /// Returns [`FieldError::InvalidDomainSize`] if `log_n` exceeds 189.
    pub fn inv_two_adic_root_of_unity(log_n: u32) -> Result<Self, FieldError> {
        // Start from R/5 mod p to avoid a separate field inversion.
        const INV_GENERATOR: Proth191 = Proth191([
            0x9999_9999_9999_999a,
            0x9999_9999_9999_9999,
            0x5999_9999_9999_9999,
        ]);
        let steps = TWO_ADICITY
            .checked_sub(log_n)
            .ok_or(FieldError::InvalidDomainSize)?;
        Ok(INV_GENERATOR.square_n(steps))
    }

    /// Compute 2^(2^steps). After 188 squarings the remaining order is
    /// three, so subsequent steps alternate between two elements.
    pub fn coset_shift_after_squarings(steps: u32) -> Self {
        let steps = if steps < 188 {
            steps
        } else {
            188 + (steps - 188) % 2
        };
        Self::COSET_SHIFT.square_n(steps)
    }
}

#[cfg(test)]
mod tests;
