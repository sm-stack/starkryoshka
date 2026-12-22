//! Allocation-free radix-2 transforms, in natural order at both boundaries.

use crate::{FieldError, Fp, TWO_ADICITY};

fn log_size(len: usize) -> Result<u32, FieldError> {
    if !len.is_power_of_two() || len.trailing_zeros() > TWO_ADICITY {
        return Err(FieldError::InvalidDomainSize);
    }
    Ok(len.trailing_zeros())
}

/// Coefficients supporting base-field twiddles.
pub trait Coefficient:
    crate::Element
    + Default
    + core::ops::AddAssign
    + core::ops::Sub<Output = Self>
    + core::ops::Mul<Fp, Output = Self>
    + core::ops::MulAssign<Fp>
{
}
impl Coefficient for Fp {}
impl Coefficient for crate::Ef {}

/// Gentleman–Sande decimation in frequency. Each stage squares the root
/// to halve its order. The final permutation restores increasing exponents.
fn transform<T: Coefficient>(values: &mut [T], log_n: u32, mut root: Fp) {
    if log_n == 0 {
        return;
    }
    let mut width = values.len();
    while width > 1 {
        for block in values.chunks_exact_mut(width) {
            let (lo, hi) = block.split_at_mut(width / 2);
            let mut pairs = lo.iter_mut().zip(hi);
            // The first twiddle is always one, including the entire last stage.
            if let Some((a, b)) = pairs.next() {
                let diff = *a - *b;
                *a += *b;
                *b = diff;
            }
            let mut twiddle = root;
            for (a, b) in pairs {
                let diff = *a - *b;
                *a += *b;
                *b = diff * twiddle;
                twiddle *= root;
            }
        }
        width /= 2;
        root = root.square();
    }
    for i in 0..values.len() {
        let j = i.reverse_bits() >> (usize::BITS - log_n);
        if i < j {
            values.swap(i, j);
        }
    }
}

/// Base or extension shift for an evaluation coset.
pub trait CosetShift: crate::Element + From<Fp> + core::ops::MulAssign + PartialEq {
    /// Return the reciprocal, rejecting zero.
    fn reciprocal(self) -> Option<Self>;
}
impl CosetShift for Fp {
    fn reciprocal(self) -> Option<Self> {
        self.inv()
    }
}
impl CosetShift for crate::Ef {
    fn reciprocal(self) -> Option<Self> {
        self.inv()
    }
}

fn scale_powers<S: CosetShift, T: core::ops::MulAssign<S>>(
    values: &mut [T],
    mut power: S,
    base: S,
) {
    for value in values {
        *value *= power;
        power *= base;
    }
}

fn inverse_size(log_n: u32) -> Fp {
    Fp::HALF.pow_u64(u64::from(log_n))
}

/// Evaluate low-degree-first coefficients at consecutive powers of the
/// canonical root of unity, starting at one.
///
/// # Errors
/// Returns [`FieldError::InvalidDomainSize`] for an empty or non-power-of-two slice.
pub fn ntt_in_place<T: Coefficient>(values: &mut [T]) -> Result<(), FieldError> {
    let log_n = log_size(values.len())?;
    transform(values, log_n, Fp::two_adic_root_of_unity(log_n)?);
    Ok(())
}

/// Interpolate subgroup evaluations into low-degree-first coefficients.
///
/// # Errors
/// Returns [`FieldError::InvalidDomainSize`] for an empty or non-power-of-two slice.
pub fn intt_in_place<T: Coefficient>(values: &mut [T]) -> Result<(), FieldError> {
    let log_n = log_size(values.len())?;
    let inverse = inverse_size(log_n);
    transform(values, log_n, Fp::inv_two_adic_root_of_unity(log_n)?);
    for value in values {
        *value *= inverse;
    }
    Ok(())
}

/// Evaluate the polynomial at `shift * root^i` in increasing index order.
///
/// # Errors
/// Returns [`FieldError::InvalidDomainSize`] for invalid lengths or
/// [`FieldError::ZeroCosetShift`] for a zero shift.
pub fn coset_ntt_in_place<S: CosetShift, T: Coefficient + core::ops::MulAssign<S>>(
    values: &mut [T],
    shift: S,
) -> Result<(), FieldError> {
    let log_n = log_size(values.len())?;
    if shift == S::from(Fp::ZERO) {
        return Err(FieldError::ZeroCosetShift);
    }
    let root = Fp::two_adic_root_of_unity(log_n)?;
    scale_powers(values, S::from(Fp::ONE), shift);
    transform(values, log_n, root);
    Ok(())
}

/// Interpolate coset evaluations into low-degree-first coefficients.
///
/// # Errors
/// Returns [`FieldError::InvalidDomainSize`] for invalid lengths or
/// [`FieldError::ZeroCosetShift`] for a zero shift.
pub fn coset_intt_in_place<S: CosetShift, T: Coefficient + core::ops::MulAssign<S>>(
    values: &mut [T],
    shift: S,
) -> Result<(), FieldError> {
    let log_n = log_size(values.len())?;
    let inverse = shift.reciprocal().ok_or(FieldError::ZeroCosetShift)?;
    transform(values, log_n, Fp::inv_two_adic_root_of_unity(log_n)?);
    // Normalize and undo the shift in a single pass.
    scale_powers(values, S::from(inverse_size(log_n)), inverse);
    Ok(())
}

/// Interpolate evaluations on H and evaluate on a shifted domain enlarged
/// by a factor of 2^`log_blowup`. The input is left unchanged.
///
/// # Errors
/// Returns [`FieldError::InvalidDomainSize`] for invalid or overflowing sizes,
/// [`FieldError::ZeroCosetShift`] for zero shift or [`FieldError::AllocationFailed`]
/// if the output cannot be reserved.
#[cfg(feature = "alloc")]
pub fn coset_lde<S: CosetShift, T: Coefficient + core::ops::MulAssign<S>>(
    values: &[T],
    log_blowup: u32,
    shift: S,
) -> Result<alloc::vec::Vec<T>, FieldError> {
    let log_n = log_size(values.len())?;
    let log_size = log_n
        .checked_add(log_blowup)
        .filter(|&log| log <= TWO_ADICITY)
        .ok_or(FieldError::InvalidDomainSize)?;
    let size = 1usize
        .checked_shl(log_size)
        .ok_or(FieldError::InvalidDomainSize)?;
    if shift == S::from(Fp::ZERO) {
        return Err(FieldError::ZeroCosetShift);
    }
    let mut output = alloc::vec::Vec::new();
    output
        .try_reserve_exact(size)
        .map_err(|_| FieldError::AllocationFailed)?;
    output.resize(size, T::default());
    let coefficients = &mut output[..values.len()];
    coefficients.copy_from_slice(values);
    intt_in_place(coefficients)?;
    coset_ntt_in_place(&mut output, shift)?;
    Ok(output)
}
