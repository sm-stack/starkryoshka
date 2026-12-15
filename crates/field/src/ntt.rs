//! Allocation-free radix-2 transforms, in natural order at both boundaries.

use crate::{FieldError, Fp, TWO_ADICITY};

fn log_size(len: usize) -> Result<u32, FieldError> {
    if !len.is_power_of_two() || len.trailing_zeros() > TWO_ADICITY {
        return Err(FieldError::InvalidDomainSize);
    }
    Ok(len.trailing_zeros())
}

/// Gentleman–Sande decimation in frequency. Each stage squares the root
/// to halve its order. The final permutation restores increasing exponents.
fn transform(values: &mut [Fp], log_n: u32, mut root: Fp) {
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

fn scale_powers(values: &mut [Fp], mut power: Fp, base: Fp) {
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
pub fn ntt_in_place(values: &mut [Fp]) -> Result<(), FieldError> {
    let log_n = log_size(values.len())?;
    transform(values, log_n, Fp::two_adic_root_of_unity(log_n)?);
    Ok(())
}

/// Interpolate subgroup evaluations into low-degree-first coefficients.
///
/// # Errors
/// Returns [`FieldError::InvalidDomainSize`] for an empty or non-power-of-two slice.
pub fn intt_in_place(values: &mut [Fp]) -> Result<(), FieldError> {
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
pub fn coset_ntt_in_place(values: &mut [Fp], shift: Fp) -> Result<(), FieldError> {
    let log_n = log_size(values.len())?;
    if shift == Fp::ZERO {
        return Err(FieldError::ZeroCosetShift);
    }
    let root = Fp::two_adic_root_of_unity(log_n)?;
    scale_powers(values, Fp::ONE, shift);
    transform(values, log_n, root);
    Ok(())
}

/// Interpolate coset evaluations into low-degree-first coefficients.
///
/// # Errors
/// Returns [`FieldError::InvalidDomainSize`] for invalid lengths or
/// [`FieldError::ZeroCosetShift`] for a zero shift.
pub fn coset_intt_in_place(values: &mut [Fp], shift: Fp) -> Result<(), FieldError> {
    let log_n = log_size(values.len())?;
    let inverse = shift.inv().ok_or(FieldError::ZeroCosetShift)?;
    transform(values, log_n, Fp::inv_two_adic_root_of_unity(log_n)?);
    // Normalize and undo the shift in a single pass.
    scale_powers(values, inverse_size(log_n), inverse);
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
pub fn coset_lde(
    values: &[Fp],
    log_blowup: u32,
    shift: Fp,
) -> Result<alloc::vec::Vec<Fp>, FieldError> {
    let log_n = log_size(values.len())?;
    let log_size = log_n
        .checked_add(log_blowup)
        .filter(|&log| log <= TWO_ADICITY)
        .ok_or(FieldError::InvalidDomainSize)?;
    let size = 1usize
        .checked_shl(log_size)
        .ok_or(FieldError::InvalidDomainSize)?;
    if shift == Fp::ZERO {
        return Err(FieldError::ZeroCosetShift);
    }
    let mut output = Fp::buffer(size)?;
    let coefficients = &mut output[..values.len()];
    coefficients.copy_from_slice(values);
    intt_in_place(coefficients)?;
    coset_ntt_in_place(&mut output, shift)?;
    Ok(output)
}
