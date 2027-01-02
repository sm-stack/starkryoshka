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
    /// Four independent DIF butterflies from the same stage.
    #[inline]
    fn dif4(lo: &mut [Self; 4], hi: &mut [Self; 4], tw: [Fp; 4]) {
        scalar_dif4(lo, hi, tw);
    }
}

#[inline]
fn scalar_dif4<T: Coefficient>(lo: &mut [T; 4], hi: &mut [T; 4], tw: [Fp; 4]) {
    for k in 0..4 {
        let diff = lo[k] - hi[k];
        lo[k] += hi[k];
        hi[k] = diff * tw[k];
    }
}

impl Coefficient for Fp {
    #[cfg(feature = "prover")]
    #[inline]
    fn dif4(lo: &mut [Self; 4], hi: &mut [Self; 4], tw: [Fp; 4]) {
        if crate::packed::ENABLED {
            crate::packed::butterfly::<false>(lo, hi, tw);
        } else {
            scalar_dif4(lo, hi, tw);
        }
    }
}

impl Coefficient for crate::Ef {
    #[cfg(feature = "prover")]
    #[inline]
    fn dif4(lo: &mut [Self; 4], hi: &mut [Self; 4], tw: [Fp; 4]) {
        if crate::packed::ENABLED {
            crate::packed::dif_ext(lo, hi, tw);
        } else {
            scalar_dif4(lo, hi, tw);
        }
    }
}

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

/// Precomputed twiddle tables for repeated forward DIF transforms of one size.
#[cfg(feature = "alloc")]
pub struct DifPlan {
    log_n: u32,
    // Stage `half` (for half = n/2, n/4, ..., 1) occupies `twiddles[half..2*half]`.
    twiddles: alloc::vec::Vec<Fp>,
}

#[cfg(feature = "alloc")]
impl DifPlan {
    /// Precompute forward two-adic twiddles for length `2^log_n`.
    ///
    /// # Errors
    /// Returns [`FieldError::InvalidDomainSize`] for invalid sizes or
    /// [`FieldError::AllocationFailed`] if allocation fails.
    pub fn new(log_n: u32) -> Result<Self, FieldError> {
        if log_n > TWO_ADICITY {
            return Err(FieldError::InvalidDomainSize);
        }
        let n = 1usize
            .checked_shl(log_n)
            .ok_or(FieldError::InvalidDomainSize)?;
        let mut twiddles = alloc::vec::Vec::new();
        twiddles
            .try_reserve_exact(n)
            .map_err(|_| FieldError::AllocationFailed)?;
        twiddles.resize(n, Fp::ONE);
        if n >= 2 {
            let root = Fp::two_adic_root_of_unity(log_n)?;
            let top = n / 2;
            let mut acc = Fp::ONE;
            for slot in &mut twiddles[top..n] {
                *slot = acc;
                acc *= root;
            }
            let mut half = top / 2;
            while half >= 1 {
                for j in 0..half {
                    twiddles[half + j] = twiddles[2 * half + 2 * j];
                }
                half /= 2;
            }
        }
        Ok(Self { log_n, twiddles })
    }

    #[inline]
    fn butterfly_stage<T: Coefficient>(values: &mut [T], tw: &[Fp], width: usize) {
        let half = width / 2;
        debug_assert!(half >= 4);
        for block in values.chunks_exact_mut(width) {
            let (lo, hi) = block.split_at_mut(half);
            for ((lo4, hi4), tw4) in lo
                .as_chunks_mut::<4>()
                .0
                .iter_mut()
                .zip(hi.as_chunks_mut::<4>().0.iter_mut())
                .zip(tw.as_chunks::<4>().0.iter())
            {
                T::dif4(lo4, hi4, *tw4);
            }
        }
    }

    /// Forward DIF transform leaving outputs in bit-reversed order.
    ///
    /// # Errors
    /// Returns [`FieldError::InvalidDomainSize`] if `values.len() != 2^log_n`.
    pub fn transform_bit_reversed<T: Coefficient>(
        &self,
        values: &mut [T],
    ) -> Result<(), FieldError> {
        const L1_BLOCK: usize = 4096;
        let n = 1usize << self.log_n;
        if values.len() != n {
            return Err(FieldError::InvalidDomainSize);
        }
        if self.log_n == 0 {
            return Ok(());
        }
        if n == 2 {
            let diff = values[0] - values[1];
            values[0] += values[1];
            values[1] = diff;
            return Ok(());
        }
        let mut width = n;
        let l2_block = if T::DEGREE == 1 { 1 << 16 } else { 1 << 14 };
        while width > l2_block {
            let half = width / 2;
            Self::butterfly_stage(values, &self.twiddles[half..2 * half], width);
            width = half;
        }
        let block_len = width.min(L1_BLOCK);
        for tile in values.chunks_exact_mut(width) {
            let mut size = width;
            while size > L1_BLOCK {
                Self::butterfly_stage(tile, &self.twiddles[size / 2..size], size);
                size /= 2;
            }
            for chunk in tile.chunks_exact_mut(block_len) {
                let mut w = block_len;
                while w > 4 {
                    let half = w / 2;
                    Self::butterfly_stage(chunk, &self.twiddles[half..2 * half], w);
                    w = half;
                }
                // Fuse the width-four and width-two stages. Only the odd
                // difference needs a twiddle, for both base and cubic values.
                let root = self.twiddles[3];
                for quad in chunk.as_chunks_mut::<4>().0 {
                    let even = quad[0] - quad[2];
                    let mut odd = quad[1] - quad[3];
                    odd *= root;
                    quad[0] += quad[2];
                    quad[1] += quad[3];
                    let diff = quad[0] - quad[1];
                    quad[0] += quad[1];
                    quad[1] = diff;
                    quad[2] = even;
                    quad[2] += odd;
                    quad[3] = even - odd;
                }
            }
        }
        Ok(())
    }

    /// Scale by powers of `shift`, then apply the forward DIF transform
    /// without the final bit-reversal permutation.
    ///
    /// # Errors
    /// Returns [`FieldError::InvalidDomainSize`] if `values.len() != 2^log_n`.
    pub fn coset_transform_bit_reversed<T: Coefficient>(
        &self,
        values: &mut [T],
        shift: Fp,
    ) -> Result<(), FieldError> {
        if values.len() != 1usize << self.log_n {
            return Err(FieldError::InvalidDomainSize);
        }
        let mut powers = [Fp::ONE; 8];
        for k in 1..8 {
            powers[k] = powers[k - 1] * shift;
        }
        let step = powers[7] * shift;
        for chunk in values.chunks_mut(8) {
            for (v, p) in chunk.iter_mut().zip(&mut powers) {
                *v *= *p;
                *p *= step;
            }
        }
        self.transform_bit_reversed(values)
    }

    /// Copy `src` into `dst` scaled by powers of `shift`, then apply the
    /// forward DIF transform without the final bit-reversal permutation.
    ///
    /// # Errors
    /// Returns [`FieldError::InvalidDomainSize`] for mismatched lengths.
    pub fn coset_scale_and_transform_bit_reversed<T: Coefficient>(
        &self,
        src: &[T],
        dst: &mut [T],
        shift: Fp,
    ) -> Result<(), FieldError> {
        let n = 1usize << self.log_n;
        if src.len() != n || dst.len() != n {
            return Err(FieldError::InvalidDomainSize);
        }
        if shift == Fp::ONE {
            dst.copy_from_slice(src);
        } else if n >= 8 {
            let mut p = [Fp::ONE; 8];
            for k in 1..8 {
                p[k] = p[k - 1] * shift;
            }
            let step = p[7] * shift;
            for (d, s) in dst
                .as_chunks_mut::<8>()
                .0
                .iter_mut()
                .zip(src.as_chunks::<8>().0)
            {
                for k in 0..8 {
                    d[k] = s[k] * p[k];
                    p[k] *= step;
                }
            }
        } else {
            let mut power = Fp::ONE;
            for (d, &s) in dst.iter_mut().zip(src) {
                *d = s * power;
                power *= shift;
            }
        }
        self.transform_bit_reversed(dst)
    }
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
