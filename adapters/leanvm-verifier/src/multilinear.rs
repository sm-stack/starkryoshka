//! Multilinear and stacking helpers.

use crate::field::{E, Scaled};
use crate::{VerifierError, require};
use alloc::{vec, vec::Vec};

/// `eq(i, point)` for every index `i`, LSB-first, at one product per entry: `v * (1 + r) = v + v * r`.
pub fn eq_kernel(point: &[E]) -> Vec<E> {
    let mut out = vec![E::ZERO; 1 << point.len()];
    out[0] = E::ONE;
    for (k, &r) in point.iter().enumerate() {
        let (low, high) = out[..2 << k].split_at_mut(1 << k);
        let scale = Scaler::new(r, low.len());
        for (v, h) in low.iter_mut().zip(high) {
            *h = scale.mul(*v);
            *v += *h;
        }
    }
    out
}

/// Multiplication by `r`, through [`Scaled`] once it multiplies enough values to repay the table.
enum Scaler {
    Table(Scaled),
    Plain(E),
}

impl Scaler {
    fn new(r: E, uses: usize) -> Self {
        if uses >= 256 {
            Self::Table(Scaled::new(r))
        } else {
            Self::Plain(r)
        }
    }

    #[inline]
    fn mul(&self, value: E) -> E {
        match self {
            Self::Table(table) => table.mul(value),
            Self::Plain(r) => value * *r,
        }
    }
}

/// # Errors
/// Rejects incompatible input lengths.
pub fn multilinear_eval<T: Copy + Into<E>>(mle: &[T], point: &[E]) -> Result<E, VerifierError> {
    require(
        point.len() < 64 && mle.len() == 1 << point.len(),
        VerifierError::MultilinearSize,
    )?;
    let mut cur: Vec<E> = mle.iter().map(|&value| value.into()).collect();
    for &r in point {
        let scale = Scaler::new(r, cur.len() / 2);
        for i in 0..cur.len() / 2 {
            cur[i] = cur[2 * i] + scale.mul(cur[2 * i] + cur[2 * i + 1]);
        }
        cur.truncate(cur.len() / 2);
    }
    Ok(cur[0])
}

pub const fn log2_ceil(value: u64) -> usize {
    (64 - value.saturating_sub(1).leading_zeros()) as usize
}

/// `2^log`, an error if it does not fit a `u64`.
pub fn pow2(log: usize) -> Result<u64, VerifierError> {
    u32::try_from(log)
        .ok()
        .and_then(|log| 1u64.checked_shl(log))
        .ok_or(VerifierError::ArithmeticOverflow)
}

/// Bit `k` of `value`, zero past its 64 bits.
fn bit_of(value: u64, k: usize) -> u64 {
    u32::try_from(k)
        .ok()
        .and_then(|k| value.checked_shr(k))
        .map_or(0, |shifted| shifted & 1)
}

/// # Errors
/// Rejects incompatible input lengths.
pub fn eq_eval(left: &[E], right: &[E]) -> Result<E, VerifierError> {
    require(left.len() == right.len(), VerifierError::LengthMismatch)?;
    let mut result = E::ONE;
    for (&x, &y) in left.iter().zip(right) {
        result *= E::ONE + x + y;
    }
    Ok(result)
}

/// # Errors
/// Rejects incompatible input lengths.
pub fn dot(left: &[E], right: &[E]) -> Result<E, VerifierError> {
    require(left.len() == right.len(), VerifierError::LengthMismatch)?;
    let mut result = E::ZERO;
    for (&x, &y) in left.iter().zip(right) {
        result += x * y;
    }
    Ok(result)
}

/// `pad_n(point)`, the multilinear extension of `[z >= n]`, `n <= 2^len(point)` (lemma lem:suffix).
pub fn padding_weight(point: &[E], n: u64) -> E {
    let bit = |k: usize| E::new(bit_of(n, k), 0, 0);
    let low = point.iter().enumerate().fold(E::ONE, |pad, (k, &r)| {
        (E::ONE + bit(k)) * r + (E::ONE + bit(k) + r) * pad
    });
    (E::ONE + bit(point.len())) * low
}

/// MLE of `[1, g, g^2, ...]` at an LSB-first point.
pub fn index_mle(point: &[E]) -> E {
    let mut result = E::ONE;
    let mut generator_power = E::GEN;
    for &challenge in point {
        result *= E::ONE + challenge * (E::ONE + generator_power);
        generator_power = generator_power.square();
    }
    result
}

/// A polynomial at `point`, by Horner over its coefficients, constant first.
pub fn poly_eval(coefficients: &[E], point: E) -> E {
    coefficients.iter().rev().fold(E::ZERO, |acc, &c| acc * point + c)
}

/// Where something sits in the stacked cube: a claim's point fills the low `variables` coordinates, the bits of `index` fixing the rest.
#[derive(Clone, Copy, Debug)]
pub struct Placement {
    pub variables: usize,
    pub index: u64,
}

impl Placement {
    /// The index's bits above the window.
    fn selector(&self) -> u64 {
        u32::try_from(self.variables)
            .ok()
            .and_then(|variables| self.index.checked_shr(variables))
            .unwrap_or(0)
    }

    /// `point` in the window, then the index's bits up to `stack_log`.
    ///
    /// # Errors
    /// If the window is wider than the stack.
    pub fn stack_point(&self, point: &[E], stack_log: usize) -> Result<Vec<E>, VerifierError> {
        let length = stack_log
            .checked_sub(self.variables)
            .ok_or(VerifierError::ArithmeticOverflow)?;
        Ok([point, &selector_point(self.selector(), length)].concat())
    }

    /// eq weight of the coordinates above the window.
    ///
    /// # Errors
    /// If `point` is shorter than the window.
    pub fn eq_above(&self, point: &[E]) -> Result<E, VerifierError> {
        let above = point.get(self.variables..).ok_or(VerifierError::LengthMismatch)?;
        eq_eval(&selector_point(self.selector(), above.len()), above)
    }
}

/// Blocks of `2^size` laid end to end, largest first, ties by index: their offsets, and the total's `log2`, rounded up.
///
/// # Errors
/// If the blocks do not fit in `2^64` words.
pub fn stack_offsets(sizes: &[usize]) -> Result<(Vec<u64>, usize), VerifierError> {
    let mut order: Vec<(usize, usize)> = sizes.iter().copied().enumerate().collect();
    order.sort_by_key(|&(index, size)| (core::cmp::Reverse(size), index));
    let mut offsets = vec![0; sizes.len()];
    let mut total = 0u64;
    for (index, size) in order {
        let offset = offsets.get_mut(index).ok_or(VerifierError::ArithmeticOverflow)?;
        *offset = total;
        total = total
            .checked_add(pow2(size)?)
            .ok_or(VerifierError::ArithmeticOverflow)?;
    }
    Ok((offsets, log2_ceil(total)))
}

fn selector_point(selector: u64, length: usize) -> Vec<E> {
    (0..length).map(|bit| E::new(bit_of(selector, bit), 0, 0)).collect()
}
