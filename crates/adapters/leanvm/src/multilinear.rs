//! Multilinear, polynomial, and cube-stacking helpers mirroring `leanVM/crates/verifier/src/multilinear.rs`.

use alloc::vec;
use alloc::vec::Vec;

use crate::VerifierError;
use crate::field::E;

/// `eq(i, point)` for all `i < 2^point.len()`, LSB-first.
#[must_use]
pub fn eq_kernel(point: &[E]) -> Vec<E> {
    let mut out = vec![E::ZERO; 1usize << point.len()];
    out[0] = E::ONE;
    for (k, &r) in point.iter().enumerate() {
        let (low, high) = out[..2usize << k].split_at_mut(1usize << k);
        for (v, h) in low.iter_mut().zip(high) {
            *h = *v * r;
            *v += *h;
        }
    }
    out
}

/// Evaluate a multilinear table at an LSB-first `point`.
///
/// # Errors
/// Returns [`VerifierError::MultilinearSize`] if `mle.len() != 2^point.len()`.
pub fn multilinear_eval<T: Copy + Into<E>>(mle: &[T], point: &[E]) -> Result<E, VerifierError> {
    if point.len() >= usize::BITS as usize || mle.len() != 1usize << point.len() {
        return Err(VerifierError::MultilinearSize);
    }
    let mut cur: Vec<E> = mle.iter().map(|&value| value.into()).collect();
    for &r in point {
        let half = cur.len() / 2;
        for i in 0..half {
            cur[i] = cur[2 * i] + r * (cur[2 * i] + cur[2 * i + 1]);
        }
        cur.truncate(half);
    }
    Ok(cur[0])
}

/// Ceiling of `log2(value)`, with `log2_ceil(0) = 0`.
#[must_use]
pub const fn log2_ceil(value: u64) -> usize {
    (64 - value.saturating_sub(1).leading_zeros()) as usize
}

/// Exact `log2(value)` for a power of two.
///
/// # Errors
/// Returns [`VerifierError::NotPowerOfTwo`] if `value` is not a power of two.
pub const fn log2_strict(value: u64) -> Result<usize, VerifierError> {
    if !value.is_power_of_two() {
        return Err(VerifierError::NotPowerOfTwo);
    }
    Ok(value.trailing_zeros() as usize)
}

/// Equality polynomial `eq(left, right) = prod_i (1 + left_i + right_i)` in characteristic 2.
#[must_use]
pub fn eq_eval(left: &[E], right: &[E]) -> E {
    let mut result = E::ONE;
    for (&x, &y) in left.iter().zip(right) {
        result *= E::ONE + x + y;
    }
    result
}

/// Inner product `<left, right>` over `E`.
#[must_use]
pub fn dot(left: &[E], right: &[E]) -> E {
    let mut result = E::ZERO;
    for (&x, &y) in left.iter().zip(right) {
        result += x * y;
    }
    result
}

/// Multilinear extension of `[z >= n]` on `point` (`n <= 2^point.len()`).
#[must_use]
pub fn padding_weight(point: &[E], n: u64) -> E {
    let bit = |k: usize| E::new((n >> k) & 1, 0, 0);
    let low = point.iter().enumerate().fold(E::ONE, |pad, (k, &r)| {
        (E::ONE + bit(k)) * r + (E::ONE + bit(k) + r) * pad
    });
    (E::ONE + bit(point.len())) * low
}

/// Multilinear extension of `[1, g, g^2, ...]` at an LSB-first `point`.
#[must_use]
pub fn index_mle(point: &[E]) -> E {
    let mut result = E::ONE;
    let mut generator_power = E::GEN;
    for &challenge in point {
        result *= E::ONE + challenge * (E::ONE + generator_power);
        generator_power = generator_power.square();
    }
    result
}

/// Horner evaluation of `coefficients` (constant term first) at `point`.
#[must_use]
pub fn poly_eval(coefficients: &[E], point: E) -> E {
    coefficients
        .iter()
        .rev()
        .fold(E::ZERO, |acc, &c| acc * point + c)
}

/// Position of a sub-cube inside the stacked witness cube.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Placement {
    /// Log size of this block.
    pub variables: usize,
    /// Starting offset in the stacked cube (aligned to `2^variables`).
    pub index: u64,
}

impl Placement {
    /// Extend `point` with the fixed selector bits above `self.variables`.
    #[must_use]
    pub fn stack_point(&self, point: &[E], stack_log: usize) -> Vec<E> {
        let mut out = Vec::with_capacity(stack_log);
        out.extend_from_slice(point);
        out.extend(selector_point(
            self.index >> self.variables,
            stack_log - self.variables,
        ));
        out
    }

    /// Equality weight on the selector coordinates above `self.variables`.
    #[must_use]
    pub fn eq_above(&self, point: &[E]) -> E {
        let bits = selector_point(self.index >> self.variables, point.len() - self.variables);
        eq_eval(&bits, &point[self.variables..])
    }
}

/// Place power-of-two blocks largest first (ties by index) and return offsets and total `log2`.
#[must_use]
pub fn stack_offsets(sizes: &[usize]) -> (Vec<u64>, usize) {
    let mut order: Vec<usize> = (0..sizes.len()).collect();
    order.sort_by_key(|&index| (core::cmp::Reverse(sizes[index]), index));
    let mut offsets = vec![0u64; sizes.len()];
    let mut total = 0u64;
    for index in order {
        offsets[index] = total;
        total += 1u64 << sizes[index];
    }
    (offsets, log2_ceil(total))
}

fn selector_point(selector: u64, length: usize) -> Vec<E> {
    (0..length)
        .map(|bit| E::new((selector >> bit) & 1, 0, 0))
        .collect()
}
