//! Operations used by the native and recorded v5g reductions.
use crate::{E, Error, circuit::PUBLIC_WORDS};
use std::ops::{Add, Mul};

/// A field element or a recording of the same arithmetic operations.
pub trait Scalar: Copy + Add<Output = Self> + Mul<Output = Self> {
    fn constant(value: E) -> Self;
    /// `self^(2^64)`.
    #[must_use]
    fn frobenius(self) -> Self;
    /// A recorder answers yes, and records that the verifier requires it.
    fn is_nonzero(self) -> bool;
}

impl Scalar for E {
    fn constant(value: E) -> Self {
        value
    }

    fn frobenius(self) -> Self {
        (0..64).fold(self, |x, _| x.square())
    }

    fn is_nonzero(self) -> bool {
        #[cfg(feature = "witness")]
        {
            starkryoshka_leanpcs::witness::checked_nonzero(self)
        }
        #[cfg(not(feature = "witness"))]
        {
            self != E::ZERO
        }
    }
}

/// Where the verifier reads the statement and the proof, and draws its challenges.
pub trait Channel<S> {
    /// The statement's five `K`-words ([`crate::statement::Statement::words`]): the message's.
    fn statement(&mut self) -> [S; PUBLIC_WORDS];
    /// A commitment's root, as the two scalars it rides the proof as.
    fn next_root(&mut self) -> Result<[S; 2], Error>;
    fn next(&mut self) -> Result<S, Error>;
    fn sample(&mut self) -> S;
    /// Draw t and r in the final chain step.
    fn sample_pair(&mut self) -> [S; 2];
    /// Nothing is left unread.
    fn finish(&mut self) -> Result<(), Error>;
}

/// `x^-1` for a nonzero `x`, by its norm to `GF(2^64)`: `m = x^(2^64) x^(2^128)` makes `x m` the norm, whose
/// inverse is its power `2^64 - 2`, reached through the powers `2^k - 1`.
pub(crate) fn inverse<S: Scalar>(x: S) -> S {
    let m = x.frobenius() * x.frobenius().frobenius();
    let norm = x * m;
    let (mut ones, mut k) = (norm, 1);
    for bit in (0..5).rev() {
        let mut shifted = ones;
        for _ in 0..k {
            shifted = shifted * shifted;
        }
        (ones, k) = (shifted * ones, 2 * k);
        if (63 >> bit) & 1 == 1 {
            (ones, k) = (ones * ones * norm, k + 1);
        }
    }
    debug_assert_eq!(k, 63);
    m * (ones * ones)
}

/// The two coordinates of the extension over the base field, and the scale of their weights `(1, Y, Y^2, Y^3)`.
pub fn extension() -> ([E; 2], E) {
    let (y, y2) = (E::new(0, 1, 0), E::new(0, 1, 0) * E::new(0, 1, 0));
    let (d0, d1) = (E::ONE + y, E::ONE + y2);
    ([y * d0.inv(), y2 * d1.inv()], (d0 * d1).inv())
}
