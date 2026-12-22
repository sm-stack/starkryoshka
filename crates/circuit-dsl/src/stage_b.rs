//! Stage B's fixed arithmetic program over Goldilocks. Each row checks
//! `X^7 + A B = Y`. The four columns are linear maps of a single witness
//! with slot zero fixed to one. Extension elements are three base wires;
//! their products use five-point Toom-Cook interpolation. The prover applies
//! the transposed maps to the terminal equality vector, while the compiled
//! projection in wrapper-core evaluates the same maps forward.
#[cfg(feature = "prover")]
mod channel;
#[cfg(feature = "prover")]
mod engine;
#[cfg(feature = "prover")]
mod functional;
#[cfg(feature = "prover")]
mod inner;
#[cfg(feature = "prover")]
mod pcs;
#[cfg(feature = "prover")]
mod trace;
#[cfg(feature = "prover")]
pub use trace::{Trace, Wiring};

use starkryoshka_field::{Ef, Fp};
use starkryoshka_gkr::zerocheck::{Gates, ONE, POWER7, Term};
use starkryoshka_whir::WhirParams;

/// Logarithm of the committed witness and virtual row domains.
pub const LOG: u8 = 17;
/// Size of the single committed table.
pub const SIZE: usize = 1 << LOG;
/// Four terminal column evaluations.
pub const WIDTH: usize = 4;
/// Slots per block of the terminal tensor: nine folded coordinates.
pub const BLOCK: usize = 512;

static TERMS: [Term; 3] = [
    Term {
        gate: 0,
        left: 0,
        right: POWER7,
        coefficient: Ef::ONE,
    },
    Term {
        gate: 0,
        left: 1,
        right: 2,
        coefficient: Ef::ONE,
    },
    Term {
        gate: 0,
        left: 3,
        right: ONE,
        coefficient: Ef::MINUS_ONE,
    },
];

/// Row polynomial, with the equality weight supplied by Zerocheck.
#[must_use]
pub fn gates() -> Gates<'static> {
    Gates {
        width: 4,
        terms: &TERMS,
    }
}

/// Invalid proof, trace, dimensions or layout.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Invalid;
#[cfg(feature = "prover")]
type Result<T> = core::result::Result<T, Invalid>;

/// Public parameters supplied by the trusted wrapper policy.
#[derive(Clone, Copy)]
pub struct Program {
    /// Stage A schedule, including its privacy mode.
    pub params: WhirParams<'static>,
    /// Stage A test-only flag, bound into its statement.
    pub fast: bool,
    /// Program key followed by the output hash, as canonical words.
    pub public: [Fp; 8],
}

/// Fixed program dimensions.
#[derive(Default, Clone, Copy, Debug, PartialEq, Eq)]
pub struct Counts {
    /// Occupied witness slots, including the constant and row-only slots.
    pub cells: usize,
    /// Virtual rows, including assertions.
    pub rows: usize,
    /// Seventh-power cells.
    pub sboxes: usize,
    /// Products with a fresh output wire.
    pub products: usize,
    /// Boolean witnesses.
    pub bits: usize,
    /// Proof data and hints without a row of their own.
    pub inputs: usize,
    /// Width-sixteen permutations.
    pub permutations: usize,
    /// Allocated 512-slot blocks.
    pub blocks: usize,
}

#[cfg(all(test, feature = "prover"))]
mod tests;
