//! Fixed layout: 4,096 rows of 64 base columns, slot `row + 4096 col`.
//!
//! Permutation `p` occupies rows `3p..3p+3` with the columns of the frozen
//! Stage B. The RVM transcript comes first. The authentication chains follow:
//! every round-zero `aux` chain, every round-zero `main` chain, then every
//! round-one chain, each in query order. Blocks of three query rows end the
//! trace: round zero folds the `aux` and the `main` leaf and evaluates the
//! term, round one folds the low and the high half of its leaf. A last block
//! per round holds the work check on its term row.
pub use starkryoshka_circuit_dsl::stage_b::layout::{
    A, ACC, B, B0, B1, CARRY, F1, F2, F3, F4, F5, F6, F7, FA, FB, LEAF_CAP, NEXT, NODE, OUT,
    PARTIAL, POW, REM, S_IN, SHIFT,
};
use starkryoshka_field::Fp;

use crate::{N, Q};

/// Base columns.
pub const COLS: usize = 64;
/// Row variables.
pub const ROW_LOG: usize = 12;
/// Rows.
pub const ROWS: usize = 1 << ROW_LOG;
/// Variables of the committed table.
pub const LOG: usize = 18;
/// Slots of the committed table.
pub const SIZE: usize = 1 << LOG;
/// All openings: current row, next row and three rows ahead.
pub const OPENINGS: usize = COLS + NEXT.len() + SHIFT.len();

/// Slot of a cell.
#[must_use]
pub const fn slot(row: usize, col: usize) -> usize {
    row + ROWS * col
}

/// Fold row: leaf lanes, 32 base lanes or 16 extension elements.
pub const LEAF: usize = 0;
/// Fold row: inverse coset point and its four squarings.
pub const X: usize = 48;
/// Fold row: the coset point.
pub const XC: usize = 53;
/// Fold row: folded value, three lanes.
pub const VALUE: usize = 54;
/// Term row: coset point.
pub const XQ: usize = 0;
/// Term row: fourth power.
pub const X4: usize = 1;
/// Term row: sixteenth power.
pub const X16: usize = 2;
/// Term row: successive squares from `x^32`.
pub const Y: usize = 3;
/// Squares on a term row: `x^32` to `x^(2^18)`.
pub const NY: usize = 14;
/// Term row: base-four digits of the transcript lane, least significant first.
pub const DIGITS: usize = Y + NY;
/// Number of digits.
pub const NDIGITS: usize = 32;
/// Term row: inverse of the top word minus `2^32 - 1`.
pub const INV: usize = DIGITS + NDIGITS;
/// Term row: first partial product, three lanes.
pub const TA: usize = INV + 1;
/// Term row: second partial product.
pub const TB: usize = TA + 3;
/// Term row: product.
pub const TERM: usize = TB + 3;
/// Factors of the first partial product, per round.
pub const SPLIT: [usize; 2] = [7, 5];

/// Folding factor of both WHIR rounds.
pub const K: usize = 5;
/// Leaf width: base lanes in round zero, extension elements in round one.
pub const WIDTH: usize = 1 << K;
/// Leaf blocks of twelve lanes per chain, per round.
pub const LEAF_BLOCKS: [usize; 2] = [3, 8];
/// Logarithm of each evaluation domain.
pub const DOMAIN: [u32; 2] = [29, 27];
/// Four-way levels per round.
pub const LEVELS: [usize; 2] = [12, 11];
/// Proof-of-work bits per round.
pub const WORK: [usize; 2] = [22, 20];
/// Transcript permutations.
pub const NT: usize = 241;

/// Chain kinds: the two round-zero trees and the round-one tree.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Tree {
    /// Round zero, the `aux` table (the WHIR witness tree).
    Aux,
    /// Round zero, the `main` table (the WHIR setup tree).
    Main,
    /// Round one.
    One,
}

impl Tree {
    /// All kinds in chain order.
    pub const ALL: [Self; 3] = [Self::Aux, Self::Main, Self::One];
    /// WHIR round of the kind.
    #[must_use]
    pub const fn round(self) -> usize {
        match self {
            Self::Aux | Self::Main => 0,
            Self::One => 1,
        }
    }
    /// Index of the kind and of its root in [`crate::Publics::roots`] order
    /// (`main`, `aux`, round one).
    #[must_use]
    pub const fn root(self) -> usize {
        match self {
            Self::Main => 0,
            Self::Aux => 1,
            Self::One => 2,
        }
    }
    /// Permutations of one chain.
    #[must_use]
    #[expect(clippy::len_without_is_empty, reason = "a chain is never empty")]
    pub const fn len(self) -> usize {
        LEAF_BLOCKS[self.round()] + LEVELS[self.round()]
    }
    /// First permutation of chain `j`.
    #[must_use]
    pub const fn chain(self, j: usize) -> usize {
        let base = match self {
            Self::Aux => NT,
            Self::Main => NT + Q[0] * Self::Aux.len(),
            Self::One => NT + 2 * Q[0] * Self::Aux.len(),
        };
        base + j * self.len()
    }
}

/// All permutations.
pub const NP: usize = Tree::One.chain(Q[1]);
/// First query row.
pub const QUERY_START: usize = 3 * NP;
/// Occupied rows.
pub const USED: usize = QUERY_START + 3 * (Q[0] + 1 + Q[1] + 1);

/// First row of the query block `j` of round `r`. Block `Q[r]` is the work check.
#[must_use]
pub const fn block(r: usize, j: usize) -> usize {
    QUERY_START + 3 * (r * (Q[0] + 1) + j)
}

/// Generator of a round's evaluation domain.
#[must_use]
pub fn omega(r: usize) -> Fp {
    Fp::two_adic_root_of_unity(DOMAIN[r]).unwrap_or(Fp::ZERO)
}

/// Public selectors, each an arithmetic progression of rows.
pub mod sel {
    /// First permutation rows.
    pub const P0: usize = 0;
    /// Second permutation rows.
    pub const P1: usize = 1;
    /// Third permutation rows.
    pub const P2: usize = 2;
    /// Transcript third rows except the last.
    pub const T: usize = 3;
    /// Chain third rows except the last.
    pub const C: usize = 4;
    /// `aux` chain third rows.
    pub const CA: usize = 5;
    /// `main` chain third rows.
    pub const CM: usize = 6;
    /// Round-one chain third rows.
    pub const C1: usize = 7;
    /// Chain third rows whose next chain is a round-one chain.
    pub const N1: usize = 8;
    /// Round-zero `aux` fold rows.
    pub const FA: usize = 9;
    /// Round-zero `main` fold rows.
    pub const FM: usize = 10;
    /// Round-one low-half fold rows.
    pub const FL: usize = 11;
    /// Round-one high-half fold rows.
    pub const FH: usize = 12;
    /// Round-zero term rows, with the work check.
    pub const TQ0: usize = 13;
    /// Round-one term rows, with the work check.
    pub const TQ1: usize = 14;
    /// Count.
    pub const COUNT: usize = 15;
}

/// Arithmetic progression `(start, step, count)` of each selector.
#[must_use]
pub const fn selectors() -> [(usize, usize, usize); sel::COUNT] {
    let c1 = Tree::One.chain(0);
    let cm = Tree::Main.chain(0);
    let b0 = block(0, 0);
    let b1 = block(1, 0);
    [
        (0, 3, NP),
        (1, 3, NP),
        (2, 3, NP),
        (2, 3, NT - 1),
        (3 * NT + 2, 3, NP - NT - 1),
        (3 * NT + 2, 3, cm - NT),
        (3 * cm + 2, 3, c1 - cm),
        (3 * c1 + 2, 3, NP - c1),
        (3 * (c1 - 1) + 2, 3, NP - c1),
        (b0, 3, Q[0]),
        (b0 + 1, 3, Q[0]),
        (b1, 3, Q[1]),
        (b1 + 1, 3, Q[1]),
        (b0 + 2, 3, Q[0] + 1),
        (b1 + 2, 3, Q[1] + 1),
    ]
}

const _: () = assert!(USED <= ROWS && N == 19 && TERM + 3 <= COLS && VALUE + 3 <= COLS);
