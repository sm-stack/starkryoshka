//! Fixed layout: 4,096 rows of 64 base columns, slot `row + 4096 col`.
//!
//! Permutation `p` occupies rows `3p..3p+3` with the columns of the frozen
//! Stage B. The RVM transcript comes first. The authentication chains follow:
//! every round-zero chain, then every round-one chain, each in query order.
//! Blocks of three query rows end the trace: round zero folds its leaf on the
//! first row, round one the low and the high half of its leaf on the first
//! two; the third row evaluates the term. A last block per round holds the
//! work check on its term row.
//!
//! The lookup argument of the machine is verified here, not by the outer
//! verifier. Third rows of transcript permutations have twelve cells that
//! only chains use otherwise. During the argument they hold the running
//! claim, the coin of their own permutation and the coordinate of the round
//! that the next permutation absorbs. The second rows of the first
//! round-zero query blocks check the four-way additions, one layer each.
pub use starkryoshka_circuit_dsl::stage_b::layout::{
    A, ACC, B, B0, B1, CARRY, F1, F2, F3, F4, F5, F6, F7, FA, FB, LEAF_CAP, NEXT, NODE, OUT,
    PARTIAL, POW, REM, S_IN,
};
use starkryoshka_field::Fp;

use crate::{N, Q, ZC};

/// Columns opened three rows ahead.
pub const SHIFT: [usize; 6] = [REM, A, B, ACC, POW, FA];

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
/// Transcript third row: claim of the lookup argument after this
/// permutation, three lanes. The same columns are `REM`, `A`, `B` of a chain.
pub const CLAIM: usize = REM;
/// Transcript third row: the first coin of this permutation.
pub const COIN: usize = ACC;
/// Transcript third row: coordinate of the round that the next permutation
/// absorbs.
pub const RHO: usize = FB;
/// Transcript third row: [`RHO`] times the sum of the four elements that the
/// next permutation absorbs, during the zerocheck.
pub const PRODUCT: usize = RHO + 3;
/// Layer row: four numerators and four denominators.
pub const NODES: usize = 0;
/// Layer row: the two coordinates of the child and the next weight.
pub const NEXT_COINS: usize = 24;
/// Layer row: claim after the rounds of the layer.
pub const CLAIM_IN: usize = 33;
/// Layer row: weight of the denominators in that claim.
pub const LAMBDA: usize = 36;
/// Layer row: claim on the children.
pub const CLAIM_OUT: usize = 39;
/// Layer row: inverse of the product of the denominators.
pub const INVERSE: usize = 42;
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
pub const DOMAIN: [u32; 2] = [27, 25];
/// Four-way levels per round.
pub const LEVELS: [usize; 2] = [11, 10];
/// Proof-of-work bits per round.
pub const WORK: [usize; 2] = [20, 20];
/// Transcript permutations.
pub const NT: usize = 321;

/// Layers of the lookup argument below the top nodes.
pub const LAYERS: usize = 8;
/// Permutation that absorbs the first values of the lookup argument, after
/// the statement and the commitment.
const GKR: usize = 6;

/// First of the two permutations that absorb the values of a layer.
#[must_use]
pub const fn nodes(layer: usize) -> usize {
    round(layer, 2 * layer)
}

/// Permutation that absorbs round `j` of a layer. Layer `i` has `2 i` rounds
/// and two permutations of values.
#[must_use]
pub const fn round(layer: usize, j: usize) -> usize {
    GKR + layer * (layer + 1) + j
}

/// First permutation of the zerocheck, two for each round.
pub const ZEROCHECK: usize = nodes(LAYERS) + 2;

/// First row of the query block whose second row checks a layer.
#[must_use]
pub const fn layer_row(layer: usize) -> usize {
    block(0, layer) + 1
}

/// Chain kinds, one for each WHIR round.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Tree {
    /// Round zero, the `main` table.
    Zero,
    /// Round one.
    One,
}

impl Tree {
    /// All kinds in chain order.
    pub const ALL: [Self; 2] = [Self::Zero, Self::One];
    /// WHIR round of the kind, also the index of its root.
    #[must_use]
    pub const fn round(self) -> usize {
        match self {
            Self::Zero => 0,
            Self::One => 1,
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
            Self::Zero => NT,
            Self::One => NT + Q[0] * Self::Zero.len(),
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
    /// Round-zero chain third rows.
    pub const C0: usize = 5;
    /// Round-one chain third rows.
    pub const C1: usize = 6;
    /// Chain third rows whose next chain is a round-one chain.
    pub const N1: usize = 7;
    /// Round-zero fold rows.
    pub const F0: usize = 8;
    /// Round-one low-half fold rows.
    pub const FL: usize = 9;
    /// Round-one high-half fold rows.
    pub const FH: usize = 10;
    /// Round-zero term rows, with the work check.
    pub const TQ0: usize = 11;
    /// Round-one term rows, with the work check.
    pub const TQ1: usize = 12;
    /// Third rows from the top values to the last round of the lookup
    /// argument.
    pub const GR: usize = 13;
    /// Third rows before each block of the zerocheck.
    pub const ZR: usize = 14;
    /// Layer rows.
    pub const LR: usize = 15;
    /// Count.
    pub const COUNT: usize = 16;
}

/// Arithmetic progression `(start, step, count)` of each selector.
#[must_use]
pub const fn selectors() -> [(usize, usize, usize); sel::COUNT] {
    let c1 = Tree::One.chain(0);
    let b0 = block(0, 0);
    let b1 = block(1, 0);
    [
        (0, 3, NP),
        (1, 3, NP),
        (2, 3, NP),
        (2, 3, NT - 1),
        (3 * NT + 2, 3, NP - NT - 1),
        (3 * NT + 2, 3, c1 - NT),
        (3 * c1 + 2, 3, NP - c1),
        (3 * (c1 - 1) + 2, 3, NP - c1),
        (b0, 3, Q[0]),
        (b1, 3, Q[1]),
        (b1 + 1, 3, Q[1]),
        (b0 + 2, 3, Q[0] + 1),
        (b1 + 2, 3, Q[1] + 1),
        (
            3 * (round(1, 0) - 1) + 2,
            3,
            nodes(LAYERS) - round(1, 0) + 1,
        ),
        (3 * (ZEROCHECK - 1) + 2, 3, 2 * ZC),
        (layer_row(0), 3, LAYERS + 1),
    ]
}

const _: () = assert!(USED <= ROWS && N == 19 && TERM + 3 <= COLS && VALUE + 3 <= COLS);
const _: () = assert!(PRODUCT + 3 == COLS && COIN == CLAIM + 3 && FA == COIN + 2);
const _: () = assert!(LAYERS < Q[0] && 2 * (LAYERS + 1) == ZC + 5);
