//! Three rows per permutation. The last nine blocks use their middle
//! rows to check the four-way additions of the machine lookup argument.
use crate::ZC;
use starkryoshka_beep::recursive::Q;
pub use starkryoshka_circuit_dsl::stage_b::layout::{
    A, ACC, B, B0, B1, CARRY, COLS, F1, F2, F3, F4, F5, F6, F7, FA, FB, LEAF_CAP, NEXT, NODE, OUT,
    PARTIAL, REM, ROW_LOG, ROWS, S_IN, SIZE, slot,
};
/// Columns used by the machine and chain at offset three.
pub const SHIFT: [usize; 6] = [REM, A, B, ACC, 52, FA];
/// Total number of openings.
pub const OPENINGS: usize = COLS + NEXT.len() + SHIFT.len();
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

/// Leaf blocks per round.
pub const LEAF_BLOCKS: [usize; 2] = [11, 8];
/// Levels including the padded top node in round one.
pub const LEVELS: [usize; 2] = [11, 11];
/// First block holding closing coefficients.
pub const CLOSING: usize = 143;
/// All transcript permutations.
pub const NT: usize = CLOSING + 32;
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

/// Middle row of the block checking a lookup layer.
#[must_use]
pub const fn layer_row(layer: usize) -> usize {
    3 * (NP + layer) + 1
}

/// Chain kinds, one for each BEEP round.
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
    /// BEEP round of the kind, also the index of its root.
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

/// Last occupied block ends just before row 2046.
pub const USED: usize = 3 * (NP + LAYERS + 1);
const _: () = assert!(USED <= ROWS && USED == 2046 && CLOSING == ZEROCHECK + 2 * ZC + 21);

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
    /// Third rows from the top values to the last round of the lookup
    /// argument.
    pub const GR: usize = 8;
    /// Third rows before each block of the zerocheck.
    pub const ZR: usize = 9;
    /// Layer rows.
    pub const LR: usize = 10;
    /// Count.
    pub const COUNT: usize = 11;
}

/// Arithmetic progression `(start, step, count)` of each selector.
#[must_use]
pub const fn selectors() -> [(usize, usize, usize); sel::COUNT] {
    let c1 = Tree::One.chain(0);
    [
        (0, 3, NP),
        (1, 3, NP),
        (2, 3, NP),
        (2, 3, NT - 1),
        (3 * NT + 2, 3, NP - NT - 1),
        (3 * NT + 2, 3, c1 - NT),
        (3 * c1 + 2, 3, NP - c1),
        (3 * (c1 - 1) + 2, 3, NP - c1),
        (
            3 * (round(1, 0) - 1) + 2,
            3,
            nodes(LAYERS) - round(1, 0) + 1,
        ),
        (3 * (ZEROCHECK - 1) + 2, 3, 2 * ZC),
        (layer_row(0), 3, LAYERS + 1),
    ]
}
