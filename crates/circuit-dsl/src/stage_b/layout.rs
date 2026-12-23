//! Fixed narrow layout: 2048 rows of 64 base columns, slot `row + 2048 col`.
//!
//! Permutation `p` occupies rows `3p..3p+3`. The Stage A transcript comes
//! first, then one authentication chain per query, round zero before round
//! one. Pairs of query rows follow, one pair per query and one per work check.
use super::Invalid;
use starkryoshka_field::Fp;
use starkryoshka_whir::{WhirParams, WrapMode};

/// Base columns.
pub const COLS: usize = 64;
/// Row variables.
pub const ROW_LOG: usize = 11;
/// Rows.
pub const ROWS: usize = 1 << ROW_LOG;
/// Variables of the committed table.
pub const LOG: u8 = 17;
/// Slots of the committed table.
pub const SIZE: usize = 1 << LOG;
/// Slots per folded block: the nine low row bits.
pub const BLOCK: usize = 512;

/// Slot of a cell.
#[must_use]
pub const fn slot(row: usize, col: usize) -> usize {
    row + ROWS * col
}

/// Permutation state input, first row of a permutation.
pub const S_IN: usize = 0;
/// States after full rounds one to three, first row.
pub const F1: usize = 16;
/// Second full round.
pub const F2: usize = 32;
/// Third full round.
pub const F3: usize = 48;
/// State after four full rounds, second row.
pub const F4: usize = 0;
/// Twenty-two partial S-box outputs, second row.
pub const PARTIAL: usize = 16;
/// Fifth full round, second row.
pub const F5: usize = 38;
/// Copy of input lanes zero to three, second and third rows.
pub const CARRY: usize = 54;
/// Sixth and seventh full rounds, third row.
pub const F6: usize = 0;
/// Seventh full round.
pub const F7: usize = 16;
/// Output state, third row.
pub const OUT: usize = 32;
/// Remaining index bits of a chain.
pub const REM: usize = 48;
/// Remaining absorptions.
pub const A: usize = 49;
/// Remaining routing steps.
pub const B: usize = 50;
/// Accumulated coset point.
pub const ACC: usize = 51;
/// Generator power of the current level.
pub const POW: usize = 52;
/// Absorb flag.
pub const FA: usize = 53;
/// Route flag.
pub const FB: usize = 58;
/// Low routing bit.
pub const B0: usize = 59;
/// High routing bit.
pub const B1: usize = 60;

/// Fold row: leaf lanes.
pub const LEAF: usize = 0;
/// Fold row: inverse coset point and its four squarings.
pub const X: usize = 48;
/// Fold row: folded value, three lanes.
pub const VALUE: usize = 53;
/// Term row: coset point.
pub const XQ: usize = 0;
/// Term row: fourth power.
pub const X4: usize = 1;
/// Term row: sixteenth power.
pub const X16: usize = 2;
/// Term row: twelve successive squares from `x^32`.
pub const Y: usize = 3;
/// Term row: base-four digits of the transcript lane, least significant first.
pub const DIGITS: usize = 15;
/// Number of digits.
pub const NDIGITS: usize = 32;
/// Term row: inverse of the top word minus `2^32-1`.
pub const INV: usize = 47;
/// Term row: first partial product, three lanes.
pub const TA: usize = 48;
/// Term row: second partial product.
pub const TB: usize = 51;
/// Term row: product.
pub const TERM: usize = 54;

/// Columns opened on the next row.
pub const NEXT: [usize; 20] = [
    0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 54, 55, 56, 57,
];
/// Columns opened three rows ahead.
pub const SHIFT: [usize; 5] = [REM, A, B, ACC, POW];
/// All openings: current row, next row and three rows ahead.
pub const OPENINGS: usize = COLS + NEXT.len() + SHIFT.len();

/// Leaf sponge capacity.
pub const LEAF_CAP: [Fp; 4] = starkryoshka_merkle::quaternary::LEAF;
/// Internal node offset on lane fifteen.
pub const NODE: Fp = starkryoshka_merkle::quaternary::NODE;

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
    /// Chain third rows followed by a round-one chain.
    pub const N1: usize = 7;
    /// Round-zero fold rows.
    pub const FQ0: usize = 8;
    /// Round-one fold rows.
    pub const FQ1: usize = 9;
    /// Round-zero term rows.
    pub const TQ0: usize = 10;
    /// Round-one term rows.
    pub const TQ1: usize = 11;
    /// Count.
    pub const COUNT: usize = 12;
}

/// Dimensions derived from a trusted Stage A schedule.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Shape {
    /// Stage A privacy.
    pub zk: bool,
    /// Stage A WHIR variables, including the private expansion.
    pub n: usize,
    /// Queries per round.
    pub q: [usize; 2],
    /// Work bits per round.
    pub work: [usize; 2],
    /// Four-way levels of both trees.
    pub levels: usize,
    /// Logarithm of each evaluation domain.
    pub domain: [u32; 2],
    /// Transcript permutations.
    pub nt: usize,
    /// All permutations.
    pub np: usize,
    /// Leaf blocks per chain.
    pub leaf: [usize; 2],
}

/// Folding factors of both Stage A rounds.
pub const FOLDS: [usize; 2] = [5, 4];
/// Leaf width per round.
pub const WIDTH: [usize; 2] = [32, 16];

impl Shape {
    /// Validate the supported Stage A family.
    /// # Errors
    /// Rejects every other schedule.
    pub fn new(p: WhirParams) -> Result<Self, Invalid> {
        p.validate().map_err(|_| Invalid)?;
        let zk = p.wrap_mode == WrapMode::Zk;
        let n = p.log_degree as usize + usize::from(zk);
        let domain0 = u32::try_from(n).map_err(|_| Invalid)? + p.log_inv_rate;
        let domain = [domain0, domain0 - 1];
        if p.log_degree != 16
            || p.folding_factors != [5, 4]
            || p.domain_shrink != [1, 1]
            || p.batch_size != 1
            || p.frontier_depth != 0
        {
            return Err(Invalid);
        }
        let heights = [domain[0] - 5, domain[1] - 4];
        if heights[0] != heights[1] || !heights[0].is_multiple_of(2) || heights[0] > 32 {
            return Err(Invalid);
        }
        let q = [0, 1].map(|i| usize::from(p.num_queries[i]));
        let work = [0, 1].map(|i| usize::from(p.grinding_bits_queries[i]));
        if work
            .iter()
            .any(|&w| w == 0 || !w.is_multiple_of(2) || w > 62)
        {
            return Err(Invalid);
        }
        let levels = heights[0] as usize / 2;
        let leaf = [3, 4];
        let mut shape = Self {
            zk,
            n,
            q,
            work,
            levels,
            domain,
            nt: 0,
            np: 0,
            leaf,
        };
        shape.nt = shape.fold(n - 1) + 1;
        shape.np = shape.nt + q[0] * shape.chain_len(0) + q[1] * shape.chain_len(1);
        if shape.rows() > ROWS {
            return Err(Invalid);
        }
        Ok(shape)
    }
    /// Occupied rows.
    #[must_use]
    pub const fn rows(&self) -> usize {
        self.query_start() + 2 * (self.q[0] + self.q[1] + 2)
    }
    /// Final polynomial variables.
    #[must_use]
    pub const fn final_log(&self) -> usize {
        self.n - 9
    }
    /// Permutations of one chain.
    #[must_use]
    pub const fn chain_len(&self, r: usize) -> usize {
        self.leaf[r] + self.levels
    }
    /// First permutation of a chain.
    #[must_use]
    pub const fn chain(&self, r: usize, j: usize) -> usize {
        let base = if r == 0 {
            self.nt
        } else {
            self.nt + self.q[0] * self.chain_len(0)
        };
        base + j * self.chain_len(r)
    }
    /// First query row.
    #[must_use]
    pub const fn query_start(&self) -> usize {
        3 * self.np
    }
    /// Fold row of a query pair. Pair `q[r]` is the work check.
    #[must_use]
    pub const fn fold_row(&self, r: usize, j: usize) -> usize {
        self.query_start() + 2 * (r * (self.q[0] + 1) + j)
    }
    /// Root block.
    #[must_use]
    pub const fn root0(&self) -> usize {
        1
    }
    /// Gate and row coins: draw `d` of the first session.
    #[must_use]
    pub const fn gate_draw(&self, d: usize) -> (usize, usize) {
        (2 + d / 4, d % 4)
    }
    /// Private mask sum block.
    #[must_use]
    pub const fn mask_sum(&self) -> usize {
        6
    }
    /// Half of a sumcheck message block.
    #[must_use]
    pub const fn message(&self, j: usize, half: usize) -> usize {
        6 + self.zk as usize + 2 * j + half
    }
    /// Private mask evaluation block.
    #[must_use]
    pub const fn mask_eval(&self) -> usize {
        self.message(12, 0)
    }
    /// Half of the terminal values.
    #[must_use]
    pub const fn terminal(&self, half: usize) -> usize {
        self.message(12, 0) + self.zk as usize + half
    }
    /// Wiring coins.
    #[must_use]
    pub const fn wire(&self) -> usize {
        self.terminal(1) + 1
    }
    /// WHIR batching coins, second triple.
    #[must_use]
    pub const fn batching(&self) -> usize {
        self.wire() + 1
    }
    /// Sumcheck block of WHIR variable `i`.
    #[must_use]
    pub const fn fold(&self, i: usize) -> usize {
        if i < 5 {
            self.batching() + 1 + i
        } else if i < 9 {
            self.shift(0, 0) + self.shifts(0) + i - 5
        } else {
            self.shift(1, 0) + self.shifts(1) + i - 9
        }
    }
    /// Second root block, whose first output is the OOD point.
    #[must_use]
    pub const fn root1(&self) -> usize {
        self.fold(4) + 1
    }
    /// OOD answer block.
    #[must_use]
    pub const fn answer(&self) -> usize {
        self.root1() + 1
    }
    /// Nonce block of a round.
    #[must_use]
    pub const fn nonce(&self, r: usize) -> usize {
        if r == 0 {
            self.answer() + 1
        } else {
            self.final_block(0) + self.finals()
        }
    }
    /// Block and triple of index draw `j`.
    #[must_use]
    pub const fn index(&self, r: usize, j: usize) -> (usize, usize) {
        (self.nonce(r) + (j + 1) / 4, (j + 1) % 4)
    }
    /// Shift-answer blocks of a round.
    #[must_use]
    pub const fn shifts(&self, r: usize) -> usize {
        self.q[r].div_ceil(4)
    }
    /// Block of shift-answer block `b`.
    #[must_use]
    pub const fn shift(&self, r: usize, b: usize) -> usize {
        self.nonce(r) + self.q[r] / 4 + 1 + b
    }
    /// Blocks of the final polynomial.
    #[must_use]
    pub const fn finals(&self) -> usize {
        (1 << self.final_log()) / 4
    }
    /// Final polynomial block.
    #[must_use]
    pub const fn final_block(&self, b: usize) -> usize {
        self.fold(8) + 1 + b
    }
    /// Arithmetic progression `(start, step, count)` of each selector.
    #[must_use]
    pub const fn selectors(&self) -> [(usize, usize, usize); sel::COUNT] {
        let (nt, np) = (self.nt, self.np);
        let c1 = self.chain(1, 0);
        let f1 = self.fold_row(1, 0);
        let f0 = self.fold_row(0, 0);
        [
            (0, 3, np),
            (1, 3, np),
            (2, 3, np),
            (2, 3, nt - 1),
            (3 * nt + 2, 3, np - nt - 1),
            (3 * nt + 2, 3, c1 - nt),
            (3 * c1 + 2, 3, np - c1),
            (3 * (c1 - 1) + 2, 3, np - c1),
            (f0, 2, self.q[0] + 1),
            (f1, 2, self.q[1] + 1),
            (f0 + 1, 2, self.q[0] + 1),
            (f1 + 1, 2, self.q[1] + 1),
        ]
    }
    /// Generator of a round's evaluation domain.
    #[must_use]
    pub fn omega(&self, r: usize) -> Fp {
        Fp::two_adic_root_of_unity(self.domain[r]).unwrap_or(Fp::ZERO)
    }
}
