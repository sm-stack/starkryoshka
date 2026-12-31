//! Column layout, block boundaries and closed-form selectors.
//!
//! One 64-column `main` table holds every chip in contiguous blocks of rows.
//! The block sizes belong to the verification key. Addresses of the memory
//! table, permutation numbers and positions in the program are affine in the
//! row index, so none of them is a witness.
//!
//! | Block | Rows | Contents |
//! |---|---|---|
//! | permutations | `3` each | One idle, program hash, transcript, Merkle chains |
//! | base folds | `2` each | Coset folds of two base-field leaves |
//! | extension folds | `2` each | Coset folds of one extension-field leaf |
//! | digits | `1` each | Canonical digits of a transcript lane |
//! | equality | `1` each | Eight steps of an equality product |
//! | dots | `1` each | Two sums of three products |
//! | seventh powers | `1` each | Four Poseidon2 S-boxes |
//! | gates | `1` each | Four multiply-adds |
//! | memory | `1` each | Sixteen write-once cells |
//!
//! Columns `0..48` are sixteen ports. A port is one memory cell, at the same
//! place in every block that uses it.

use starkryoshka_field::{Ef, Fp};

use crate::air::Arith;

/// Columns of each committed table.
pub const COLS: usize = 64;
/// Logarithm of [`COLS`].
pub const COL_LOG: usize = 6;
/// Smallest supported trace height.
pub const MIN_ROW_LOG: usize = 8;
/// Largest supported trace height.
pub const MAX_ROW_LOG: usize = 18;
/// Degree of the constraint polynomial, counting selectors.
pub const DEGREE: usize = 8;
/// Leading columns of both tables that are also opened at the next row.
pub const NEXT_COLS: usize = 20;
/// Memory ports of a row.
pub const PORTS: usize = 16;
/// Lookup terms per row: the ports and eight more.
pub const TERMS: usize = 24;
/// Pairs of lookup terms, three `aux` columns each.
pub const PAIRS: usize = TERMS / 2;
/// Running sum, three `aux` columns.
pub const SUM: usize = 0;
/// First pair of lookup terms. The `aux` columns between [`SUM`] and here
/// and from [`AUX_END`] are zero, so that the columns opened at the next row
/// hold nothing but the running sum.
pub const INV: usize = NEXT_COLS;
/// End of the used `aux` columns.
pub const AUX_END: usize = INV + 3 * PAIRS;
/// Bits of one packed address.
pub const ADDRESS_BITS: usize = 16;
/// Largest memory, and most permutations. Every packed entry is an address,
/// a permutation number or a flag, so it is below half of its field. The
/// packed word is then below the modulus and has a unique unpacking.
pub const MAX_CELLS: usize = 1 << (ADDRESS_BITS - 1);
/// Words of one program chunk. A row of the program is one chunk.
pub const CHUNK: usize = 4;
/// Chunks absorbed by one permutation.
pub const CHUNKS_PER_PERM: usize = 3;

/// Domain tags of the lookup bus. Tuples are flat and zero-extended, so two
/// tuples with different tags or entries are distinct polynomials in `beta`.
pub mod bus {
    /// `(MEM, address, value[3])`.
    pub const MEM: u64 = 1;
    /// `(WORD, chunk, words[4])`.
    pub const WORD: u64 = 2;
    /// `(CHAIN, permutation, address, in leaf, index, point, generator)`.
    pub const CHAIN: u64 = 3;
    /// `(START, permutation, address, leaf kind)`, with 1 for base and 0 for extension.
    pub const START: u64 = 4;
    /// `(END, permutation, point, digest[4], generator)`.
    pub const END: u64 = 5;
    /// Entries of the longest tuple.
    pub const WIDTH: usize = 8;
}

/// Permutation rows.
pub mod p2 {
    /// First row: input state.
    pub const S_IN: usize = 0;
    /// First row: states after full rounds one, two and three.
    pub const F1: usize = 16;
    /// Second row: state after the fourth full round.
    pub const F4: usize = 0;
    /// Second and third row: first four lanes of the input.
    pub const CARRY: usize = 16;
    /// Second row: outputs of the 22 partial S-boxes.
    pub const PARTIAL: usize = 20;
    /// Second row: state after the fifth full round.
    pub const F5: usize = 42;
    /// Third row: state after the sixth full round.
    pub const F6: usize = 0;
    /// Third row: state after the seventh full round.
    pub const F7: usize = 20;
    /// Third row: output state. Its rate is the ports from [`OUT_PORT`].
    pub const OUT: usize = 36;
    /// First port of the output rate.
    pub const OUT_PORT: usize = 12;
    /// Third row: address of the next input block.
    pub const READ: usize = 52;
    /// Third row, state of a chain: address after the last leaf block.
    pub const ADDRESS: usize = 53;
    /// Third row, state of a chain: one while a leaf can absorb another block.
    pub const IN_LEAF: usize = 54;
    /// Third row, state of a chain: remaining index.
    pub const INDEX: usize = 55;
    /// Third row, state of a chain: evaluation point.
    pub const POINT: usize = 56;
    /// Third row, state of a chain: generator of this level.
    pub const GENERATOR: usize = 57;
    /// Third row: point passed on.
    pub const NEXT_POINT: usize = 58;
    /// Third row: generator passed on, or a base-leaf flag when a chain starts.
    pub const NEXT_GENERATOR: usize = 59;
    /// Third row: the next permutation absorbs another leaf block.
    pub const ABSORB: usize = 60;
    /// Third row: the next permutation is a tree node.
    pub const NODE: usize = 61;
    /// Third row: two bits of the position of this digest in the node.
    pub const BITS: usize = 62;
}

/// Pointers and packed addresses.
pub mod ctl {
    /// Addresses of rows with free wiring, one for each port.
    pub const ADDRESS: usize = 48;
    /// Four pointers of all other rows. They are the first packed word.
    pub const POINTER: usize = 60;
}

/// Coset fold rows. The second row is read through the next-row openings.
pub mod fold {
    /// First row: four values after two folds.
    pub const MID: usize = 48;
    /// First row of a base fold: port of the batching coin of the two trees.
    pub const BATCH_PORT: usize = 12;
    /// Second row: `x^-1`, `x^-2`, `x^-4`.
    pub const INVERSES: usize = 0;
    /// Second row: `x^-8`.
    pub const INVERSE8: usize = 18;
    /// Second row: `x`.
    pub const X: usize = 19;
    /// Second row: first port of the four coins.
    pub const COIN_PORT: usize = 1;
    /// Second row: port of the folded value.
    pub const OUT_PORT: usize = 5;
    /// Second row: port of the leaf index.
    pub const INDEX_PORT: usize = 7;
    /// Second row: ports of the two cells of either root.
    pub const ROOT_PORT: usize = 8;
    /// Second row: port of the domain generator.
    pub const GENERATOR_PORT: usize = 12;
    /// Second row: port of the point `x^16` of the folded value.
    pub const POINT_PORT: usize = 13;
    /// Second row: addresses of the two roots.
    pub const ROOTS: usize = 48;
    /// Second row: first permutations of the two chains.
    pub const FIRST: usize = 50;
    /// Second row: last permutations of the two chains.
    pub const LAST: usize = 52;
    /// Second row: addresses of the two leaves.
    pub const LEAVES: usize = 54;
}

/// Digit rows.
pub mod digits {
    /// 32 digits in base four.
    pub const DIGITS: usize = 6;
    /// Inverse showing that the high half is not all ones.
    pub const INVERSE: usize = 38;
    /// Whether each digit from [`MIN`] belongs to the index.
    pub const WIDTH: usize = 48;
    /// Digits that always belong to the index.
    pub const MIN: usize = 8;
    /// Digits that may belong to the index.
    pub const FLAGS: usize = 6;
}

/// Equality rows.
pub mod equality {
    /// Ports of the point, the weight, the new weight and the new point.
    pub const POINT_PORT: usize = 8;
    /// Points after two, four and six steps.
    pub const POINTS: usize = 36;
    /// Weights after two, four and six steps.
    pub const WEIGHTS: usize = 45;
}

/// Seventh power rows.
pub mod sbox {
    /// Four cubes.
    pub const CUBE: usize = 36;
}

/// Public block sizes, fixed by the verification key.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Layout {
    /// Logarithm of the trace height.
    pub row_log: usize,
    /// Permutations hashing the program.
    pub hash: usize,
    /// Transcript permutations.
    pub transcript: usize,
    /// Permutations of all Merkle chains.
    pub chain: usize,
    /// Base folds.
    pub base_folds: usize,
    /// Extension folds.
    pub ext_folds: usize,
    /// Digit rows.
    pub digits: usize,
    /// Equality rows.
    pub equality: usize,
    /// Dot rows.
    pub dots: usize,
    /// Seventh power rows.
    pub sboxes: usize,
    /// Gate rows.
    pub gates: usize,
    /// Rows of program constants.
    pub constants: usize,
    /// All memory rows. The first holds fixed and public cells, constants
    /// follow.
    pub memory: usize,
}

impl Layout {
    /// Every machine that verifies an adapter proof. The spare rows leave room
    /// for an adapter relation: past the verifier of the production adapter
    /// schedule, about 340 dot, 34 seventh power, 349 gate and 590 memory
    /// rows. The core shrink machine has this layout as a constant, so it
    /// does not change with the adapter.
    pub const SHRINK_N20: Self = Self {
        row_log: 14,
        hash: 931,
        transcript: 264,
        chain: 2856,
        base_folds: 60,
        ext_folds: 96,
        digits: 160,
        equality: 352,
        dots: 840,
        sboxes: 72,
        gates: 961,
        constants: 24,
        memory: 1160,
    };
    /// Trace height.
    #[must_use]
    pub const fn rows(&self) -> usize {
        1 << self.row_log
    }
    /// All permutations.
    #[must_use]
    pub const fn permutations(&self) -> usize {
        1 + self.hash + self.transcript + self.chain
    }
    /// First row of the program. It is even.
    #[must_use]
    pub const fn program_start(&self) -> usize {
        (3 * self.permutations()).next_multiple_of(2)
    }
    /// First row of the extension folds.
    #[must_use]
    pub const fn ext_start(&self) -> usize {
        self.program_start() + 2 * self.base_folds
    }
    /// First digit row.
    #[must_use]
    pub const fn digits_start(&self) -> usize {
        self.ext_start() + 2 * self.ext_folds
    }
    /// First equality row.
    #[must_use]
    pub const fn equality_start(&self) -> usize {
        self.digits_start() + self.digits
    }
    /// First dot row.
    #[must_use]
    pub const fn dots_start(&self) -> usize {
        self.equality_start() + self.equality
    }
    /// First seventh power row.
    #[must_use]
    pub const fn sboxes_start(&self) -> usize {
        self.dots_start() + self.dots
    }
    /// First gate row.
    #[must_use]
    pub const fn gates_start(&self) -> usize {
        self.sboxes_start() + self.sboxes
    }
    /// First memory row, which ends the program.
    #[must_use]
    pub const fn memory_start(&self) -> usize {
        self.gates_start() + self.gates
    }
    /// End of the occupied rows.
    #[must_use]
    pub const fn used_rows(&self) -> usize {
        self.memory_start() + self.memory
    }
    /// Rows of the program.
    #[must_use]
    pub const fn program_rows(&self) -> usize {
        self.memory_start() - self.program_start()
    }
    /// First cell absorbed by the transcript.
    #[must_use]
    pub const fn tape_in(&self) -> usize {
        PORTS * (1 + self.constants)
    }
    /// First cell of the transcript outputs.
    #[must_use]
    pub const fn tape_out(&self) -> usize {
        self.tape_in() + 4 * self.transcript
    }
    /// First cell with free use.
    #[must_use]
    pub const fn heap(&self) -> usize {
        self.tape_out() + 4 * self.transcript
    }
    /// Whether the blocks fit and the program fills its hash exactly.
    #[must_use]
    pub const fn is_valid(&self) -> bool {
        if self.row_log < MIN_ROW_LOG || self.row_log > MAX_ROW_LOG {
            return false;
        }
        let n = self.rows();
        // Bound every size before any sum.
        self.hash <= n
            && self.transcript <= n
            && self.chain <= n
            && self.base_folds <= n
            && self.ext_folds <= n
            && self.digits <= n
            && self.equality <= n
            && self.dots <= n
            && self.sboxes <= n
            && self.gates <= n
            && self.constants <= n
            && self.memory <= n
            && self.hash > 0
            && self.transcript > 0
            && self.used_rows() <= n
            && self.memory > self.constants
            && PORTS * self.memory >= self.heap()
            && PORTS * self.memory <= MAX_CELLS
            // Program words also pack permutation numbers.
            && self.permutations() <= MAX_CELLS
            && CHUNKS_PER_PERM * self.hash == self.program_rows() + CHUNK * self.constants
    }
    /// Sizes in a fixed order, for the protocol description.
    #[must_use]
    pub const fn sizes(&self) -> [usize; 13] {
        [
            self.row_log,
            self.hash,
            self.transcript,
            self.chain,
            self.base_folds,
            self.ext_folds,
            self.digits,
            self.equality,
            self.dots,
            self.sboxes,
            self.gates,
            self.constants,
            self.memory,
        ]
    }
}

/// Column-major position of one cell.
#[must_use]
#[inline]
pub const fn slot(row: usize, col: usize, row_log: usize) -> usize {
    row + (col << row_log)
}

/// Selector indices.
pub mod sel {
    /// The three permutation rows.
    pub const P: usize = 0;
    /// Third row, the next permutation absorbs the program.
    pub const HASH: usize = 3;
    /// Third row, the next permutation belongs to the transcript.
    pub const TRANSCRIPT: usize = 4;
    /// Third row, the next permutation belongs to a chain.
    pub const TO_CHAIN: usize = 5;
    /// Third row of a chain permutation.
    pub const CHAIN: usize = 6;
    /// Third row of the idle permutation.
    pub const HASH_FIRST: usize = 7;
    /// Third row of the last hash permutation, which the transcript follows.
    /// [`crate::aggregate::Aggregate`] adds the start of its second transcript.
    pub const HASH_LAST: usize = 8;
    /// The two rows of a base fold.
    pub const BASE: usize = 9;
    /// The two rows of an extension fold.
    pub const EXT: usize = 11;
    /// Digit rows.
    pub const DIGITS: usize = 13;
    /// Equality rows.
    pub const EQUALITY: usize = 14;
    /// Dot rows.
    pub const DOT: usize = 15;
    /// Seventh power rows.
    pub const SBOX: usize = 16;
    /// Gate rows.
    pub const GATE: usize = 17;
    /// Memory rows.
    pub const MEMORY: usize = 18;
    /// Rows of program constants.
    pub const CONSTANT: usize = 19;
    /// First memory row.
    pub const FIXED: usize = 20;
    /// Row zero.
    pub const FIRST: usize = 21;
    /// The last row of the trace.
    pub const LAST: usize = 22;
    /// The row index.
    pub const INDEX: usize = 23;
    /// Count.
    pub const COUNT: usize = 24;
}

/// Selectors at one row.
#[must_use]
pub fn selectors_at_row(l: &Layout, row: usize) -> [Ef; sel::COUNT] {
    let mut s = [Ef::ZERO; sel::COUNT];
    let mut set = |i: usize, on: bool| {
        if on {
            s[i] = Ef::ONE;
        }
    };
    if row < 3 * l.permutations() {
        let (p, j) = (row / 3, row % 3);
        set(sel::P + j, true);
        if j == 2 {
            let chain = l.hash + l.transcript;
            set(sel::HASH, p < l.hash);
            set(sel::TRANSCRIPT, (l.hash..chain).contains(&p));
            set(sel::TO_CHAIN, (chain..chain + l.chain).contains(&p));
            set(sel::CHAIN, p > chain);
            set(sel::HASH_FIRST, p == 0);
            set(sel::HASH_LAST, p == l.hash);
        }
    } else if row >= l.program_start() {
        let blocks = [
            (l.ext_start(), sel::BASE + row % 2),
            (l.digits_start(), sel::EXT + row % 2),
            (l.equality_start(), sel::DIGITS),
            (l.dots_start(), sel::EQUALITY),
            (l.sboxes_start(), sel::DOT),
            (l.gates_start(), sel::SBOX),
            (l.memory_start(), sel::GATE),
            (l.used_rows(), sel::MEMORY),
        ];
        if let Some(&(_, i)) = blocks.iter().find(|&&(end, _)| row < end) {
            set(i, true);
        }
    }
    let first = l.memory_start();
    set(sel::FIXED, row == first);
    set(
        sel::CONSTANT,
        (first + 1..=first + l.constants).contains(&row),
    );
    set(sel::FIRST, row == 0);
    set(sel::LAST, row + 1 == l.rows());
    s[sel::INDEX] = Ef::from_u64(row as u64);
    s
}

/// Coordinates of a row point with their complements.
struct Point<'a, V> {
    r: &'a [V],
    complement: [V; MAX_ROW_LOG],
}

impl<V: Copy> Point<'_, V> {
    /// Indicator of one row.
    fn at<A: Arith<V = V>>(&self, a: &mut A, row: usize) -> V {
        let factor = |b: usize| {
            if row >> b & 1 == 1 {
                self.r[b]
            } else {
                self.complement[b]
            }
        };
        (1..self.r.len()).fold(factor(0), |v, b| a.mul(v, factor(b)))
    }
    /// Indicator of the rows from `end`.
    fn from<A: Arith<V = V>>(&self, a: &mut A, end: usize) -> V {
        let mut v = a.one();
        if end >> self.r.len() != 0 {
            return a.zero();
        }
        for b in end.trailing_zeros() as usize..self.r.len() {
            v = if end >> b & 1 == 1 {
                a.mul(self.r[b], v)
            } else {
                a.fma(self.complement[b], v, self.r[b])
            };
        }
        v
    }
}

/// Indicator of one row at a verifier point.
pub(crate) fn row_at_point<A: Arith>(a: &mut A, point: &[A::V], row: usize) -> A::V {
    let one = a.one();
    let mut complement = [one; MAX_ROW_LOG];
    for (c, &r) in complement.iter_mut().zip(point) {
        *c = a.sub(one, r);
    }
    let point = Point {
        r: point,
        complement,
    };
    point.at(a, row)
}

/// Indicators of the rows below each end by their residue modulo three.
fn residues<A: Arith, const N: usize>(
    a: &mut A,
    p: &Point<A::V>,
    ends: [usize; N],
) -> [[A::V; 3]; N] {
    let zero = a.zero();
    // After `b` low bits, `all[r]` covers every value congruent to `r` and
    // `below[r]` only those smaller than the low bits of the end.
    let mut all = [a.one(), zero, zero];
    let mut below = [[zero; 3]; N];
    let mut weight = 1;
    for (b, (&r, &c)) in p.r.iter().zip(&p.complement).enumerate() {
        let shifted = |v: &[A::V; 3], i: usize| v[(i + 3 - weight) % 3];
        for (low, end) in below.iter_mut().zip(ends) {
            if end >> b & 1 == 1 {
                *low = core::array::from_fn(|i| a.dot(&[(c, all[i]), (r, shifted(low, i))], zero));
            } else if end & ((1 << b) - 1) != 0 {
                *low = low.map(|v| a.mul(c, v));
            }
        }
        if ends.iter().any(|end| end >> b >> 1 != 0) {
            all = core::array::from_fn(|i| a.dot(&[(c, all[i]), (r, shifted(&all, i))], zero));
        }
        weight = 2 * weight % 3;
    }
    below
}

/// Selectors at a verifier point, for a layout with a valid shape.
#[must_use]
pub fn selectors_at_point<A: Arith>(a: &mut A, l: &Layout, point: &[A::V]) -> [A::V; sel::COUNT] {
    let (zero, one) = (a.zero(), a.one());
    let mut s = [zero; sel::COUNT];
    let mut complement = [zero; MAX_ROW_LOG];
    for (c, &r) in complement.iter_mut().zip(point) {
        *c = a.sub(one, r);
    }
    let p = Point {
        r: point,
        complement,
    };
    // Third rows. A chain permutation follows the row that starts it.
    let chain = l.hash + l.transcript;
    let ends = [l.hash, chain, chain + l.chain].map(|p| 3 * p);
    let [hash, transcript, last] = residues(a, &p, ends).map(|v| v[2]);
    let end = 3 * l.permutations();
    let rows = residues(a, &p, [end])[0];
    s[sel::P..sel::P + 3].copy_from_slice(&rows);
    s[sel::HASH] = hash;
    s[sel::TRANSCRIPT] = a.sub(transcript, hash);
    s[sel::TO_CHAIN] = a.sub(last, transcript);
    s[sel::HASH_FIRST] = p.at(a, 2);
    s[sel::HASH_LAST] = p.at(a, 3 * l.hash + 2);
    let before = p.at(a, 3 * chain + 2);
    let below = a.sum(&[transcript, before]);
    s[sel::CHAIN] = a.sub(rows[2], below);

    let ends = [
        l.program_start(),
        l.ext_start(),
        l.digits_start(),
        l.equality_start(),
        l.dots_start(),
        l.sboxes_start(),
        l.gates_start(),
        l.memory_start(),
        l.used_rows(),
    ];
    let mut from = [zero; 9];
    for (i, &end) in ends.iter().enumerate() {
        from[i] = if i > 0 && ends[i - 1] == end {
            from[i - 1]
        } else {
            p.from(a, end)
        };
    }
    for (i, at) in [(0, sel::BASE), (1, sel::EXT)] {
        let block = a.sub(from[i], from[i + 1]);
        s[at + 1] = a.mul(block, point[0]);
        s[at] = a.sub(block, s[at + 1]);
    }
    for (i, at) in (2..8).zip([
        sel::DIGITS,
        sel::EQUALITY,
        sel::DOT,
        sel::SBOX,
        sel::GATE,
        sel::MEMORY,
    ]) {
        s[at] = a.sub(from[i], from[i + 1]);
    }
    let first = l.memory_start();
    s[sel::FIXED] = p.at(a, first);
    if l.constants > 0 {
        let rest = p.from(a, first + 1 + l.constants);
        let rest = a.sum(&[rest, s[sel::FIXED]]);
        s[sel::CONSTANT] = a.sub(from[7], rest);
    }
    s[sel::FIRST] = p.at(a, 0);
    s[sel::LAST] = p.at(a, l.rows() - 1);
    let two = a.base(Fp::TWO);
    s[sel::INDEX] = point.iter().rev().fold(zero, |v, &r| a.fma(v, two, r));
    s
}

/// Small integers as base elements.
#[must_use]
pub(crate) fn small(x: usize) -> Fp {
    Fp::from_u64(x as u64)
}

/// Generator of the subgroup of order `2^log`.
#[must_use]
pub(crate) fn subgroup(log: usize) -> Fp {
    let root = u32::try_from(log).map(Fp::two_adic_root_of_unity);
    root.ok().and_then(Result::ok).unwrap_or(Fp::ZERO)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::air::Native;

    pub(crate) fn example(row_log: usize, scale: usize) -> Layout {
        let mut l = Layout {
            row_log,
            hash: 1,
            transcript: 2 * scale,
            chain: 3 * scale + 1,
            base_folds: scale,
            ext_folds: scale + 1,
            digits: 1,
            equality: scale,
            dots: 3,
            sboxes: 0,
            gates: 5 * scale,
            constants: scale,
            memory: 12 * scale + 2,
        };
        while !(l.program_rows() + CHUNK * l.constants).is_multiple_of(CHUNKS_PER_PERM) {
            l.gates += 1;
        }
        l.hash = (l.program_rows() + CHUNK * l.constants) / CHUNKS_PER_PERM;
        l
    }

    #[test]
    fn closed_forms_match_the_rows() {
        for (row_log, scale) in [(8, 1), (8, 2), (9, 4), (10, 9)] {
            let l = example(row_log, scale);
            assert!(l.is_valid(), "{l:?}");
            let r: [Ef; MAX_ROW_LOG] = core::array::from_fn(|i| {
                Ef([small(i * 17 + 3), small(i * 29 + 5), small(i * 41 + 7)])
            });
            let point = &r[..row_log];
            let mut want = [Ef::ZERO; sel::COUNT];
            for row in 0..l.rows() {
                let e = point.iter().enumerate().fold(Ef::ONE, |v, (b, &r)| {
                    v * if row >> b & 1 == 1 { r } else { Ef::ONE - r }
                });
                for (w, v) in want.iter_mut().zip(selectors_at_row(&l, row)) {
                    *w += e * v;
                }
            }
            let got = selectors_at_point(&mut Native, &l, point);
            for i in 0..sel::COUNT {
                assert_eq!(got[i], want[i], "selector {i}");
            }
        }
    }

    #[test]
    fn packed_entries_stay_below_half_their_field() {
        let mut l = example(18, 1);
        l.chain = MAX_CELLS;
        assert!(!l.is_valid());
        l.chain = MAX_CELLS - (l.permutations() - l.chain);
        assert!(l.is_valid(), "{l:?}");
    }

    #[test]
    fn untrusted_sizes_do_not_overflow() {
        let l = example(9, 3);
        assert!(l.is_valid());
        for size in [usize::MAX, usize::MAX / 3 + 1, 1 << 31, 1 << 20] {
            for i in 0..12 {
                let mut bad = l;
                *[
                    &mut bad.hash,
                    &mut bad.transcript,
                    &mut bad.chain,
                    &mut bad.base_folds,
                    &mut bad.ext_folds,
                    &mut bad.digits,
                    &mut bad.equality,
                    &mut bad.dots,
                    &mut bad.sboxes,
                    &mut bad.gates,
                    &mut bad.constants,
                    &mut bad.memory,
                ][i] = size;
                assert!(!bad.is_valid());
            }
        }
    }
}
