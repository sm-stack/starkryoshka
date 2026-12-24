//! Column layout, public block boundaries and closed-form selectors.
//!
//! One 64-column `main` table holds every chip in contiguous blocks. The
//! block sizes are public, so each selector and the row index itself are
//! multilinear polynomials the verifier evaluates in `O(row_log)`. Clock
//! values, RAM addresses, program counters of the ROM and permutation
//! identifiers are all affine in the row index. None of them is a witness.
//!
//! | Block | Rows | Contents |
//! |---|---|---|
//! | `P2` | `3 * n_p2` | Poseidon2 permutations, syscalls first, then the ROM hash |
//! | `FOLD` | `2 * n_fold` | WHIR coset folds of sixteen values |
//! | `XP` | `4 * n_sys` | RAM transfers of the Poseidon2 syscalls |
//! | `XF` | `3 * n_fold` | RAM transfers of the coset folds |
//! | `CPU` | `n_cpu` | One instruction per row |
//! | `RAM` | `n_ram` | Fifteen cells per row, initial and final state |
//! | `RANGE` | `2^(limb - 5)` | Multiplicities of the range table |
//! | `ROM` | `n_instr / 3` | Three instructions per row |

use starkryoshka_field::{Ef, Fp};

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
/// Lookup terms per row.
pub const TERMS: usize = 36;
/// Extension columns holding one pair of lookup terms each.
pub const PAIRS: usize = TERMS / 2;
/// Running sum, three `aux` columns.
pub const SUM: usize = 0;
/// First pair of lookup terms, three `aux` columns each.
pub const INV: usize = 3;
/// Instructions per ROM row.
pub const ROM_WIDTH: usize = 3;
/// Cells per RAM row.
pub const RAM_WIDTH: usize = 15;
/// Logarithm of the range table entries per row.
pub const RANGE_WIDTH_LOG: usize = 5;
/// Memory clock ticks per instruction.
pub const TICKS: u32 = 4;

/// Domain tags of the lookup bus. Tuples are flat and zero-extended, so two
/// tuples with different tags or entries are distinct polynomials in `beta`.
pub mod bus {
    /// `(MEM, address, value[3], time)`.
    pub const MEM: u64 = 1;
    /// `(ROM, pc, opcode, rd, rs1, rs2, imm[3])`.
    pub const ROM: u64 = 2;
    /// `(RANGE, value)`.
    pub const RANGE: u64 = 3;
    /// `(LANES, permutation row, chunk, lanes[8])`.
    pub const LANES: u64 = 4;
    /// `(LEAF, fold row, chunk, limbs[24])`.
    pub const LEAF: u64 = 5;
    /// `(PARAMS, fold row, inverse point, coins[12], output[3])`.
    pub const PARAMS: u64 = 6;
    /// `(SYS, tag, rd, rs1, rs2, argument, clock)`.
    pub const SYS: u64 = 7;
    /// `(PUB, index, value)`.
    pub const PUB: u64 = 8;
    /// Entries of the longest tuple.
    pub const WIDTH: usize = 27;
}

/// Poseidon2 rows, as in the Stage B circuit.
pub mod p2 {
    /// First row: input state.
    pub const S_IN: usize = 0;
    /// First row: state after full rounds one, two and three.
    pub const F1: usize = 16;
    /// See [`F1`].
    pub const F2: usize = 32;
    /// See [`F1`].
    pub const F3: usize = 48;
    /// Second row: state after the fourth full round.
    pub const F4: usize = 0;
    /// Second row: outputs of the 22 partial S-boxes.
    pub const PARTIAL: usize = 16;
    /// Second row: state after the fifth full round.
    pub const F5: usize = 38;
    /// Third row: state after the sixth full round.
    pub const F6: usize = 0;
    /// Third row: state after the seventh full round.
    pub const F7: usize = 16;
    /// Third row: output state.
    pub const OUT: usize = 32;
}

/// Coset fold rows. The second row is read through the next-row openings.
pub mod fold {
    /// First row: sixteen extension values.
    pub const LEAF: usize = 0;
    /// First row: four values after two folds.
    pub const MID: usize = 48;
    /// Second row: `x^-1` and its next three squarings.
    pub const XS: usize = 0;
    /// Second row: four coins.
    pub const COINS: usize = 4;
    /// Second row: folded value.
    pub const OUT: usize = 16;
}

/// Transfer rows. Each has a header and eight memory cells.
pub mod xfer {
    /// Output pointer.
    pub const RD: usize = 0;
    /// Input pointer.
    pub const RS1: usize = 1;
    /// Parameter pointer.
    pub const RS2: usize = 2;
    /// Clock of the calling instruction.
    pub const CLK: usize = 3;
    /// Header entries shared by all rows of one call.
    pub const HEADER: usize = 4;
    /// First cell.
    pub const CELLS: usize = 8;
    /// Columns per cell.
    pub const STRIDE: usize = 7;
    /// Cells per row.
    pub const WIDTH: usize = 8;
    /// Cell: value before the access.
    pub const OLD: usize = 0;
    /// Cell: time of the previous access.
    pub const TS: usize = 3;
    /// Cell: high limb of the elapsed time.
    pub const HI: usize = 4;
    /// Cell: base value written by a Poseidon2 output transfer.
    pub const NEW: usize = 5;
    /// Folded value written by the last row of a coset fold transfer. It
    /// occupies the otherwise unused seventh cell.
    pub const FOLDED: usize = CELLS + 6 * STRIDE;
}

/// CPU rows.
pub mod cpu {
    /// Program counter.
    pub const PC: usize = 0;
    /// Program counter of the next instruction.
    pub const NEXT_PC: usize = 1;
    /// Ten one-hot opcode flags.
    pub const OP: usize = 2;
    /// Destination address.
    pub const RD: usize = 12;
    /// First source address.
    pub const RS1: usize = 13;
    /// Second source address.
    pub const RS2: usize = 14;
    /// Immediate.
    pub const IMM: usize = 15;
    /// Value at `rs1`.
    pub const A: usize = 18;
    /// Value at `rs2`.
    pub const B: usize = 21;
    /// Result.
    pub const C: usize = 24;
    /// Value replaced by the result.
    pub const OLD: usize = 27;
    /// Indirect address.
    pub const ADDR: usize = 30;
    /// Inverse of `a - b` for a taken branch.
    pub const DIFF_INV: usize = 31;
    /// Previous access times of `rs1`, `rs2`, the indirect read and the write.
    pub const TS: usize = 34;
    /// High limbs of the four elapsed times.
    pub const HI: usize = 38;
    /// Whether a conditional branch is taken.
    pub const TAKEN: usize = 42;
    /// Syscall flag for `PUBLIC_IO`.
    pub const SYS_PUB: usize = 43;
    /// Syscall flag for `HALT`.
    pub const SYS_HALT: usize = 44;
    /// Syscall flag for calls served by another chip.
    pub const SYS_BUS: usize = 45;
}

/// RAM rows, four columns per cell: final value and time of last access.
pub mod ram {
    /// Columns per cell.
    pub const STRIDE: usize = 4;
}

/// ROM rows.
pub mod rom {
    /// Sponge capacity before this row.
    pub const CAP: usize = 0;
    /// Three instructions of seven words.
    pub const WORDS: usize = 4;
    /// Three fetch counts.
    pub const MULT: usize = 25;
    /// State after the first permutation.
    pub const MID: usize = 28;
    /// State after the second permutation.
    pub const OUT: usize = 44;
}

/// Public block sizes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BlockLayout {
    /// Logarithm of the trace height.
    pub row_log: usize,
    /// Poseidon2 syscalls.
    pub n_sys: usize,
    /// Coset fold syscalls.
    pub n_fold: usize,
    /// Executed instructions.
    pub n_cpu: usize,
    /// RAM rows.
    pub n_ram: usize,
    /// Program length in instructions.
    pub n_instr: usize,
}

impl BlockLayout {
    /// Trace height.
    #[must_use]
    pub const fn rows(self) -> usize {
        1 << self.row_log
    }
    /// ROM rows.
    #[must_use]
    pub const fn n_rom(self) -> usize {
        self.n_instr.div_ceil(ROM_WIDTH)
    }
    /// Poseidon2 permutations, two per ROM row after the syscalls.
    #[must_use]
    pub const fn n_p2(self) -> usize {
        self.n_sys + 2 * self.n_rom()
    }
    /// Bits of one range-checked limb. Two limbs cover every clock value.
    #[must_use]
    pub const fn limb_bits(self) -> usize {
        (self.row_log + 2).div_ceil(2)
    }
    /// Range table rows.
    #[must_use]
    pub const fn n_range(self) -> usize {
        1 << (self.limb_bits() - RANGE_WIDTH_LOG)
    }
    /// First coset fold row.
    #[must_use]
    pub const fn fold_start(self) -> usize {
        3 * self.n_p2()
    }
    /// First Poseidon2 transfer row.
    #[must_use]
    pub const fn xp_start(self) -> usize {
        self.fold_start() + 2 * self.n_fold
    }
    /// First coset fold transfer row.
    #[must_use]
    pub const fn xf_start(self) -> usize {
        self.xp_start() + 4 * self.n_sys
    }
    /// First CPU row.
    #[must_use]
    pub const fn cpu_start(self) -> usize {
        self.xf_start() + 3 * self.n_fold
    }
    /// First RAM row.
    #[must_use]
    pub const fn ram_start(self) -> usize {
        self.cpu_start() + self.n_cpu
    }
    /// First range table row.
    #[must_use]
    pub const fn range_start(self) -> usize {
        self.ram_start() + self.n_ram
    }
    /// First ROM row.
    #[must_use]
    pub const fn rom_start(self) -> usize {
        self.range_start() + self.n_range()
    }
    /// End of the occupied rows.
    #[must_use]
    pub const fn used_rows(self) -> usize {
        self.rom_start() + self.n_rom()
    }
    /// Whether every block is in range. The sizes are untrusted, so each one
    /// is bounded before any sum is formed.
    #[must_use]
    pub const fn is_valid(self) -> bool {
        if self.row_log < MIN_ROW_LOG || self.row_log > MAX_ROW_LOG {
            return false;
        }
        let n = self.rows();
        self.n_sys <= n
            && self.n_fold <= n
            && self.n_ram <= n
            && self.n_cpu <= n
            && self.n_instr <= ROM_WIDTH * n
            && self.n_cpu > 0
            && self.n_ram > 0
            && self.n_instr > 0
            && self.used_rows() <= n
    }
}

/// Column-major position of one cell.
#[must_use]
#[inline]
pub const fn slot(row: usize, col: usize, row_log: usize) -> usize {
    row + (col << row_log)
}

/// Selector indices of [`Selectors`].
pub mod sel {
    /// The three Poseidon2 rows.
    pub const P: usize = 0;
    /// The two coset fold rows.
    pub const F: usize = 3;
    /// The four Poseidon2 transfer rows.
    pub const XP: usize = 5;
    /// The three coset fold transfer rows.
    pub const XF: usize = 9;
    /// Every CPU row.
    pub const CPU: usize = 12;
    /// The first CPU row.
    pub const CPU_FIRST: usize = 13;
    /// The last CPU row.
    pub const CPU_LAST: usize = 14;
    /// Every RAM row.
    pub const RAM: usize = 15;
    /// Every range table row.
    pub const RANGE: usize = 16;
    /// Every ROM row.
    pub const ROM: usize = 17;
    /// The first ROM row.
    pub const ROM_FIRST: usize = 18;
    /// The last ROM row.
    pub const ROM_LAST: usize = 19;
    /// Row zero.
    pub const FIRST: usize = 20;
    /// The last row of the trace.
    pub const LAST: usize = 21;
    /// The row index.
    pub const INDEX: usize = 22;
    /// Count.
    pub const COUNT: usize = 23;
}

/// Values of all public row polynomials at one point.
pub type Selectors = [Ef; sel::COUNT];

/// Selectors at a verifier point.
#[must_use]
pub fn selectors_at_point(l: BlockLayout, point: &[Ef]) -> Selectors {
    let mut s = [Ef::ZERO; sel::COUNT];
    for (j, x) in s[sel::P..sel::P + 3].iter_mut().enumerate() {
        *x = progression3(point, j, l.n_p2());
    }
    for (j, x) in s[sel::F..sel::F + 2].iter_mut().enumerate() {
        *x = progression2(point, 1, l.fold_start() + j, l.n_fold);
    }
    for (j, x) in s[sel::XP..sel::XP + 4].iter_mut().enumerate() {
        *x = progression2(point, 2, l.xp_start() + j, l.n_sys);
    }
    for (j, x) in s[sel::XF..sel::XF + 3].iter_mut().enumerate() {
        *x = progression3(point, l.xf_start() + j, l.n_fold);
    }
    s[sel::CPU] = range(point, l.cpu_start(), l.ram_start());
    s[sel::CPU_FIRST] = indicator(point, l.cpu_start());
    s[sel::CPU_LAST] = indicator(point, l.ram_start() - 1);
    s[sel::RAM] = range(point, l.ram_start(), l.range_start());
    s[sel::RANGE] = range(point, l.range_start(), l.rom_start());
    s[sel::ROM] = range(point, l.rom_start(), l.used_rows());
    s[sel::ROM_FIRST] = indicator(point, l.rom_start());
    s[sel::ROM_LAST] = indicator(point, l.used_rows() - 1);
    s[sel::FIRST] = indicator(point, 0);
    s[sel::LAST] = indicator(point, l.rows() - 1);
    s[sel::INDEX] = index(point);
    s
}

/// Selectors at one row.
#[must_use]
pub fn selectors_at_row(l: BlockLayout, row: usize) -> Selectors {
    let mut s = [Ef::ZERO; sel::COUNT];
    if row < l.fold_start() {
        s[sel::P + row % 3] = Ef::ONE;
    } else if row < l.xp_start() {
        s[sel::F + (row - l.fold_start()) % 2] = Ef::ONE;
    } else if row < l.xf_start() {
        s[sel::XP + (row - l.xp_start()) % 4] = Ef::ONE;
    } else if row < l.cpu_start() {
        s[sel::XF + (row - l.xf_start()) % 3] = Ef::ONE;
    } else if row < l.ram_start() {
        s[sel::CPU] = Ef::ONE;
    } else if row < l.range_start() {
        s[sel::RAM] = Ef::ONE;
    } else if row < l.rom_start() {
        s[sel::RANGE] = Ef::ONE;
    } else if row < l.used_rows() {
        s[sel::ROM] = Ef::ONE;
    }
    for (i, at) in [
        (sel::CPU_FIRST, l.cpu_start()),
        (sel::CPU_LAST, l.ram_start() - 1),
        (sel::ROM_FIRST, l.rom_start()),
        (sel::ROM_LAST, l.used_rows() - 1),
        (sel::FIRST, 0),
        (sel::LAST, l.rows() - 1),
    ] {
        if row == at {
            s[i] = Ef::ONE;
        }
    }
    s[sel::INDEX] = Ef::from_u64(row as u64);
    s
}

/// The row index as a multilinear polynomial.
fn index(point: &[Ef]) -> Ef {
    point.iter().rev().fold(Ef::ZERO, |v, &r| v.double() + r)
}

/// Indicator of one row.
fn indicator(point: &[Ef], row: usize) -> Ef {
    point.iter().enumerate().fold(Ef::ONE, |v, (b, &r)| {
        v * if row >> b & 1 == 1 { r } else { Ef::ONE - r }
    })
}

/// Indicator of the rows below `end`.
fn prefix(point: &[Ef], end: usize) -> Ef {
    if end >> point.len() != 0 {
        return Ef::ONE;
    }
    point.iter().enumerate().fold(Ef::ZERO, |v, (b, &r)| {
        if end >> b & 1 == 1 {
            Ef::ONE - r + r * v
        } else {
            (Ef::ONE - r) * v
        }
    })
}

/// Indicator of the rows from `start` below `end`.
fn range(point: &[Ef], start: usize, end: usize) -> Ef {
    if start >= end {
        return Ef::ZERO;
    }
    prefix(point, end) - prefix(point, start)
}

/// Indicator of `count` rows from `start` with step `2^bits`.
fn progression2(point: &[Ef], bits: usize, start: usize, count: usize) -> Ef {
    let (low, high) = point.split_at(bits);
    let first = start >> bits;
    indicator(low, start & ((1 << bits) - 1)) * range(high, first, first + count)
}

/// Indicator of `count` rows from `start` with step three.
fn progression3(point: &[Ef], start: usize, count: usize) -> Ef {
    if count == 0 {
        return Ef::ZERO;
    }
    let residue = start % 3;
    prefix3(point, start + 3 * (count - 1) + 1, residue) - prefix3(point, start, residue)
}

/// Indicator of the rows below `end` congruent to `residue` modulo three.
fn prefix3(point: &[Ef], end: usize, residue: usize) -> Ef {
    // After `b` low bits, `all[r]` covers every value congruent to `r` and
    // `below[r]` only those smaller than the low bits of `end`.
    let mut all = [Ef::ONE, Ef::ZERO, Ef::ZERO];
    let mut below = [Ef::ZERO; 3];
    let mut weight = 1;
    for (b, &r) in point.iter().enumerate() {
        let zero = Ef::ONE - r;
        let bit = end >> b & 1 == 1;
        let shifted = |v: &[Ef; 3], i: usize| v[(i + 3 - weight) % 3];
        below = core::array::from_fn(|i| {
            if bit {
                zero * all[i] + r * shifted(&below, i)
            } else {
                zero * below[i]
            }
        });
        all = core::array::from_fn(|i| zero * all[i] + r * shifted(&all, i));
        weight = 2 * weight % 3;
    }
    if end >> point.len() == 0 {
        below[residue]
    } else {
        all[residue]
    }
}

/// Small integers as extension elements.
#[must_use]
pub(crate) fn small(x: usize) -> Fp {
    Fp::from_u64(x as u64)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn point(n: usize) -> [Ef; MAX_ROW_LOG] {
        core::array::from_fn(|i| {
            if i < n {
                Ef([small(i * 17 + 3), small(i * 29 + 5), small(i * 41 + 7)])
            } else {
                Ef::ZERO
            }
        })
    }

    #[test]
    fn closed_forms_match_the_rows() {
        let layouts = [
            (8, 0, 0, 1, 1, 1),
            (8, 3, 2, 17, 2, 10),
            (8, 1, 7, 33, 3, 31),
            (9, 11, 5, 101, 7, 40),
            (10, 20, 9, 400, 20, 61),
        ];
        for (row_log, n_sys, n_fold, n_cpu, n_ram, n_instr) in layouts {
            let l = BlockLayout {
                row_log,
                n_sys,
                n_fold,
                n_cpu,
                n_ram,
                n_instr,
            };
            assert!(l.is_valid());
            let p = &point(row_log)[..row_log];
            let mut want = [Ef::ZERO; sel::COUNT];
            for row in 0..l.rows() {
                let e = indicator(p, row);
                for (w, v) in want.iter_mut().zip(selectors_at_row(l, row)) {
                    *w += e * v;
                }
            }
            assert_eq!(selectors_at_point(l, p), want);
        }
    }

    #[test]
    fn full_and_oversized_layouts() {
        // A block may end exactly at the last row.
        let mut l = BlockLayout {
            row_log: 8,
            n_sys: 0,
            n_fold: 0,
            n_cpu: 1,
            n_ram: 1,
            n_instr: 1,
        };
        l.n_cpu += l.rows() - l.used_rows();
        assert!(l.is_valid());
        assert_eq!(l.used_rows(), l.rows());
        let p = &point(8)[..8];
        let mut want = [Ef::ZERO; sel::COUNT];
        for row in 0..l.rows() {
            let e = indicator(p, row);
            for (w, v) in want.iter_mut().zip(selectors_at_row(l, row)) {
                *w += e * v;
            }
        }
        assert_eq!(selectors_at_point(l, p), want);
        l.n_cpu += 1;
        assert!(!l.is_valid());
        for size in [usize::MAX, usize::MAX / 3 + 1, 1 << 31] {
            for i in 0..5 {
                let mut bad = l;
                *[
                    &mut bad.n_sys,
                    &mut bad.n_fold,
                    &mut bad.n_cpu,
                    &mut bad.n_ram,
                    &mut bad.n_instr,
                ][i] = size;
                assert!(!bad.is_valid());
            }
        }
    }

    #[test]
    fn limbs_cover_the_clock() {
        for row_log in MIN_ROW_LOG..=MAX_ROW_LOG {
            let l = BlockLayout {
                row_log,
                n_sys: 0,
                n_fold: 0,
                n_cpu: 1,
                n_ram: 1,
                n_instr: 1,
            };
            assert!(2 * l.limb_bits() >= row_log + 2);
            assert!(l.limb_bits() >= RANGE_WIDTH_LOG);
        }
    }
}
