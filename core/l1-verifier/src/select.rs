//! Multilinear extensions of arithmetic progressions of rows, as in the
//! frozen L1 verifier, over eleven row variables.
use crate::layout::{ROW_LOG, ROWS, sel, selectors};
use starkryoshka_field::Ef;

// Sum of eq(r, y) over y < x with y = res mod 3.
fn prefix(r: &[Ef; ROW_LOG], table: &[[Ef; 3]; ROW_LOG + 1], x: usize, res: usize) -> Ef {
    if x >= ROWS {
        return table[ROW_LOG][res];
    }
    let mut total = Ef::ZERO;
    let mut fixed = Ef::ONE;
    for j in (0..ROW_LOG).rev() {
        if x >> j & 1 == 1 {
            let high = (x >> (j + 1)) << (j + 1);
            total += fixed * (Ef::ONE - r[j]) * table[j][(res + 3 - high % 3) % 3];
            fixed *= r[j];
        } else {
            fixed *= Ef::ONE - r[j];
        }
    }
    total
}

// Sum of eq over the low j coordinates, by residue of the low bits.
fn residues(r: &[Ef; ROW_LOG]) -> [[Ef; 3]; ROW_LOG + 1] {
    let mut t = [[Ef::ZERO; 3]; ROW_LOG + 1];
    t[0][0] = Ef::ONE;
    for j in 0..ROW_LOG {
        let bit = (1usize << j) % 3;
        for s in 0..3 {
            t[j + 1][s] = (Ef::ONE - r[j]) * t[j][s] + r[j] * t[j][(s + 3 - bit) % 3];
        }
    }
    t
}

/// Evaluate every selector at a row point, least significant bit first.
#[must_use]
pub fn evaluate(r: &[Ef; ROW_LOG]) -> [Ef; sel::COUNT] {
    let table = residues(r);
    selectors().map(|(start, step, count)| {
        debug_assert_eq!(step, 3);
        let res = start % step;
        prefix(r, &table, start + step * count, res) - prefix(r, &table, start, res)
    })
}

/// Whether a row belongs to a selector.
#[cfg(any(test, feature = "prover"))]
#[must_use]
pub fn contains((start, step, count): (usize, usize, usize), row: usize) -> bool {
    row >= start && row < start + step * count && (row - start).is_multiple_of(step)
}
