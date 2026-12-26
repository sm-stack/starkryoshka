//! Multilinear extensions of arithmetic progressions of rows, as in the
//! frozen Stage B, over twelve row variables.
use crate::layout::{ROW_LOG, ROWS, sel, selectors};
use starkryoshka_field::Ef;

// Sum of eq(r, y) over y < x with y = res mod m, for m in {2, 3}.
fn prefix(r: &[Ef; ROW_LOG], table: &[[Ef; 3]; ROW_LOG + 1], x: usize, m: usize, res: usize) -> Ef {
    if x >= ROWS {
        return table[ROW_LOG][res];
    }
    let mut total = Ef::ZERO;
    let mut fixed = Ef::ONE;
    for j in (0..ROW_LOG).rev() {
        if x >> j & 1 == 1 {
            let high = (x >> (j + 1)) << (j + 1);
            total += fixed * (Ef::ONE - r[j]) * table[j][(res + m - high % m) % m];
            fixed *= r[j];
        } else {
            fixed *= Ef::ONE - r[j];
        }
    }
    total
}

// Sum of eq over the low j coordinates, by residue of the low bits.
fn residues(r: &[Ef; ROW_LOG], m: usize) -> [[Ef; 3]; ROW_LOG + 1] {
    let mut t = [[Ef::ZERO; 3]; ROW_LOG + 1];
    t[0][0] = Ef::ONE;
    for j in 0..ROW_LOG {
        let bit = (1usize << j) % m;
        for s in 0..m {
            t[j + 1][s] = (Ef::ONE - r[j]) * t[j][s] + r[j] * t[j][(s + m - bit) % m];
        }
    }
    t
}

/// Evaluate every selector at a row point, least significant bit first.
#[must_use]
pub fn evaluate(r: &[Ef; ROW_LOG]) -> [Ef; sel::COUNT] {
    let tables = [residues(r, 2), residues(r, 3)];
    selectors().map(|(start, step, count)| {
        let t = &tables[step - 2];
        let res = start % step;
        prefix(r, t, start + step * count, step, res) - prefix(r, t, start, step, res)
    })
}

/// Whether a row belongs to a selector.
#[must_use]
pub fn contains((start, step, count): (usize, usize, usize), row: usize) -> bool {
    row >= start && row < start + step * count && (row - start).is_multiple_of(step)
}
