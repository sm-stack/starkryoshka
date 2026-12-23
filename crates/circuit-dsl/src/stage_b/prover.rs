//! Zerocheck prover with the row equality factored out of every round.
use super::{
    DEGREE, Invalid, ROUNDS,
    air::{Consts, evaluate},
    layout::{COLS, NEXT, OPENINGS, ROWS, SHIFT, Shape, sel, slot},
    select,
};
use rayon::prelude::*;
use starkryoshka_field::{Ef, Fp};

/// Round messages, the point and the openings at that point.
pub struct Zerocheck {
    /// Coefficients one to eight of each round polynomial.
    pub messages: Vec<[Ef; DEGREE]>,
    /// Folding point, least significant row bit first.
    pub point: [Ef; ROUNDS],
    /// Current-row, next-row and shifted openings.
    pub openings: [Ef; OPENINGS],
}

const WIDTH: usize = COLS + NEXT.len() + SHIFT.len() + sel::COUNT;

fn split(row: &[Ef]) -> ([Ef; COLS], [Ef; 20], [Ef; 5], [Ef; sel::COUNT]) {
    let cur = core::array::from_fn(|i| row[i]);
    let next = core::array::from_fn(|i| row[COLS + i]);
    let shift = core::array::from_fn(|i| row[COLS + 20 + i]);
    let s = core::array::from_fn(|i| row[COLS + 25 + i]);
    (cur, next, shift, s)
}

// Monomial coefficients from values at 0..=d.
fn interpolate(v: &mut [Ef]) -> Result<(), Invalid> {
    let d = v.len() - 1;
    for i in 1..=d {
        let inverse = Fp::from_u64(i as u64).inv().ok_or(Invalid)?;
        for j in (i..=d).rev() {
            v[j] = (v[j] - v[j - 1]) * inverse;
        }
    }
    for i in (0..d).rev() {
        let node = Fp::from_u64(i as u64);
        for j in i..d {
            let high = v[j + 1];
            v[j] -= high * node;
        }
    }
    Ok(())
}

/// Dense equality table, low coordinate first.
#[must_use]
pub fn eq_table(point: &[Ef]) -> Vec<Ef> {
    let mut t = vec![Ef::ZERO; 1 << point.len()];
    t[0] = Ef::ONE;
    let mut size = 1;
    for &x in point {
        for i in 0..size {
            let e = t[i] * x;
            t[i + size] = e;
            t[i] -= e;
        }
        size *= 2;
    }
    t
}

/// Prove that every batched row constraint vanishes.
/// # Errors
/// Rejects an unsatisfied table or a zero equality coordinate.
pub fn prove_zerocheck(
    table: &[Fp],
    shape: &Shape,
    consts: &Consts,
    alpha: Ef,
    rho: &[Ef; ROUNDS],
    mut coin: impl FnMut(&[Ef; DEGREE]) -> Ef,
) -> Result<Zerocheck, Invalid> {
    let selectors = shape.selectors();
    let get = |row: usize, col: usize| -> Ef {
        if row < ROWS {
            Ef::from_base(table[slot(row, col)])
        } else {
            Ef::ZERO
        }
    };
    let mut cols: Vec<Vec<Ef>> = Vec::with_capacity(WIDTH);
    for c in 0..COLS {
        cols.push((0..ROWS).map(|row| get(row, c)).collect());
    }
    for &c in &NEXT {
        cols.push((0..ROWS).map(|row| get(row + 1, c)).collect());
    }
    for &c in &SHIFT {
        cols.push((0..ROWS).map(|row| get(row + 3, c)).collect());
    }
    for &ap in &selectors {
        cols.push(
            (0..ROWS)
                .map(|row| Ef::from_u64(u64::from(select::contains(ap, row))))
                .collect(),
        );
    }
    let mut claim = Ef::ZERO;
    let mut messages = Vec::with_capacity(ROUNDS);
    let mut point = [Ef::ZERO; ROUNDS];
    for j in 0..ROUNDS {
        let half = cols[0].len() / 2;
        let weights = eq_table(&rho[j + 1..]);
        let values = (0..half)
            .into_par_iter()
            .with_min_len(8)
            .map(|i| {
                let mut row = [Ef::ZERO; WIDTH];
                let mut out = [Ef::ZERO; DEGREE + 1];
                for (x, o) in out.iter_mut().enumerate() {
                    let x = Ef::from_u64(x as u64);
                    for (cell, col) in row.iter_mut().zip(&cols) {
                        *cell = col[2 * i] + x * (col[2 * i + 1] - col[2 * i]);
                    }
                    let (cur, next, shift, s) = split(&row);
                    *o = weights[i] * evaluate(&cur, &next, &shift, &s, consts, alpha);
                }
                out
            })
            .reduce(
                || [Ef::ZERO; DEGREE + 1],
                |mut a, b| {
                    for (x, y) in a.iter_mut().zip(b) {
                        *x += y;
                    }
                    a
                },
            );
        if (Ef::ONE - rho[j]) * values[0] + rho[j] * values[1] != claim {
            return Err(Invalid);
        }
        let mut c = values;
        interpolate(&mut c)?;
        let message: [Ef; DEGREE] = core::array::from_fn(|k| c[k + 1]);
        let r = coin(&message);
        claim = c.iter().rev().fold(Ef::ZERO, |acc, &x| acc * r + x);
        messages.push(message);
        point[j] = r;
        cols.par_iter_mut().for_each(|col| {
            for i in 0..half {
                col[i] = col[2 * i] + r * (col[2 * i + 1] - col[2 * i]);
            }
            col.truncate(half);
        });
    }
    let row: Vec<Ef> = cols.iter().map(|c| c[0]).collect();
    let (cur, next, shift, s) = split(&row);
    if evaluate(&cur, &next, &shift, &s, consts, alpha) != claim {
        return Err(Invalid);
    }
    let mut openings = [Ef::ZERO; OPENINGS];
    openings.copy_from_slice(&row[..OPENINGS]);
    Ok(Zerocheck {
        messages,
        point,
        openings,
    })
}
