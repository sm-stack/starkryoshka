//! Construct the n17 table and prove its zerocheck and batched claims.
use crate::{
    DEGREE, Error, MAX_BYTES, PRODUCTION, ROUNDS, Replay, Result,
    air::evaluate,
    claims::{self, Pattern, Sink},
    layout::{COLS, NEXT, OPENINGS, ROWS, SHIFT, SIZE, sel, selectors, slot},
    reduce, select,
    trace::build,
    verifier::{Kernel, Outer},
};
use rayon::prelude::*;
use starkryoshka_adapter_common::PublicInputs;
use starkryoshka_beep::{self as beep, recursive::PUBLIC};
use starkryoshka_field::{Ef, Fp};
use starkryoshka_rvm::poly::{eq_table, interpolate};
use starkryoshka_transcript::Keccak256Hasher as KH;
const WIDTH: usize = COLS + NEXT.len() + SHIFT.len() + sel::COUNT;

/// Round messages, the point and the openings at that point.
struct Zerocheck {
    messages: Vec<[Ef; DEGREE]>,
    point: [Ef; ROUNDS],
    openings: [Ef; OPENINGS],
}

type Split = (
    [Ef; COLS],
    [Ef; NEXT.len()],
    [Ef; SHIFT.len()],
    [Ef; sel::COUNT],
);

fn split(row: &[Ef]) -> Split {
    let cur = core::array::from_fn(|i| row[i]);
    let next = core::array::from_fn(|i| row[COLS + i]);
    let shift = core::array::from_fn(|i| row[COLS + NEXT.len() + i]);
    let s = core::array::from_fn(|i| row[OPENINGS + i]);
    (cur, next, shift, s)
}

fn zerocheck(
    table: &[Fp],
    consts: &[[Fp; 4]; 2],
    alpha: Ef,
    rho: &[Ef; ROUNDS],
    mut coin: impl FnMut(&[Ef; DEGREE]) -> Result<Ef>,
) -> Result<Zerocheck> {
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
    for ap in selectors() {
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
            return Err(Error::Relation);
        }
        let mut c = values;
        interpolate(&mut c).ok_or(Error::Relation)?;
        let message: [Ef; DEGREE] = core::array::from_fn(|k| c[k + 1]);
        let r = coin(&message)?;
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
        return Err(Error::Relation);
    }
    let mut openings = [Ef::ZERO; OPENINGS];
    openings.copy_from_slice(&row[..OPENINGS]);
    Ok(Zerocheck {
        messages,
        point,
        openings,
    })
}

struct Dense<'a>(&'a mut [Ef], Ef);
impl Sink for Dense<'_> {
    fn term(&mut self, row: usize, pattern: Pattern, coef: Ef) {
        pattern.each(|col, w| self.0[slot(row, col)] += coef * w);
    }
    fn value(&mut self, v: Ef) {
        self.1 += v;
    }
}

/// Check the core proof, then wrap its private tape in the n17 proof.
///
/// # Errors
/// Reject an invalid machine, unauthenticated tape or failed BEEP opening.
pub fn prove(public: PublicInputs, inner: &[u8]) -> Result<Vec<u8>> {
    wrap(crate::Mode::B1, public, inner)
}

pub(super) fn wrap(mode: crate::Mode, public: PublicInputs, inner: &[u8]) -> Result<Vec<u8>> {
    let (raw, tape) = inner.split_at_checked(PUBLIC).ok_or(Error::Encoding)?;
    let p = reduce(public, raw)?;
    let replay = Replay::new(mode, public, &p)?;
    let table = build(&p, &replay, tape)?;
    let oracle = beep::Committed::<KH>::new(PRODUCTION, &table)?;
    let root = oracle.root();
    let mut t = Outer::transcript(mode, public, &root, raw)?;
    let (deep, y0) = oracle.deep(&mut t)?;
    let (alpha, rho) = Outer::challenges(&mut t)?;

    let mut j = 0u32;
    let z = zerocheck(&table, &p.roots, alpha, &rho, |msg| {
        t.absorb_fields(b"round", j, msg)?;
        let r = t.challenge_field(b"coin", j)?;
        j += 1;
        Ok(r)
    })?;
    t.absorb_fields(b"stage-b-rvm/opening", 0, &z.openings)?;
    let (delta, group) = Outer::batching(mode, &mut t)?;
    let eq = eq_table(&z.point);
    let mut weights = vec![Ef::ZERO; SIZE];
    let mut value = Ef::ZERO;
    let mut power = Ef::ONE;
    for ((col, k), &x) in Kernel::offsets().zip(&z.openings) {
        for row in k..eq.len() {
            weights[slot(row, col)] += power * eq[row - k];
        }
        value += power * x;
        power *= delta;
    }
    let mut dense = Dense(&mut weights, Ef::ZERO);
    claims::emit(&replay, &p, power, delta, group, &mut dense);
    value += dense.1;
    let mut out = root.to_vec();
    out.extend(raw);
    out.extend(y0);
    for m in &z.messages {
        for x in m {
            out.extend(x.to_be_bytes());
        }
    }
    for x in &z.openings {
        out.extend(x.to_be_bytes());
    }

    out.extend(match mode {
        crate::Mode::B1 => oracle.open(&mut t, &deep, &weights, value)?,
        crate::Mode::Fixed => oracle.open_folded(&mut t, &deep, &weights, value)?,
    });
    if out.len() >= MAX_BYTES {
        return Err(Error::Encoding);
    }
    Ok(out)
}
