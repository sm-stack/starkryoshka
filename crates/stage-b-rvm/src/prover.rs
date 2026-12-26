//! Zerocheck prover and the outer proof.
use crate::{
    DEGREE, Error, Publics, ROUNDS, Result, TARGET_BYTES,
    air::{Consts, evaluate},
    claims::{self, Pattern, Sink},
    layout::{COLS, NEXT, OPENINGS, ROWS, SHIFT, SIZE, sel, selectors, slot},
    native,
    script::Positions,
    select,
    trace::build,
    verifier::{Kernel, Outer},
};
use rayon::prelude::*;
use starkryoshka_adapter_common::PublicInputs;
use starkryoshka_beep as beep;
use starkryoshka_field::{Ef, Fp};
use starkryoshka_rvm::{Key, proof::public_words};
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

// Monomial coefficients from values at 0..=d.
fn interpolate(v: &mut [Ef]) -> Result<()> {
    let d = v.len() - 1;
    for i in 1..=d {
        let inverse = Fp::from_u64(i as u64).inv().ok_or(Error::Relation)?;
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
fn eq_table(point: &[Ef]) -> Vec<Ef> {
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

fn zerocheck(
    table: &[Fp],
    consts: &Consts,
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
        interpolate(&mut c)?;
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

/// An outer proof with its public values.
pub struct Proved {
    /// Proof bytes.
    pub bytes: Vec<u8>,
    /// The published RVM values.
    pub publics: Publics,
}

/// Verify an RVM core proof, assign its trace and prove it.
///
/// # Errors
/// Rejects an unsupported key, an invalid inner proof and failed openings.
pub fn prove(
    params: beep::Params,
    key: &Key,
    public: PublicInputs,
    inner: &[u8],
) -> Result<Proved> {
    starkryoshka_rvm::verify(key, public, inner)?;
    let witness = build(key, public, inner)?;
    let p = witness.publics;
    let words = public_words(public)?;
    let replay = native::replay(key, &words, &p)?;
    let oracle = beep::Committed::<KH, { Outer::K0 }>::new(params, &witness.table)?;
    let root = oracle.root();
    let mut raw = Vec::with_capacity(Publics::LEN);
    p.encode(&mut raw);
    let mut t = Outer::transcript(&params, public, &root, &raw)?;
    let (deep, y0) = oracle.deep(&mut t)?;
    let (alpha, rho) = Outer::challenges(&mut t)?;
    let consts = Consts::new(p.coins, p.roots);
    let mut j = 0u32;
    let z = zerocheck(&witness.table, &consts, alpha, &rho, |msg| {
        t.absorb_fields(b"round", j, msg)?;
        let r = t.challenge_field(b"coin", j)?;
        j += 1;
        Ok(r)
    })?;
    t.absorb_fields(b"stage-b-rvm/opening", 0, &z.openings)?;
    let delta = t.challenge_field(b"delta", 0)?;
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
    claims::emit(&Positions::new(), &replay, &p, power, delta, &mut dense);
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
    let target = TARGET_BYTES.saturating_sub(out.len());
    out.extend(oracle.open_within(&mut t, &deep, &weights, value, target)?);
    Ok(Proved {
        bytes: out,
        publics: p,
    })
}
