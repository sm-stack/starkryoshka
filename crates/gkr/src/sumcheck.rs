//! Sumcheck of degree two, three, four, six or eight. Each round sends the
//! monomial coefficients of its polynomial except the linear one, which
//! follows from the incoming Boolean sum. Verifiers need only Horner's rule.
#[cfg(feature = "prover")]
use super::lerp;
use super::{
    Config, Ef, Error, GkrVerifier, Mask, Point, Reader, Reduction, Result, Session, Suite, small,
};
use starkryoshka_transcript::protocol::Coins as _;

pub(super) fn shape(n: usize, degree: usize) -> super::Shape {
    super::Shape {
        first: n,
        last: n,
        degree,
    }
}

pub(crate) struct Round {
    claim: Ef,
    rho: Ef,
    sum: Ef,
    d: usize,
    point: Point,
}
impl Round {
    pub fn check(self, value: Ef, terminal: Ef) -> Result<()> {
        if self.claim != terminal + self.rho * value {
            return Err(Error::Relation);
        }
        Ok(())
    }
}
impl<H: Suite> Session<H> {
    fn begin(&mut self, n: usize, d: usize, mut claim: Ef, sum: Ef) -> Result<Round> {
        let mut rho = Ef::ZERO;
        if self.private && n != 0 {
            self.t.absorb_field(b"mask-sum", small(n), sum)?;
            rho = self.t.challenge_field(b"rho", small(n))?;
            if rho == Ef::ZERO {
                return Err(Error::Challenge);
            }
            claim += rho * sum;
        }
        Ok(Round {
            claim,
            rho,
            sum,
            d,
            point: Point::default(),
        })
    }
    fn step(&mut self, state: &mut Round, message: &[Ef]) -> Result<Ef> {
        let j = small(state.point.n);
        self.t.absorb_fields(b"round", j, message)?;
        let r = self.t.challenge_field(b"coin", j)?;
        let (&constant, high) = message.split_first().ok_or(Error::Shape)?;
        let linear = state.claim - constant.double() - high.iter().copied().sum::<Ef>();
        let tail = high.iter().rev().fold(Ef::ZERO, |v, &c| (v + c) * r);
        state.claim = (tail + linear) * r + constant;
        state.point.x[state.point.n] = r;
        state.point.n += 1;
        Ok(r)
    }
    fn end(&mut self, state: Round, value: Ef, values: &[Ef], terminal: Ef) -> Result<Point> {
        let point = state.point;
        if state.rho != Ef::ZERO {
            self.t.absorb_field(b"mask-eval", small(point.n), value)?;
            self.masks[self.count] = Mask {
                point,
                d: state.d,
                sum: state.sum,
                value,
            };
            self.count += 1;
        }
        self.t.absorb_fields(b"terminal", small(point.n), values)?;
        state.check(value, terminal)?;
        Ok(point)
    }
    pub(super) fn verify_rounds(
        &mut self,
        input: &mut Reader,
        n: usize,
        d: usize,
        claim: Ef,
        values: &mut [Ef],
        f: impl FnOnce(&[Ef], &[Ef]) -> Ef,
    ) -> Result<Point> {
        let private = self.private && n != 0;
        let mut mask = [Ef::ZERO];
        if private {
            input.fields(&mut mask)?;
        }
        let mut state = self.begin(n, d, claim, mask[0])?;
        let mut message = [Ef::ZERO; 8];
        for _ in 0..n {
            input.fields(&mut message[..d])?;
            let _ = self.step(&mut state, &message[..d])?;
        }
        if private {
            input.fields(&mut mask)?;
        }
        input.fields(values)?;
        let terminal = f(state.point.slice(), values);
        self.end(state, mask[0], values, terminal)
    }
}
impl<H: Suite> GkrVerifier<H> {
    /// Reduce a product sum to evaluations of its factors.
    ///
    /// # Errors
    /// Rejects bad degree, framing, mask encoding or terminal identity.
    pub fn verify_sumcheck(
        c: Config<H::Digest>,
        d: u8,
        claim: Ef,
        proof: &[u8],
    ) -> Result<Reduction<H::Digest>> {
        if !matches!(d, 2 | 3 | 4 | 6 | 8) {
            return Err(Error::Shape);
        }
        let mut input = Reader(proof);
        let n = usize::from(c.n);
        let shape = shape(n, d.into());
        c.validate(shape)?;
        let mut st = Session::<H>::new(c, 1, d, &[])?;
        st.t.absorb_field(b"sum", 0, claim)?;
        let values = &mut [Ef::ZERO; 8][..usize::from(d)];
        let point = st.verify_rounds(&mut input, n, d.into(), claim, values, |_, v| {
            v.iter().copied().product()
        })?;
        let result = st.reduce(&point, values)?;
        st.finish(&input, shape, result)
    }
}

#[cfg(feature = "prover")]
use super::{Proof, prover::Writer};
#[cfg(feature = "prover")]
use rayon::prelude::*;
// Interpolate values at 0..=d in place, through Newton's divided differences.
#[cfg(feature = "prover")]
fn interpolate(v: &mut [Ef]) -> Result<()> {
    let d = v.len() - 1;
    for i in 1..=d {
        let inverse = starkryoshka_field::Fp::from_u64(i as u64)
            .inv()
            .ok_or(Error::Shape)?;
        for j in (i..=d).rev() {
            v[j] = (v[j] - v[j - 1]) * inverse;
        }
    }
    for i in (0..d).rev() {
        let node = starkryoshka_field::Fp::from_u64(i as u64);
        for j in i..d {
            let high = v[j + 1];
            v[j] -= high * node;
        }
    }
    Ok(())
}
#[cfg(feature = "prover")]
fn eval(coeff: &[Ef], x: Ef) -> Ef {
    x * coeff.iter().rev().fold(Ef::ZERO, |acc, &c| acc * x + c)
}
#[cfg(feature = "prover")]
impl<H: Suite> Session<H> {
    // Last column, when present, is the public equality weight.
    pub(super) fn prove_rounds(
        &mut self,
        out: &mut Writer,
        mut cols: Vec<Vec<Ef>>,
        d: usize,
        claim: Ef,
        weighted: bool,
        f: impl Fn(&[Ef]) -> Ef + Sync,
    ) -> Result<(Point, Vec<Ef>)> {
        let n = cols[0].len().trailing_zeros() as usize;
        let width = cols.len() - usize::from(weighted);
        let private = self.private && n != 0;
        let coeff = out.next_mask(if private { 1 + d * n } else { 0 })?.to_vec();
        let mut prefix = coeff.first().copied().unwrap_or_default();
        let mut tail: Ef = coeff.iter().skip(1).copied().sum();
        let sum = if private {
            (prefix.double() + tail) * Ef::from_u64(1 << (n - 1))
        } else {
            Ef::ZERO
        };
        if private {
            out.fields(&[sum]);
        }
        let mut state = self.begin(n, d, claim, sum)?;
        let mut row = vec![Ef::ZERO; cols.len()];
        let relation = |r: &[Ef]| f(&r[..width]) * if weighted { r[width] } else { Ef::ONE };
        for j in 0..n {
            let terms = if private {
                &coeff[1 + j * d..=(j + 1) * d]
            } else {
                &[]
            };
            tail -= terms.iter().copied().sum::<Ef>();
            let rows = cols[0].len() / 2;
            let mut values = [Ef::ZERO; 9];
            let future = if rows == 1 {
                Ef::ZERO
            } else {
                Ef::from_u64((rows / 2) as u64) * tail
            };
            for (i, v) in values.iter_mut().enumerate().take(d + 1) {
                if i == 1 {
                    continue;
                }
                let x = Ef::from_u64(i as u64);
                let sum: Ef = (0..rows)
                    .into_par_iter()
                    .with_min_len(256)
                    .map_init(
                        || vec![Ef::ZERO; cols.len()],
                        |row, i| {
                            for (cell, col) in row.iter_mut().zip(&cols) {
                                *cell = lerp(col[2 * i], col[2 * i + 1], x);
                            }
                            relation(row)
                        },
                    )
                    .reduce(|| Ef::ZERO, core::ops::Add::add);
                *v = sum
                    + state.rho * (Ef::from_u64(rows as u64) * (prefix + eval(terms, x)) + future);
            }
            values[1] = state.claim - values[0];
            interpolate(&mut values[..=d])?;
            // Drop the linear coefficient.
            values.copy_within(2..=d, 1);
            let message = &values[..d];
            out.fields(message);
            let coin = self.step(&mut state, message)?;
            prefix += eval(terms, coin);
            cols.par_iter_mut().for_each(|col| {
                for i in 0..rows {
                    col[i] = lerp(col[2 * i], col[2 * i + 1], coin);
                }
                col.truncate(rows);
            });
        }
        for (v, col) in row.iter_mut().zip(cols) {
            *v = col[0];
        }
        let terminal = relation(&row);
        row.truncate(width);
        if private {
            out.fields(&[prefix]);
        }
        out.fields(&row);
        Ok((self.end(state, prefix, &row, terminal)?, row))
    }
}
/// Prove a sum of products of two, three, four, six or eight multilinear factors.
///
/// # Errors
/// Fails for invalid inputs, false sum, entropy or PCS errors.
#[cfg(feature = "prover")]
pub fn prove<H: Suite>(
    c: Config<H::Digest>,
    columns: &[&[Ef]],
    claim: Ef,
    masks: super::ProverMasks,
) -> Result<Proof> {
    let d = columns.len();
    if !matches!(d, 2 | 3 | 4 | 6 | 8) {
        return Err(Error::Shape);
    }
    let mut out = super::prover::Writer::new(c, masks, shape(c.n.into(), d))?;
    let mut st = Session::<H>::new(c, 1, u8::try_from(d).map_err(|_| Error::Shape)?, &[])?;
    st.t.absorb_field(b"sum", 0, claim)?;
    let cols = super::prover::columns(c, columns)?;
    st.prove_rounds(&mut out, cols, d, claim, false, |v| {
        v.iter().copied().product()
    })?;
    out.finish(st)
}
