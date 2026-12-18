//! Degree-two, degree-three and degree-six sumcheck. Standalone instances sum a
//! product of two, three or six multilinear columns.
use super::{
    Config, Error, Fp, GkrVerifier, Mask, Point, Reader, Reduction, Result, Session, Suite, lerp,
    small,
};
use starkryoshka_transcript::protocol::Coins as _;

pub(crate) struct Round {
    claim: Fp,
    rho: Fp,
    sum: Fp,
    d: usize,
    point: Point,
}
impl Round {
    pub fn check(self, value: Fp, terminal: Fp) -> Result<()> {
        if self.claim != terminal + self.rho * value {
            return Err(Error::Relation);
        }
        Ok(())
    }
}
impl<H: Suite> Session<H> {
    fn begin(&mut self, n: usize, d: usize, mut claim: Fp, sum: Fp) -> Result<Round> {
        let mut rho = Fp::ZERO;
        if self.private && n != 0 {
            self.t.absorb_field(b"mask-sum", small(n), sum)?;
            rho = self.t.challenge_field(b"rho", small(n))?;
            if rho == Fp::ZERO {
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
    fn step(&mut self, state: &mut Round, message: &[Fp]) -> Result<Fp> {
        let j = small(state.point.n);
        self.t.absorb_fields(b"round", j, message)?;
        let r = self.t.challenge_field(b"coin", j)?;
        // Newton forward differences at 0,1,2,3.
        let a = message[0];
        let b = state.claim - a;
        let second = message[1] - b.double() + a;
        let rr = r * (r - Fp::ONE);
        let half = Fp::from_canonical_limbs([1, 0, 0x3000_0000_0000_0000]).ok_or(Error::Shape)?;
        state.claim = lerp(a, b, r) + rr * half * second;
        if state.d == 3 {
            let sixth =
                Fp::from_canonical_limbs([1, 0, 0x5000_0000_0000_0000]).ok_or(Error::Shape)?;
            state.claim +=
                rr * (r - Fp::TWO) * sixth * (message[2] - message[1].double() + b - second);
        }
        if state.d == 6 {
            // Extend the Newton basis from the quadratic prefix through 6.
            let mut diff = [
                a, b, message[1], message[2], message[3], message[4], message[5],
            ];
            let mut falling = rr;
            let inverse_factorials = [
                [1, 0, 0x5000_0000_0000_0000],
                [1, 0, 0x5c00_0000_0000_0000],
                [
                    0x9999_9999_9999_999a,
                    0x9999_9999_9999_9999,
                    0x2599_9999_9999_9999,
                ],
                [
                    0x4444_4444_4444_4445,
                    0x4444_4444_4444_4444,
                    0x4644_4444_4444_4444,
                ],
            ];
            for i in 1..=6 {
                for j in 0..7 - i {
                    diff[j] = diff[j + 1] - diff[j];
                }
                if i >= 3 {
                    falling *= r - Fp::from_u64(i as u64 - 1);
                    let inv =
                        Fp::from_canonical_limbs(inverse_factorials[i - 3]).ok_or(Error::Shape)?;
                    state.claim += falling * inv * diff[0];
                }
            }
        }
        state.point.x[state.point.n] = r;
        state.point.n += 1;
        Ok(r)
    }
    fn end(&mut self, state: Round, value: Fp, values: &[Fp], terminal: Fp) -> Result<Point> {
        let point = state.point;
        if state.rho != Fp::ZERO {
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
        claim: Fp,
        values: &mut [Fp],
        f: impl FnOnce(&[Fp], &[Fp]) -> Fp,
    ) -> Result<Point> {
        let private = self.private && n != 0;
        let mut mask = [Fp::ZERO];
        if private {
            input.fields(&mut mask)?;
        }
        let mut state = self.begin(n, d, claim, mask[0])?;
        let mut message = [Fp::ZERO; 6];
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
        claim: Fp,
        proof: &[u8],
    ) -> Result<Reduction<H::Digest>> {
        if !matches!(d, 2 | 3 | 6) {
            return Err(Error::Shape);
        }
        let mut input = Reader(proof);
        let n = usize::from(c.n);
        let len = 1 + n * usize::from(d);
        c.validate(len)?;
        let mut st = Session::<H>::new(c, 1, d)?;
        st.t.absorb_field(b"sum", 0, claim)?;
        let values = &mut [Fp::ZERO; 6][..usize::from(d)];
        let point = st.verify_rounds(&mut input, n, d.into(), claim, values, |_, v| {
            v.iter().copied().product()
        })?;
        let result = st.reduce(&point, values)?;
        st.finish(&input, len, result)
    }
}

#[cfg(feature = "prover")]
use super::{Proof, prover::Writer};
#[cfg(feature = "prover")]
fn eval(coeff: &[Fp], x: Fp) -> Fp {
    x * coeff.iter().rev().fold(Fp::ZERO, |acc, &c| acc * x + c)
}
#[cfg(feature = "prover")]
impl<H: Suite> Session<H> {
    // Last column, when present, is the public equality weight.
    pub(super) fn prove_rounds(
        &mut self,
        out: &mut Writer,
        mut cols: Vec<Vec<Fp>>,
        d: usize,
        claim: Fp,
        weighted: bool,
        f: impl Fn(&[Fp]) -> Fp,
    ) -> Result<(Point, Vec<Fp>)> {
        let n = cols[0].len().trailing_zeros() as usize;
        let width = cols.len() - usize::from(weighted);
        let private = self.private && n != 0;
        let coeff = out.next_mask(if private { 1 + d * n } else { 0 })?.to_vec();
        let mut prefix = coeff.first().copied().unwrap_or_default();
        let mut tail: Fp = coeff.iter().skip(1).copied().sum();
        let sum = if private {
            (prefix.double() + tail) * Fp::from_u64(1 << (n - 1))
        } else {
            Fp::ZERO
        };
        if private {
            out.fields(&[sum]);
        }
        let mut state = self.begin(n, d, claim, sum)?;
        let mut row = vec![Fp::ZERO; cols.len()];
        let relation = |r: &[Fp]| f(&r[..width]) * if weighted { r[width] } else { Fp::ONE };
        for j in 0..n {
            let terms = if private {
                &coeff[1 + j * d..=(j + 1) * d]
            } else {
                &[]
            };
            tail -= terms.iter().copied().sum::<Fp>();
            let rows = cols[0].len() / 2;
            let mut message = [Fp::ZERO; 6];
            for (v, x) in message[..d]
                .iter_mut()
                .zip([0, 2, 3, 4, 5, 6].map(Fp::from_u64))
            {
                for i in 0..rows {
                    for (cell, col) in row.iter_mut().zip(&cols) {
                        *cell = lerp(col[2 * i], col[2 * i + 1], x);
                    }
                    *v += relation(&row);
                }
                let future = if rows == 1 {
                    Fp::ZERO
                } else {
                    Fp::from_u64((rows / 2) as u64) * tail
                };
                *v += state.rho * (Fp::from_u64(rows as u64) * (prefix + eval(terms, x)) + future);
            }
            out.fields(&message[..d]);
            let coin = self.step(&mut state, &message[..d])?;
            prefix += eval(terms, coin);
            for col in &mut cols {
                for i in 0..rows {
                    col[i] = lerp(col[2 * i], col[2 * i + 1], coin);
                }
                col.truncate(rows);
            }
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
/// Prove a sum of products of two, three or six multilinear factors.
///
/// # Errors
/// Fails for invalid inputs, false sum, entropy or PCS errors.
#[cfg(feature = "prover")]
pub fn prove<H: Suite>(
    c: Config<H::Digest>,
    columns: &[&[Fp]],
    claim: Fp,
    masks: super::ProverMasks,
) -> Result<Proof> {
    let d = columns.len();
    if !matches!(d, 2 | 3 | 6) {
        return Err(Error::Shape);
    }
    let mut out = super::prover::Writer::new(c, masks, 1 + usize::from(c.n) * d)?;
    let mut st = Session::<H>::new(c, 1, u8::try_from(d).map_err(|_| Error::Shape)?)?;
    st.t.absorb_field(b"sum", 0, claim)?;
    let cols = super::prover::columns(c, columns)?;
    st.prove_rounds(&mut out, cols, d, claim, false, |v| {
        v.iter().copied().product()
    })?;
    out.finish(st)
}
