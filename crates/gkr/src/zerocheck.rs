//! Batched quadratic and quintic relations over ordered witness and fixed columns.
use super::{
    Config, Error, Fp, GkrVerifier, MAX_COLUMNS, Point, Reader, Reduction, Result, Session, Suite,
    mle,
};
use starkryoshka_transcript::{Hasher, Keccak256Hasher, protocol::Coins as _};
/// Constant operand for linear terms.
pub const ONE: u8 = 255;
/// Right operand marking the fifth power of the left column.
pub const POWER5: u8 = 254;
/// One monomial. Equal gate IDs are summed before batching.
#[derive(Clone, Copy)]
pub struct Term {
    /// Power of the batching challenge.
    pub gate: u8,
    /// Left column index or ONE.
    pub left: u8,
    /// Right column index, ONE or POWER5.
    pub right: u8,
    /// Constant scalar.
    pub coefficient: Fp,
}
/// Trusted circuit description.
#[derive(Clone, Copy)]
pub struct Gates<'a> {
    /// Number of columns.
    pub width: u8,
    /// Ordered monomials.
    pub terms: &'a [Term],
}
impl Gates<'_> {
    /// Sumcheck degree after the row equality factor.
    #[must_use]
    pub fn degree(self) -> usize {
        if self.terms.iter().any(|a| a.right == POWER5) {
            6
        } else {
            3
        }
    }
    fn bind<H: Suite>(self, st: &mut Session<H>, n: u8) -> Result<(Point, Fp)> {
        if !(1..=MAX_COLUMNS).contains(&usize::from(self.width)) || self.terms.is_empty() {
            return Err(Error::Shape);
        }
        let mut hash = Keccak256Hasher::default();
        for (i, a) in self.terms.iter().enumerate() {
            if (a.left != ONE && a.left >= self.width)
                || (a.right != ONE && a.right != POWER5 && a.right >= self.width)
                || (a.right == POWER5 && a.left == ONE)
            {
                return Err(Error::Shape);
            }
            let mut term = [0; 27];
            term[..3].copy_from_slice(&[a.gate, a.left, a.right]);
            term[3..].copy_from_slice(&a.coefficient.to_be_bytes());
            if H::COMPACT {
                hash.update(&term);
            } else {
                st.t.absorb(b"term", u32::try_from(i).map_err(|_| Error::Shape)?, &term)?;
            }
        }
        if H::COMPACT {
            st.t.absorb(b"terms", 0, &hash.finalize())?;
        }
        let beta = st.t.challenge_field(b"gate", 0)?;
        let mut point = Point {
            n: n.into(),
            ..Point::default()
        };
        st.t.challenge_fields(b"row", 0, &mut point.x[..point.n])?;
        Ok((point, beta))
    }
    fn evaluate(self, v: &[Fp], beta: Fp) -> Fp {
        let get = |i: u8| if i == ONE { Fp::ONE } else { v[usize::from(i)] };
        self.terms
            .iter()
            .map(|a| {
                let x = get(a.left);
                let y = if a.right == POWER5 {
                    x.square().square()
                } else {
                    get(a.right)
                };
                a.coefficient * beta.pow_u64(a.gate.into()) * x * y
            })
            .sum()
    }
}
impl<H: Suite> GkrVerifier<H> {
    /// Reduce gates to ordered column evaluations.
    ///
    /// # Errors
    /// Rejects invalid gates, framing, masks or terminal identity.
    pub fn verify_zerocheck(
        c: Config<H::Digest>,
        gates: Gates,
        proof: &[u8],
    ) -> Result<Reduction<H::Digest>> {
        let n = usize::from(c.n);
        let len = 1 + gates.degree() * n;
        let mut input = Reader(proof);
        c.validate(len)?;
        let mut st = Session::<H>::new(c, 2, gates.width)?;
        let (r, beta) = gates.bind(&mut st, c.n)?;
        let values = &mut [Fp::ZERO; MAX_COLUMNS][..usize::from(gates.width)];
        let point = st.verify_rounds(&mut input, n, gates.degree(), Fp::ZERO, values, |x, v| {
            mle::eq_eval(r.slice(), x) * gates.evaluate(v, beta)
        })?;
        let result = st.reduce(&point, values)?;
        st.finish(&input, len, result)
    }
}
/// Prove batched quadratic and quintic gate identities.
///
/// # Errors
/// Rejects inconsistent columns, false relations and masking failures.
#[cfg(feature = "prover")]
pub fn prove<H: Suite>(
    c: Config<H::Digest>,
    gates: Gates,
    columns: &[&[Fp]],
    masks: super::ProverMasks,
) -> Result<super::Proof> {
    if columns.len() != usize::from(gates.width) {
        return Err(Error::Shape);
    }
    let mut out = super::prover::Writer::new(c, masks, 1 + gates.degree() * usize::from(c.n))?;
    let mut st = Session::<H>::new(c, 2, gates.width)?;
    let (r, beta) = gates.bind(&mut st, c.n)?;
    let mut cols = super::prover::columns(c, columns)?;
    cols.push(mle::eq_table(r.slice()));
    st.prove_rounds(&mut out, cols, gates.degree(), Fp::ZERO, true, |v| {
        gates.evaluate(v, beta)
    })?;
    out.finish(st)
}
