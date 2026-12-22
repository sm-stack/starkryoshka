//! Batched low-degree relations over ordered witness and fixed columns.
use super::{
    Config, Ef, Error, GkrVerifier, MAX_COLUMNS, Point, Reader, Reduction, Result, Session, Suite,
    mle,
};
use starkryoshka_transcript::{Hasher, Keccak256Hasher, protocol::Coins as _};
/// Constant operand for linear terms.
pub const ONE: u8 = 255;
/// Right operand marking the fifth power of the left column.
pub const POWER5: u8 = 254;
/// Right operand marking the seventh power of the left column.
pub const POWER7: u8 = 253;
/// Right operand marking the cube of the left column.
pub const POWER3: u8 = 252;
/// One monomial. Equal gate IDs are summed before batching.
#[derive(Clone, Copy)]
pub struct Term {
    /// Power of the batching challenge.
    pub gate: u8,
    /// Left column index or ONE.
    pub left: u8,
    /// Right column index, ONE or a power marker.
    pub right: u8,
    /// Constant scalar.
    pub coefficient: Ef,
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
        self.terms
            .iter()
            .map(|a| match a.right {
                POWER7 => 8,
                POWER5 => 6,
                POWER3 => 4,
                _ => 3,
            })
            .max()
            .unwrap_or(3)
    }
    fn session<H: Suite>(self, c: Config<H::Digest>) -> Result<(Session<H>, Point, Ef)> {
        if !(1..=MAX_COLUMNS).contains(&usize::from(self.width)) || self.terms.is_empty() {
            return Err(Error::Shape);
        }
        let encode = |a: &Term| {
            let mut term = [0; 27];
            term[..3].copy_from_slice(&[a.gate, a.left, a.right]);
            term[3..].copy_from_slice(&a.coefficient.to_be_bytes());
            term
        };
        for a in self.terms {
            let power = matches!(a.right, POWER3 | POWER5 | POWER7);
            if (a.left == ONE && power)
                || (a.left != ONE && a.left >= self.width)
                || (a.right != ONE && !power && a.right >= self.width)
            {
                return Err(Error::Shape);
            }
        }
        let mut st = if H::COMPACT {
            let mut hash = Keccak256Hasher::default();
            for a in self.terms {
                hash.update(&encode(a));
            }
            Session::<H>::new(c, 2, self.width, &hash.finalize())?
        } else {
            let mut st = Session::<H>::new(c, 2, self.width, &[])?;
            for (i, a) in self.terms.iter().enumerate() {
                let i = u32::try_from(i).map_err(|_| Error::Shape)?;
                st.t.absorb(b"term", i, &encode(a))?;
            }
            st
        };
        let beta = st.t.challenge_field(b"gate", 0)?;
        let mut point = Point {
            n: c.n.into(),
            ..Point::default()
        };
        st.t.challenge_fields(b"row", 0, &mut point.x[..point.n])?;
        Ok((st, point, beta))
    }
    fn evaluate(self, v: &[Ef], beta: Ef) -> Ef {
        let get = |i: u8| if i == ONE { Ef::ONE } else { v[usize::from(i)] };
        self.terms
            .iter()
            .map(|a| {
                let x = get(a.left);
                let y = match a.right {
                    POWER3 => x.square(),
                    POWER5 => x.square().square(),
                    POWER7 => (x.square() * x).square(),
                    i => get(i),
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
        let shape = super::sumcheck::shape(n, gates.degree());
        let mut input = Reader(proof);
        c.validate(shape)?;
        let (mut st, r, beta) = gates.session::<H>(c)?;
        let values = &mut [Ef::ZERO; MAX_COLUMNS][..usize::from(gates.width)];
        let point = st.verify_rounds(&mut input, n, gates.degree(), Ef::ZERO, values, |x, v| {
            mle::eq_eval(r.slice(), x) * gates.evaluate(v, beta)
        })?;
        let result = st.reduce(&point, values)?;
        st.finish(&input, shape, result)
    }
}
/// Prove batched gate identities.
///
/// # Errors
/// Rejects inconsistent columns, false relations and masking failures.
#[cfg(feature = "prover")]
pub fn prove<H: Suite>(
    c: Config<H::Digest>,
    gates: Gates,
    columns: &[&[Ef]],
    masks: super::ProverMasks,
) -> Result<super::Proof> {
    if columns.len() != usize::from(gates.width) {
        return Err(Error::Shape);
    }
    let shape = super::sumcheck::shape(c.n.into(), gates.degree());
    let mut out = super::prover::Writer::new(c, masks, shape)?;
    let (mut st, r, beta) = gates.session::<H>(c)?;
    let mut cols = super::prover::columns(c, columns)?;
    cols.push(mle::eq_table(r.slice()));
    st.prove_rounds(&mut out, cols, gates.degree(), Ef::ZERO, true, |v| {
        gates.evaluate(v, beta)
    })?;
    out.finish(st)
}
