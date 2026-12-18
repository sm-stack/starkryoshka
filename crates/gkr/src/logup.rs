//! Adjacent leaves are table and query fractions at a common row.
use super::{
    Config, Error, Fp, GkrVerifier, Point, Reader, Reduction, Result, Session, Suite, lerp, mle,
    small,
};
use starkryoshka_transcript::protocol::Coins as _;
pub(super) fn mask_len(n: usize) -> usize {
    n + 3 * n * (n + 1) / 2
}
fn combine(v: &[Fp], lambda: Fp) -> Fp {
    v[0] * v[3] + v[2] * v[1] + lambda * v[1] * v[3]
}
struct Layer {
    frac: [Fp; 2],
    point: Point,
    next_lambda: Option<Fp>,
}
impl Layer {
    fn root<H: Suite>(st: &mut Session<H>, frac: [Fp; 2]) -> Result<Self> {
        if frac[1] == Fp::ZERO {
            return Err(Error::Pole);
        }
        if frac[0] != Fp::ZERO {
            return Err(Error::Relation);
        }
        st.t.absorb_fields(b"root", 0, &frac)?;
        Ok(Self {
            frac,
            point: Point::default(),
            next_lambda: None,
        })
    }
    fn mix<H: Suite>(&self, st: &mut Session<H>) -> Result<(Fp, Fp)> {
        let lambda = match self.next_lambda {
            Some(x) => x,
            None => st.t.challenge_field(b"lambda", small(self.point.n))?,
        };
        Ok((lambda, self.frac[0] + lambda * self.frac[1]))
    }
    fn descend<H: Suite>(
        &mut self,
        st: &mut Session<H>,
        point: &Point,
        v: &[Fp],
        last: bool,
    ) -> Result<Fp> {
        let u = if H::COMPACT && !last {
            let mut pair = [Fp::ZERO; 2];
            st.t.challenge_fields(b"branch-lambda", small(point.n), &mut pair)?;
            self.next_lambda = Some(pair[1]);
            pair[0]
        } else {
            st.t.challenge_field(b"branch", small(point.n))?
        };
        self.frac = [lerp(v[0], v[2], u), lerp(v[1], v[3], u)];
        if !last {
            self.point.n = point.n + 1;
            self.point.x[0] = u;
            self.point.x[1..=point.n].copy_from_slice(point.slice());
        }
        Ok(u)
    }
}
impl<H: Suite> GkrVerifier<H> {
    /// Reduce a rational zero sum to multiplicity, table and query claims.
    /// The context must bind multiplicity before drawing gamma.
    ///
    /// # Errors
    /// Rejects invalid roots, layers, framing and mask messages.
    pub fn verify_logup_gkr(c: Config<H::Digest>, proof: &[u8]) -> Result<Reduction<H::Digest>> {
        let n = usize::from(c.n);
        let len = mask_len(n);
        let mut input = Reader(proof);
        c.validate(len)?;
        let mut st = Session::<H>::new(c, 3, 3)?;
        let gamma = st.t.challenge_field(b"gamma", 0)?;
        let mut root = [Fp::ZERO; 2];
        input.fields(&mut root)?;
        let mut layer = Layer::root(&mut st, root)?;
        for i in 0..=n {
            let (lambda, claim) = layer.mix(&mut st)?;
            let mut v = [Fp::ZERO; 4];
            let point = st.verify_rounds(&mut input, i, 3, claim, &mut v, |x, v| {
                mle::eq_eval(layer.point.slice(), x) * combine(v, lambda)
            })?;
            let u = layer.descend(&mut st, &point, &v, i == n)?;
            if i == n {
                if v[2] != Fp::MINUS_ONE {
                    return Err(Error::Relation);
                }
                let mut result = st.reduce(&point, &[v[0], gamma - v[1], gamma - v[3]])?;
                result.fraction = Some(layer.frac);
                result.selector = Some(u);
                return st.finish(&input, len, result);
            }
        }
        Err(Error::Shape)
    }
}
/// Prove one query column against a fixed table and committed multiplicities.
///
/// # Errors
/// Rejects malformed inputs, poles, nonzero rational sums and masking failures.
#[cfg(feature = "prover")]
pub fn prove<H: Suite>(
    c: Config<H::Digest>,
    multiplicity: &[Fp],
    table: &[Fp],
    query: &[Fp],
    masks: super::ProverMasks,
) -> Result<super::Proof> {
    let n = usize::from(c.n);
    let mut out = super::prover::Writer::new(c, masks, mask_len(n))?;
    if [multiplicity, table, query]
        .iter()
        .any(|v| v.len() != 1 << n)
    {
        return Err(Error::Shape);
    }
    let mut st = Session::<H>::new(c, 3, 3)?;
    let gamma = st.t.challenge_field(b"gamma", 0)?;
    let mut nodes = Vec::with_capacity(2 << n);
    for ((&m, &t), &q) in multiplicity.iter().zip(table).zip(query) {
        nodes.extend([[m, gamma - t], [Fp::MINUS_ONE, gamma - q]]);
    }
    let mut levels = Vec::with_capacity(n + 1);
    while nodes.len() > 1 {
        let parents = nodes
            .as_chunks::<2>()
            .0
            .iter()
            .map(|&[[a, b], [x, y]]| [a * y + x * b, b * y])
            .collect();
        levels.push(nodes);
        nodes = parents;
    }
    let mut layer = Layer::root(&mut st, nodes[0])?;
    out.fields(&nodes[0]);
    for (i, children) in levels.into_iter().rev().enumerate() {
        let (lambda, claim) = layer.mix(&mut st)?;
        let mut cols: Vec<Vec<_>> = (0..4)
            .map(|k| {
                children
                    .as_chunks::<2>()
                    .0
                    .iter()
                    .map(|pair| pair[k / 2][k % 2])
                    .collect()
            })
            .collect();
        cols.push(mle::eq_table(layer.point.slice()));
        let (point, v) = st.prove_rounds(&mut out, cols, 3, claim, true, |v| combine(v, lambda))?;
        let _ = layer.descend(&mut st, &point, &v, i == n)?;
    }
    out.finish(st)
}
