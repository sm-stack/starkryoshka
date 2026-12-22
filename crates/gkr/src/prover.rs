use super::{Config, Ef, Error, Fp, Result, Session, Shape, Suite};
use starkryoshka_whir::sample_zk_mask;

/// Single-use coefficients. Pack each reduction into disjoint witness slots
/// before committing, then bind that root into the proving configuration.
pub struct ProverMasks(Vec<Ef>);
#[cfg(test)]
impl ProverMasks {
    pub(super) fn inner(&self, weights: &[Ef]) -> Ef {
        self.0.iter().zip(weights).map(|(&a, &b)| a * b).sum()
    }
}

impl super::Statement<'_> {
    /// Fill the exact reserved slice with fresh OS samples and retain a
    /// single-use copy for proving. Public proofs require an empty slice.
    ///
    /// # Errors
    /// Fails on invalid dimensions, wrong slice length or OS entropy failure.
    pub fn pack_masks(
        self,
        n: u8,
        mode: super::WrapMode,
        reserved: &mut [Fp],
    ) -> Result<ProverMasks> {
        if reserved.len() != self.mask_len(n, mode)? {
            return Err(Error::Shape);
        }
        if reserved.is_empty() {
            return Ok(ProverMasks(Vec::new()));
        }
        reserved.fill(Fp::ZERO);
        let mut masks = Vec::new();
        for slot in self.shape(n)?.slots() {
            let mut mask = Ef::ZERO;
            for (word, dst) in mask.0.iter_mut().zip(&mut reserved[slot..slot + 3]) {
                *word =
                    sample_zk_mask().map_err(|_| Error::Pcs(starkryoshka_whir::Error::Entropy))?;
                *dst = *word;
            }
            masks.push(mask);
        }
        Ok(ProverMasks(masks))
    }
}

/// Compact reduction bytes. The enclosing protocol appends one shared WHIR proof.
pub struct Proof(Vec<u8>);
impl Proof {
    /// Size of this reduction in bytes.
    #[must_use]
    pub fn piop_bytes(&self) -> usize {
        self.0.len()
    }
    /// Consume and return the canonical bytes.
    #[must_use]
    pub fn encode(self) -> Vec<u8> {
        self.0
    }
}
pub(super) fn columns<D: Copy>(c: Config<D>, cols: &[&[Ef]]) -> Result<Vec<Vec<Ef>>> {
    if cols.iter().any(|v| v.len() != 1 << c.n) {
        return Err(Error::Shape);
    }
    Ok(cols.iter().map(|v| v.to_vec()).collect())
}
pub(super) struct Writer {
    bytes: Vec<u8>,
    coeff: Vec<Ef>,
    used: usize,
}
impl Writer {
    pub fn new<D: Copy>(c: Config<D>, masks: ProverMasks, shape: Shape) -> Result<Self> {
        c.validate(shape)?;
        let expected = if c.mode == super::WrapMode::Zk {
            shape.coefficients()
        } else {
            0
        };
        if masks.0.len() != expected {
            return Err(Error::Shape);
        }
        Ok(Self {
            bytes: Vec::new(),
            coeff: masks.0,
            used: 0,
        })
    }
    pub fn next_mask(&mut self, len: usize) -> Result<&[Ef]> {
        let start = self.used;
        self.used += len;
        self.coeff.get(start..self.used).ok_or(Error::Shape)
    }
    pub fn fields(&mut self, v: &[Ef]) {
        for x in v {
            self.bytes.extend(x.to_be_bytes());
        }
    }
    pub fn finish<H: Suite>(self, mut st: Session<H>) -> Result<Proof> {
        if self.used != self.coeff.len() {
            return Err(Error::Shape);
        }
        if st.private {
            let mut weights = vec![Ef::ZERO; self.used];
            let value = st.batch(&mut weights)?;
            if weights
                .iter()
                .zip(self.coeff)
                .map(|(&w, c)| w * c)
                .sum::<Ef>()
                != value
            {
                return Err(Error::Relation);
            }
        }
        Ok(Proof(self.bytes))
    }
}
