use super::{Config, Error, Fp, Result, Session, Suite};
use starkryoshka_whir::sample_zk_mask;

/// Single-use coefficients. Pack each reduction into disjoint witness slots
/// before committing, then bind that root into the proving configuration.
pub struct ProverMasks(Vec<Fp>);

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
        for x in &mut *reserved {
            *x = sample_zk_mask().map_err(|_| Error::Pcs(starkryoshka_whir::Error::Entropy))?;
        }
        Ok(ProverMasks(reserved.to_vec()))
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
pub(super) fn columns<D: Copy>(c: Config<D>, cols: &[&[Fp]]) -> Result<Vec<Vec<Fp>>> {
    if cols.iter().any(|v| v.len() != 1 << c.n) {
        return Err(Error::Shape);
    }
    Ok(cols.iter().map(|v| v.to_vec()).collect())
}
pub(super) struct Writer {
    bytes: Vec<u8>,
    coeff: Vec<Fp>,
    used: usize,
}
impl Writer {
    pub fn new<D: Copy>(c: Config<D>, masks: ProverMasks, len: usize) -> Result<Self> {
        c.validate(len)?;
        let expected = if c.mode == super::WrapMode::Zk {
            len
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
    pub fn next_mask(&mut self, len: usize) -> Result<&[Fp]> {
        let start = self.used;
        self.used += len;
        self.coeff.get(start..self.used).ok_or(Error::Shape)
    }
    pub fn fields(&mut self, v: &[Fp]) {
        for x in v {
            self.bytes.extend(x.to_be_bytes());
        }
    }
    pub fn finish<H: Suite>(self, mut st: Session<H>) -> Result<Proof> {
        if self.used != self.coeff.len() {
            return Err(Error::Shape);
        }
        if st.private {
            let mut weights = vec![Fp::ZERO; self.used];
            let value = st.batch(&mut weights)?;
            if weights
                .iter()
                .zip(self.coeff)
                .map(|(&w, c)| w * c)
                .sum::<Fp>()
                != value
            {
                return Err(Error::Relation);
            }
        }
        Ok(Proof(self.bytes))
    }
}
