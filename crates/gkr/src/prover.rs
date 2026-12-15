use super::{Config, Error, Fp, Hasher, Result, Session};
use starkryoshka_whir::{Committed, sample_zk_mask};

/// Compact proof with the optional private WHIR opening appended.
pub struct Proof {
    bytes: Vec<u8>,
    prefix: usize,
}
impl Proof {
    /// Length of the GKR part, including the private root when present.
    #[must_use]
    pub fn piop_bytes(&self) -> usize {
        self.prefix
    }
    /// Consume and return the canonical bytes.
    #[must_use]
    pub fn encode(self) -> Vec<u8> {
        self.bytes
    }
}
pub(super) fn columns(c: Config, cols: &[&[Fp]]) -> Result<Vec<Vec<Fp>>> {
    if cols.iter().any(|v| v.len() != 1 << c.n) {
        return Err(Error::Shape);
    }
    Ok(cols.iter().map(|v| v.to_vec()).collect())
}
pub(super) struct Writer<'a, H: Hasher> {
    bytes: Vec<u8>,
    coeff: Vec<Fp>,
    used: usize,
    oracle: Option<Committed<'a, H>>,
    kind: u8,
    width: u8,
}
impl<'a, H: Hasher> Writer<'a, H> {
    pub fn new(c: Config<'a>, kind: u8, width: u8, len: usize) -> Result<Self> {
        c.validate(len)?;
        let mut bytes = Vec::new();
        let mut coeff = Vec::new();
        let oracle = if let Some(p) = c.mask_params {
            for _ in 0..len {
                coeff.push(
                    sample_zk_mask().map_err(|_| Error::Pcs(starkryoshka_whir::Error::Entropy))?,
                );
            }
            coeff.resize(1 << p.log_degree, Fp::ZERO);
            let oracle = Committed::<H>::new(p, &coeff, None)?;
            coeff.truncate(len);
            bytes.extend(oracle.roots().0);
            Some(oracle)
        } else {
            None
        };
        Ok(Self {
            bytes,
            coeff,
            used: 0,
            oracle,
            kind,
            width,
        })
    }
    pub fn session(&self, c: Config) -> Result<Session<H>> {
        Session::new(
            c,
            self.kind,
            self.width,
            self.oracle.as_ref().map(|o| o.roots().0),
        )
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
    pub fn finish(mut self, mut st: Session<H>) -> Result<Proof> {
        let prefix = self.bytes.len();
        if let Some(oracle) = self.oracle {
            let mut weights = vec![Fp::ZERO; self.coeff.len()];
            let value = st.batch(&mut weights)?;
            self.bytes
                .extend(oracle.prove_linear(st.t.state(), &weights, value)?.encode());
        }
        Ok(Proof {
            bytes: self.bytes,
            prefix,
        })
    }
}
