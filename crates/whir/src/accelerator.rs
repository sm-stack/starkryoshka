//! Optional Stage A prover operations. The host owns the transcript and wire format.
use super::{Ef, Fp, Result};
use starkryoshka_transcript::poseidon2::Digest;
use std::sync::{Arc, OnceLock};

/// Coefficients in increasing monomial order.
pub enum Table<'a> {
    /// Base commitment.
    Base(&'a [Fp]),
    /// Folded commitment.
    Extension(&'a [Ef]),
}

/// Immutable full tree, including the children omitted by a pruned CPU tree.
pub trait Resident: Send + Sync {
    /// Commitment to the complete codeword.
    fn root(&self) -> Digest;
    /// Return the sorted rows (16 values each, coefficient order) and missing
    /// children in bottom-up level, parent, then lane order.
    /// # Errors
    /// Propagates invalid queries or read failures.
    fn open(&self, indices: &[u64]) -> Result<(Vec<Fp>, Vec<Digest>)>;
}

/// Optional operations. Returning `None` selects the CPU implementation.
pub trait Accelerator: Send + Sync {
    /// Commit on the shifted domain of size `2^log_domain`, with width 16.
    /// # Errors
    /// Propagates commitment failures.
    fn commit(&self, table: Table<'_>, log_domain: u32) -> Result<Option<Arc<dyn Resident>>>;
    /// Interpolate consecutive pairs at the given coin.
    /// # Errors
    /// Propagates computation failures.
    fn fold(&self, _table: &[Ef], _coin: Ef) -> Result<Option<Vec<Ef>>> {
        Ok(None)
    }
    /// Sum the pair products at zero and two.
    /// # Errors
    /// Propagates computation failures.
    fn messages(&self, _table: &[Ef], _weights: &[Ef]) -> Result<Option<[Ef; 2]>> {
        Ok(None)
    }
}

/// Process-wide prover backend shared by all worker pools.
pub static ACCELERATOR: OnceLock<Box<dyn Accelerator>> = OnceLock::new();
