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
pub trait Resident: Send + Sync + core::any::Any {
    /// Fold witness and setup with the two sets of interpolation weights,
    /// commit the result, and return coefficients for host OOD evaluation.
    /// # Errors
    /// Propagates invalid dimensions and device failures.
    fn fold_pair(
        &self,
        _setup: &dyn Resident,
        _weights: [&[Ef]; 2],
        _log: u32,
        _out: &mut [Ef],
    ) -> Result<Option<Arc<dyn Resident>>> {
        Ok(None)
    }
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
    /// Start one sumcheck block. The next commitment and OOD evaluation
    /// need the folded coefficients only after all coins in this block.
    /// # Errors
    /// Propagates upload failures.
    fn dense(
        &self,
        _table: &[Ef],
        _weights: &[Ef],
        _folds: usize,
    ) -> Result<Option<Box<dyn Dense>>> {
        Ok(None)
    }
}

/// A dense coefficient and weight pair resident across consecutive coins.
pub trait Dense {
    /// Commit the current coefficient prefix before host readback.
    /// # Errors
    /// Propagates commitment failures.
    fn commit(&self, _log: u32) -> Result<Option<Arc<dyn Resident>>> {
        Ok(None)
    }
    /// Sums of pair products at zero and two.
    /// # Errors
    /// Propagates evaluation failures.
    fn messages(&mut self) -> Result<[Ef; 2]>;
    /// Interpolate consecutive pairs of both vectors.
    /// # Errors
    /// Propagates fold failures.
    fn fold(&mut self, coin: Ef) -> Result<()>;
    /// Copy back the block result. Tensor sums are discarded on the host,
    /// so their table destination is absent.
    /// # Errors
    /// Propagates dimension or read failures.
    fn read(self: Box<Self>, table: Option<&mut [Ef]>, weights: &mut [Ef]) -> Result<()>;
}

/// Process-wide prover backend shared by all worker pools.
pub static ACCELERATOR: OnceLock<Box<dyn Accelerator>> = OnceLock::new();
