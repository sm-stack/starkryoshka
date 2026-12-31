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

/// Inner product and the corresponding first sumcheck session.
pub type Projection = (Ef, Box<dyn Dense>);

/// Immutable full tree, including the children omitted by a pruned CPU tree.
pub trait Resident: Send + Sync + core::any::Any {
    /// Contract both base tables of `rows` rows per column against one
    /// column vector. Missing row weights of the term are zero.
    /// # Errors
    /// Propagates device failures.
    fn project(
        &self,
        _setup: &dyn Resident,
        _alpha: Ef,
        _rows: usize,
        _term: &super::Tensor<'_>,
    ) -> Result<Option<Projection>> {
        Ok(None)
    }

    /// Form the dense coefficient and weight pair after the tensor folds.
    /// # Errors
    /// Propagates device failures.
    fn expand(
        &self,
        _setup: &dyn Resident,
        _weights: [&[Ef]; 2],
        _terms: &[super::Tensor<'_>],
    ) -> Result<Option<Box<dyn Dense>>> {
        Ok(None)
    }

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
    /// Evaluate a resident polynomial at the out-of-domain point.
    /// # Errors
    /// Returns an error for sessions without resident continuation.
    fn evaluate(&mut self, _point: Ef) -> Result<Ef> {
        Err(super::Error::Relation)
    }
    /// Add scaled geometric progressions to the current weights.
    /// # Errors
    /// Returns an error for sessions without resident continuation.
    fn combine(&mut self, _terms: &[(Ef, Ef)]) -> Result<()> {
        Err(super::Error::Relation)
    }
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
