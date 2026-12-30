//! Optional lookup and row prover. The host checks the terminal AIR evaluation.
extern crate std;

use crate::{
    RvmError,
    air::{Batch, Relation},
    layout::Layout,
    proof::{Result, late},
};
use alloc::{boxed::Box, vec::Vec};
use starkryoshka_field::{Ef, Fp};
use starkryoshka_whir::{Committed, StageA, StagedSetup, accelerator::Resident};
use std::sync::{Arc, OnceLock};

/// Inputs to a lookup table with an exclusive bus prefix in columns 0..3.
pub enum Lookup<'a> {
    /// Generic RVM machine and the challenges known before alpha.
    Auxiliary(&'a Layout, &'a Relation<Ef>),
    /// leanVM fixed wiring, active rows, expected cells and first challenges.
    First(&'a [Fp], usize, usize, &'a late::Point),
    /// Dedicated shape, active rows, point and second bus.
    Second(&'a [u8], usize, &'a late::Point, &'a late::Lookup),
}

/// Generated coefficients owned by the accelerator until commitment.
pub trait Witness {
    /// Commit to width-16 Stage A rows. Coefficient zero is the empty prefix.
    /// # Errors
    /// Propagates commitment failures.
    fn commit(self: Box<Self>, log_domain: u32) -> Result<Arc<dyn Resident>>;
}
/// Absence selects the native prover before any dependent operation.
pub type Generated = Option<Box<dyn Witness>>;

// Keep the host data separate so a CPU commitment can borrow it while
// the device path transfers ownership directly into the resident tree.
pub(crate) struct Source(Generated);
impl Source {
    pub fn setup(self, policy: late::Schedule, data: &[Fp]) -> Result<StagedSetup<'_, StageA>> {
        if let Some(device) = self.0 {
            StagedSetup::from_resident(
                policy,
                device.commit(policy.log_degree + policy.log_inv_rate)?,
            )
        } else {
            Committed::<StageA>::commit_setup(policy, data)
        }
        .map_err(|_| RvmError::Whir)
    }
    pub fn attach<'a>(
        self,
        setup: StagedSetup<'a, StageA>,
        policy: late::Schedule,
        data: &'a [Fp],
        spill: bool,
    ) -> Result<Committed<'a, StageA>> {
        if let Some(device) = self.0 {
            setup.attach_resident(device.commit(policy.log_degree + policy.log_inv_rate)?)
        } else if spill {
            setup.attach_spilled(data)
        } else {
            setup.attach_stage_a(data)
        }
        .map_err(|_| RvmError::Whir)
    }
}
pub(crate) fn generate(
    job: Option<Lookup<'_>>,
    handles: &[Option<&dyn Resident>],
    native: impl FnOnce() -> Result<Vec<Fp>>,
) -> Result<(Vec<Fp>, Source, Fp)> {
    if let Some(job) = job
        && let Some(provider) = ACCELERATOR.get()
        && let Some(inputs) = handles.iter().copied().collect::<Option<Vec<_>>>()
        && let Some(device) = provider.lookup(job, &inputs)?
    {
        return Ok((Vec::new(), Source(Some(device)), Fp::ZERO));
    }
    let data = native()?;
    let first = *data.first().ok_or(RvmError::Statement)?;
    Ok((data, Source(None), first))
}

/// Base tables in commitment order. Each table has 64 columns in column-major
/// order. Shifted openings use the next row, with zero past the final row.
#[derive(Clone, Copy)]
pub enum Job<'a> {
    /// L1 verifier. Tail order is current, next, offset-three, selectors.
    Outer(&'a [Fp], &'a [[Fp; 4]; 2], Ef),
    /// Generic two-tree machine. Tail order is main, next, sum, pairs,
    /// next sum, selectors.
    Generic(&'a Layout, &'a Relation<Ef>, [&'a [Fp]; 2]),
    /// Fixed machine. Tail order is main, next, fixed selectors.
    Fixed(&'a [Fp], &'a [Fp; 9], [Ef; 2], Ef, &'a Batch<Ef>),
    /// Dedicated AIR identified by its protocol shape. Tail order is
    /// four consecutive groups of main and next openings.
    Late(&'a [u8], &'a late::Relation, [&'a [Fp]; 4]),
}

/// One private, mutable table per proof.
pub trait Rows {
    /// Weighted sums at 0 through 8. Set entries selected by the low nine
    /// bits of `skip` to zero. The host reconstructs omitted endpoints.
    /// # Errors
    /// Propagates evaluation failures.
    fn samples(&mut self, eq: &[Ef], skip: u16) -> Result<[Ef; 9]>;
    /// Fold consecutive rows. On the last device fold write the remaining
    /// rows in row-major order to `tail`, which is empty on earlier folds.
    /// # Errors
    /// Propagates fold or readback failures.
    fn fold(&mut self, coin: Ef, tail: &mut [Ef]) -> Result<()>;
}

/// Backend for the large prefix of a row zerocheck.
pub trait Accelerator: Send + Sync {
    /// Generate a lookup table from committed inputs in protocol order.
    /// # Errors
    /// Rejects singular denominators and inconsistent terminal sums.
    fn lookup(&self, _job: Lookup<'_>, _inputs: &[&dyn Resident]) -> Result<Generated> {
        Ok(None)
    }
    /// Return `None` for unsupported shapes, before the first round.
    /// # Errors
    /// Propagates setup failures.
    fn start(&self, job: Job<'_>) -> Result<Option<Box<dyn Rows>>>;
    /// Start with the commitment handles, in the same order as the job.
    /// # Errors
    /// Propagates setup failures.
    fn committed(
        &self,
        job: Job<'_>,
        _handles: &[Option<&dyn starkryoshka_whir::accelerator::Resident>],
    ) -> Result<Option<Box<dyn Rows>>> {
        self.start(job)
    }
}

/// Shared backend, registered once by the prover binary.
pub static ACCELERATOR: OnceLock<Box<dyn Accelerator>> = OnceLock::new();

/// Number of rows returned to Rust for the final eight rounds.
pub const TAIL: usize = 256;

pub(crate) type Session = Option<Box<dyn Rows>>;

pub(crate) fn start(
    height: usize,
    make: impl FnOnce(&dyn Accelerator) -> Result<Session>,
) -> Result<Session> {
    if height > TAIL
        && let Some(a) = ACCELERATOR.get()
    {
        return make(a.as_ref());
    }
    Ok(None)
}

pub(crate) fn fold(state: &mut Session, coin: Ef, pairs: usize, tail: &mut [Ef]) -> Result<()> {
    let rows = state.as_mut().ok_or(RvmError::Statement)?;
    if pairs == TAIL {
        rows.fold(coin, tail)?;
        *state = None;
    } else {
        rows.fold(coin, &mut [])?;
    }
    Ok(())
}
