//! Optional row prover. Only the weighted line evaluations and table folds
//! leave the host. The host always checks the terminal AIR evaluation.
extern crate std;

use crate::{
    RvmError,
    air::{Batch, Relation},
    layout::Layout,
    proof::{Result, late},
};
use alloc::boxed::Box;
use starkryoshka_field::{Ef, Fp};
use std::sync::OnceLock;

/// Base tables in commitment order. Each table has 64 columns in column-major
/// order. Shifted openings use the next row, with zero past the final row.
#[derive(Clone, Copy)]
pub enum Job<'a> {
    /// Stage B. Tail order is current, next, offset-three, selectors.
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
