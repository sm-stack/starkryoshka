//! Fixed tables kept from registration, so that later proofs of the same
//! program need not rebuild them.
use super::Fp;
use alloc::{sync::Arc, vec::Vec};

/// Fingerprint of every write to the fixed columns, in program order.
#[cfg(feature = "leanvm")]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Wiring {
    pub(crate) lanes: [u64; 2],
    pub(crate) rows: usize,
}

/// A fixed table together with the fingerprint its compiler took while
/// writing it. Only [`Prover::base_with`](super::Prover::base_with) attaches
/// one, so a table never carries the fingerprint of another.
///
/// The fingerprint is a performance hint and no security check. It is not
/// collision resistant, and two programs with equal fingerprints would share
/// the registered table. The resulting proof is about the registered program,
/// since the verifying key commits to that table. It need not fail, because
/// the other program's witness may satisfy the registered wiring as well.
/// Callers must therefore select the registration by the full identity of the
/// program, and offer it only to executions of that program. The hint then
/// only guards against a compiler that is not deterministic.
#[derive(Clone, Debug)]
pub struct RegisteredTable {
    table: Arc<Vec<Fp>>,
    #[cfg(feature = "leanvm")]
    wiring: Option<Wiring>,
}

impl RegisteredTable {
    /// A table without a fingerprint, which later proofs always rebuild.
    #[must_use]
    pub fn new(table: Arc<Vec<Fp>>) -> Self {
        Self {
            table,
            #[cfg(feature = "leanvm")]
            wiring: None,
        }
    }
    /// The table that the compiler wrote under this fingerprint.
    #[cfg(feature = "leanvm")]
    pub(crate) fn compiled(table: Arc<Vec<Fp>>, wiring: Wiring) -> Self {
        Self {
            table,
            wiring: Some(wiring),
        }
    }
    #[cfg(feature = "leanvm")]
    pub(crate) fn wiring(&self) -> Option<Wiring> {
        self.wiring
    }
    /// The registered columns, in column-major order.
    #[must_use]
    pub fn table(&self) -> &Arc<Vec<Fp>> {
        &self.table
    }
}
