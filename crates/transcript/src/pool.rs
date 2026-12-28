//! One host pool shared by all nested prover stages.
use crate::TranscriptError;
use rayon::{ThreadPool, ThreadPoolBuilder};
use std::sync::OnceLock;

fn workers(requested: Option<usize>, available: usize) -> usize {
    requested
        .unwrap_or(available)
        .clamp(1, available.clamp(1, 8))
}

/// The process-wide private prover pool. The first use reads
/// `STARKRYOSHKA_PROVER_THREADS` and caps it at the available parallelism
/// and eight workers. An absent or malformed value selects that maximum.
/// Use `install` to run standalone primitives with the same bound as the
/// full RVM and VM-less provers. This leaves the global Rayon pool alone.
///
/// # Errors
/// Fails if the OS cannot create the workers.
pub fn prover_pool() -> Result<&'static ThreadPool, TranscriptError> {
    static POOL: OnceLock<Result<ThreadPool, TranscriptError>> = OnceLock::new();
    POOL.get_or_init(|| {
        let requested = std::env::var("STARKRYOSHKA_PROVER_THREADS")
            .ok()
            .and_then(|s| s.parse().ok());
        let available = std::thread::available_parallelism().map_or(1, usize::from);
        ThreadPoolBuilder::new()
            .num_threads(workers(requested, available))
            .thread_name(|i| format!("prover-{i}"))
            .build()
            .map_err(|_| TranscriptError::WorkerPool)
    })
    .as_ref()
    .map_err(|&error| error)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn worker_bounds_and_nested_calls() -> Result<(), TranscriptError> {
        assert_eq!(workers(None, 12), 8);
        assert_eq!(workers(Some(0), 12), 1);
        assert_eq!(workers(Some(3), 12), 3);
        assert_eq!(workers(Some(64), 4), 4);
        assert_eq!(workers(Some(64), 12), 8);
        let pool = prover_pool()?;
        pool.install(|| {
            assert!(core::ptr::eq(pool, prover_pool()?));
            assert_eq!(rayon::current_num_threads(), pool.current_num_threads());
            Ok(())
        })
    }
}
