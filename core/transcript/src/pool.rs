//! One host pool shared by all nested prover stages.
use crate::TranscriptError;
use rayon::{ThreadPool, ThreadPoolBuilder};
use std::{ffi::OsStr, sync::OnceLock};

fn workers(prover: Option<&OsStr>, rayon: Option<&OsStr>, available: usize) -> usize {
    let maximum = available.clamp(1, 8);
    let Some(value) = prover.or(rayon) else {
        return maximum;
    };
    value
        .to_str()
        .and_then(|s| s.parse::<usize>().ok())
        .unwrap_or(1)
        .clamp(1, maximum)
}

/// Effective number of prover workers, fixed on first use. The prover override
/// takes precedence over `RAYON_NUM_THREADS`. Invalid settings select one
/// worker. With neither set, use the available parallelism capped at eight.
#[must_use]
pub fn prover_threads() -> usize {
    static THREADS: OnceLock<usize> = OnceLock::new();
    *THREADS.get_or_init(|| {
        workers(
            std::env::var_os("STARKRYOSHKA_PROVER_THREADS").as_deref(),
            std::env::var_os("RAYON_NUM_THREADS").as_deref(),
            std::thread::available_parallelism().map_or(1, usize::from),
        )
    })
}

/// The process-wide private prover pool sized by [`prover_threads`].
/// Use `install` to run standalone primitives with the same bound as the
/// full RVM and VM-less provers. This leaves the global Rayon pool alone.
///
/// # Errors
/// Fails if the OS cannot create the workers.
pub fn prover_pool() -> Result<&'static ThreadPool, TranscriptError> {
    static POOL: OnceLock<Result<ThreadPool, TranscriptError>> = OnceLock::new();
    POOL.get_or_init(|| {
        ThreadPoolBuilder::new()
            .num_threads(prover_threads())
            .thread_name(|i| format!("prover-{i}"))
            .build()
            .map_err(|_| TranscriptError::WorkerPool)
    })
    .as_ref()
    .map_err(|&error| error)
}

/// Optional coarse phase timing for standalone prover diagnostics. A phase
/// spans an entire parallel operation, never an individual task or row.
pub static PHASE_REPORTER: OnceLock<fn(&'static str, std::time::Duration)> = OnceLock::new();

/// Elapsed wall time is reported on drop if instrumentation is installed.
#[must_use]
pub struct Phase(&'static str, Option<std::time::Instant>);
impl Phase {
    /// Finish this phase and start the next one on the same thread.
    pub fn next(&mut self, name: &'static str) {
        *self = phase(name);
    }
}
impl Drop for Phase {
    fn drop(&mut self) {
        if let (Some(t), Some(report)) = (self.1, PHASE_REPORTER.get()) {
            report(self.0, t.elapsed());
        }
    }
}
/// Start a coarse prover phase.
pub fn phase(name: &'static str) -> Phase {
    Phase(
        name,
        PHASE_REPORTER.get().map(|_| std::time::Instant::now()),
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn worker_precedence_and_bounds() {
        let one = Some(OsStr::new("1"));
        let four = Some(OsStr::new("4"));
        let many = Some(OsStr::new("64"));
        assert_eq!(workers(None, None, 12), 8);
        assert_eq!(workers(None, None, 3), 3);
        assert_eq!(workers(None, one, 12), 1);
        assert_eq!(workers(four, one, 12), 4);
        assert_eq!(workers(None, many, 4), 4);
        assert_eq!(workers(many, one, 12), 8);
        assert_eq!(workers(None, many, 12), 8);
    }

    #[test]
    fn invalid_worker_settings_fail_closed() {
        for value in ["", "0", "invalid", "-1", " 4", "18446744073709551616"] {
            let invalid = Some(OsStr::new(value));
            assert_eq!(workers(invalid, Some(OsStr::new("8")), 12), 1);
            assert_eq!(workers(None, invalid, 12), 1);
        }
    }

    #[cfg(unix)]
    #[test]
    fn non_unicode_worker_settings_fail_closed() {
        use std::os::unix::ffi::OsStrExt;
        let invalid = Some(OsStr::from_bytes(&[0xff]));
        assert_eq!(workers(invalid, Some(OsStr::new("8")), 12), 1);
        assert_eq!(workers(None, invalid, 12), 1);
    }

    #[test]
    fn nested_calls_share_the_reported_pool() -> Result<(), TranscriptError> {
        let pool = prover_pool()?;
        assert_eq!(pool.current_num_threads(), prover_threads());
        pool.install(|| {
            assert!(core::ptr::eq(pool, prover_pool()?));
            assert_eq!(rayon::current_num_threads(), pool.current_num_threads());
            Ok(())
        })
    }
}
