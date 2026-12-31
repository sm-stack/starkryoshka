//! Start a fixed set of threads or none.
use std::{
    sync::{Condvar, Mutex, PoisonError},
    thread,
};

/// Run `f` on `n` threads that start together. If one cannot be created, the
/// others exit without running `f`. A thread that panics returns `None`.
pub fn together<T: Send>(
    n: usize,
    builder: impl Fn(usize) -> std::io::Result<thread::Builder>,
    f: impl Fn(usize) -> T + Sync,
) -> std::io::Result<Vec<Option<T>>> {
    // Empty until every thread exists or one has failed.
    let (gate, decided) = (Mutex::new(None), Condvar::new());
    let start = || {
        let go = gate.lock().unwrap_or_else(PoisonError::into_inner);
        let go = decided.wait_while(go, |go| go.is_none());
        *go.unwrap_or_else(PoisonError::into_inner) == Some(true)
    };
    thread::scope(|scope| {
        let (start, f) = (&start, &f);
        let spawn = |i| builder(i)?.spawn_scoped(scope, move || start().then(|| f(i)));
        let workers: std::io::Result<Vec<_>> = (0..n).map(spawn).collect();
        *gate.lock().unwrap_or_else(PoisonError::into_inner) = Some(workers.is_ok());
        decided.notify_all();
        let join = |w: thread::ScopedJoinHandle<'_, _>| w.join().ok().flatten();
        Ok(workers?.into_iter().map(join).collect())
    })
}

#[test]
fn a_failed_spawn_releases_the_waiting_threads() {
    use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};
    let runs = AtomicUsize::new(0);
    let two_threads = |i| match i {
        2 => Err(std::io::Error::other("no thread")),
        _ => Ok(thread::Builder::new()),
    };
    assert!(together(4, two_threads, |_| runs.fetch_add(1, Relaxed)).is_err());
    assert_eq!(runs.into_inner(), 0);
    let odd = |i| {
        assert!(i % 2 == 1, "expected panic");
        i
    };
    let results = together(4, |_| Ok(thread::Builder::new()), odd);
    assert_eq!(results.unwrap(), [None, Some(1), None, Some(3)]);
}
