//! Selects the device stream for the proof on this thread. Every lane gives
//! the same results, so a call from another worker may fall back to lane 0.
use std::cell::Cell;

thread_local!(static LANE: Cell<usize> = const { Cell::new(0) });

/// Run `f` on `lane`. Scopes nest: a worker waiting inside one proof can
/// steal a whole stage of another and must then resume its own lane.
pub fn scoped<T>(lane: usize, f: impl FnOnce() -> T) -> T {
    struct Restore(usize);
    impl Drop for Restore {
        fn drop(&mut self) {
            LANE.set(self.0);
        }
    }
    let _restore = Restore(LANE.replace(lane));
    f()
}

#[cfg(any(feature = "cuda", test))]
pub(crate) fn current() -> usize {
    LANE.get()
}

#[test]
fn stolen_stages_restore_the_outer_lane() {
    scoped(2, || {
        assert_eq!(scoped(5, current), 5);
        assert!(std::panic::catch_unwind(|| scoped(7, || panic!("stage"))).is_err());
        assert_eq!(current(), 2);
    });
    assert_eq!(current(), 0);
    assert_eq!(std::thread::spawn(current).join().unwrap(), 0);
}
