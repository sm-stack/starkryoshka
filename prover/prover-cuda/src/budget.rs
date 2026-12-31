//! Admit concurrent proof stages by the device memory they need.
use std::{
    collections::VecDeque,
    ops::Deref,
    sync::{Arc, Condvar, Mutex, MutexGuard, PoisonError},
};

/// Stages that may overtake a waiting one. Small stages of other wraps fill
/// the gaps next to a large proof, but cannot hold up a larger one forever.
const OVERTAKES: u32 = 8;

/// Bytes shared by all concurrent stages.
pub struct Budget {
    state: Mutex<State>,
    /// Signals a returned permit or an admission.
    changed: Condvar,
    total: u64,
}
struct State {
    free: u64,
    /// Waiting stages in order of arrival.
    waiting: VecDeque<Waiter>,
    next: u64,
}
struct Waiter {
    ticket: u64,
    overtaken: u32,
}
/// Returned to the budget on drop, including after a failed stage.
pub struct Permit<B: Deref<Target = Budget>> {
    budget: B,
    bytes: u64,
}

impl Budget {
    pub fn new(total: u64) -> Self {
        let total = total.max(1);
        Self {
            state: Mutex::new(State {
                free: total,
                waiting: VecDeque::new(),
                next: 0,
            }),
            changed: Condvar::new(),
            total,
        }
    }
    pub fn total(&self) -> u64 {
        self.total
    }
    /// Block until `bytes` are free. A stage larger than the budget runs alone.
    /// Later stages that fit may pass a larger waiter, but only
    /// [`OVERTAKES`] times. Then they queue behind it while the running stages
    /// finish. Hold one permit at a time, and never wait on a prover pool
    /// worker: the holder may need that worker to make progress.
    pub fn acquire(&self, bytes: u64) -> Permit<&Self> {
        let bytes = self.take(bytes);
        Permit {
            budget: self,
            bytes,
        }
    }
    /// As [`Self::acquire`], for public tables that outlive their wrap. The
    /// owner must bound all reservations so that the largest stage still fits.
    pub fn reserve(self: &Arc<Self>, bytes: u64) -> Permit<Arc<Self>> {
        let bytes = self.take(bytes);
        Permit {
            budget: self.clone(),
            bytes,
        }
    }
    fn take(&self, bytes: u64) -> u64 {
        let bytes = bytes.min(self.total);
        let mut state = self.lock();
        let ticket = state.next;
        state.next += 1;
        state.waiting.push_back(Waiter {
            ticket,
            overtaken: 0,
        });
        loop {
            let ahead = state.waiting.iter().take_while(|w| w.ticket != ticket);
            if state.free >= bytes && ahead.clone().all(|w| w.overtaken < OVERTAKES) {
                let ahead = ahead.count();
                state.waiting.remove(ahead);
                for waiter in state.waiting.range_mut(..ahead) {
                    waiter.overtaken += 1;
                }
                state.free -= bytes;
                // Those behind may fit as well.
                self.changed.notify_all();
                return bytes;
            }
            let guard = self.changed.wait(state);
            state = guard.unwrap_or_else(PoisonError::into_inner);
        }
    }
    fn lock(&self) -> MutexGuard<'_, State> {
        self.state.lock().unwrap_or_else(PoisonError::into_inner)
    }
}
impl<B: Deref<Target = Budget>> Drop for Permit<B> {
    fn drop(&mut self) {
        self.budget.lock().free += self.bytes;
        self.budget.changed.notify_all();
    }
}

#[test]
fn stages_never_exceed_the_budget() {
    use std::sync::atomic::{AtomicU64, Ordering::SeqCst};
    let budget = Budget::new(24);
    let (live, peak) = (AtomicU64::new(0), AtomicU64::new(0));
    std::thread::scope(|scope| {
        for _ in 0..6 {
            scope.spawn(|| {
                // The last request exceeds the budget and must run alone.
                for bytes in [13, 3, 8, 1, 99] {
                    let permit = budget.acquire(bytes);
                    let now = live.fetch_add(permit.bytes, SeqCst) + permit.bytes;
                    peak.fetch_max(now, SeqCst);
                    std::thread::yield_now();
                    live.fetch_sub(permit.bytes, SeqCst);
                }
            });
        }
    });
    assert!(peak.into_inner() <= 24);
    assert_eq!(budget.lock().free, 24);
    assert_eq!(Budget::new(0).acquire(5).bytes, 1);
}

#[test]
fn reservations_outlive_the_stage_that_made_them() {
    let budget = Arc::new(Budget::new(16));
    let resident = std::thread::scope(|scope| scope.spawn(|| budget.reserve(3)).join().unwrap());
    assert_eq!(budget.acquire(13).bytes, 13);
    assert_eq!(budget.lock().free, 13);
    drop(resident);
    assert_eq!(budget.lock().free, 16);
}

/// Two small wraps take turns, so one of their stages runs at any time. A
/// large stage still gets its turn, after a fixed number of theirs.
#[test]
fn a_large_stage_is_overtaken_a_bounded_number_of_times() {
    let budget = Budget::new(21);
    // Give up after a while, so that a broken queue fails the test.
    let queued = |n| {
        for _ in 0..2000 {
            if budget.lock().waiting.len() == n {
                return;
            }
            std::thread::sleep(std::time::Duration::from_millis(1));
        }
    };
    let large_runs = std::sync::atomic::AtomicBool::new(false);
    std::thread::scope(|scope| {
        let mut running = budget.acquire(3);
        let large = scope.spawn(|| {
            let permit = budget.acquire(20);
            large_runs.store(true, std::sync::atomic::Ordering::SeqCst);
            permit.bytes
        });
        queued(1);
        for _ in 0..OVERTAKES {
            // The next small stage starts before the last one ends.
            running = budget.acquire(3);
        }
        // One more waits, although it fits.
        let small = scope.spawn(|| {
            let permit = budget.acquire(3);
            assert!(large_runs.load(std::sync::atomic::Ordering::SeqCst));
            permit.bytes
        });
        queued(2);
        assert_eq!(budget.lock().free, 18);
        drop(running);
        assert_eq!((large.join().unwrap(), small.join().unwrap()), (20, 3));
    });
    let state = budget.lock();
    assert!(state.free == 21 && state.waiting.is_empty());
}
