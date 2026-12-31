//! Admit concurrent proof stages by the device memory they need.
use std::{
    ops::Deref,
    sync::{Arc, Condvar, Mutex, PoisonError},
};

/// Bytes shared by all concurrent stages.
pub struct Budget {
    free: Mutex<u64>,
    released: Condvar,
    total: u64,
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
            free: Mutex::new(total),
            released: Condvar::new(),
            total,
        }
    }
    pub fn total(&self) -> u64 {
        self.total
    }
    /// Block until `bytes` are free. A stage larger than the budget runs alone.
    /// Any stage that fits may pass a larger waiter, so a proof past its first
    /// stage can always finish. Hold one permit at a time, and never wait on a
    /// prover pool worker: the holder may need that worker to make progress.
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
        let free = self.free.lock().unwrap_or_else(PoisonError::into_inner);
        let mut free = self
            .released
            .wait_while(free, |free| *free < bytes)
            .unwrap_or_else(PoisonError::into_inner);
        *free -= bytes;
        bytes
    }
}
impl<B: Deref<Target = Budget>> Drop for Permit<B> {
    fn drop(&mut self) {
        let free = self.budget.free.lock();
        *free.unwrap_or_else(PoisonError::into_inner) += self.bytes;
        self.budget.released.notify_all();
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
    assert_eq!(*budget.free.lock().unwrap(), 24);
    assert_eq!(Budget::new(0).acquire(5).bytes, 1);
}

#[test]
fn reservations_outlive_the_stage_that_made_them() {
    let budget = Arc::new(Budget::new(16));
    let resident = std::thread::scope(|scope| scope.spawn(|| budget.reserve(3)).join().unwrap());
    assert_eq!(budget.acquire(13).bytes, 13);
    assert_eq!(*budget.free.lock().unwrap(), 13);
    drop(resident);
    assert_eq!(*budget.free.lock().unwrap(), 16);
}
