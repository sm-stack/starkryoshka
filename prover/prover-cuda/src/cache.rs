//! Least-recently-used store for values that are expensive to build and hold
//! device memory. Entries in use are never evicted, so the capacity bounds
//! the live values and not only the reachable ones.
use crate::Result;
use std::sync::{Arc, Condvar, Mutex, MutexGuard, OnceLock, PoisonError};

type Entries<K, V> = Vec<(K, Arc<Slot<V>>)>;

pub(crate) struct Cache<K: PartialEq, V> {
    capacity: usize,
    // Least recently used first.
    entries: Mutex<Entries<K, V>>,
    released: Condvar,
}
struct Slot<V> {
    value: OnceLock<V>,
    building: Mutex<()>,
}

/// Keeps one entry alive for the duration of a wrap.
pub(crate) struct Lease<'a, K: PartialEq, V> {
    cache: &'a Cache<K, V>,
    // Empty only while dropping.
    slot: Option<Arc<Slot<V>>>,
}

impl<K: PartialEq, V> Cache<K, V> {
    pub fn new(capacity: usize) -> Self {
        Self {
            capacity: capacity.max(1),
            entries: Mutex::default(),
            released: Condvar::new(),
        }
    }
    pub fn capacity(&self) -> usize {
        self.capacity
    }
    /// Number of finished values.
    pub fn len(&self) -> usize {
        let entries = self.lock();
        entries.iter().filter(|e| e.1.value.get().is_some()).count()
    }
    fn lock(&self) -> MutexGuard<'_, Entries<K, V>> {
        self.entries.lock().unwrap_or_else(PoisonError::into_inner)
    }
    /// Find or add `key`, evicting the oldest idle entry when full. Blocks
    /// while every entry is in use. Hold no other lease or permit here.
    pub fn lease(&self, key: K) -> Lease<'_, K, V> {
        let mut evicted = None;
        let mut entries = self.lock();
        let entry = loop {
            if let Some(i) = entries.iter().position(|e| e.0 == key) {
                break entries.remove(i);
            }
            if entries.len() >= self.capacity {
                let idle = entries.iter().position(|e| Arc::strong_count(&e.1) == 1);
                let Some(i) = idle else {
                    let guard = self.released.wait(entries);
                    entries = guard.unwrap_or_else(PoisonError::into_inner);
                    continue;
                };
                evicted = Some(entries.remove(i));
            }
            let slot = Slot {
                value: OnceLock::new(),
                building: Mutex::default(),
            };
            break (key, Arc::new(slot));
        };
        let slot = Some(entry.1.clone());
        entries.push(entry);
        drop(entries);
        // Release its memory before the caller builds a replacement.
        drop(evicted);
        Lease { cache: self, slot }
    }
}

impl<K: PartialEq, V> Lease<'_, K, V> {
    /// The value, and whether it already existed. Concurrent callers for one
    /// key wait for a single build. A failed build leaves nothing behind.
    pub fn get_or_build(&self, build: impl FnOnce() -> Result<V>) -> Result<(&V, bool)> {
        let slot = self.slot.as_ref().unwrap();
        let _building = slot.building.lock().unwrap_or_else(PoisonError::into_inner);
        if let Some(value) = slot.value.get() {
            return Ok((value, true));
        }
        let value = build()?;
        Ok((slot.value.get_or_init(|| value), false))
    }
}
impl<K: PartialEq, V> Drop for Lease<'_, K, V> {
    fn drop(&mut self) {
        let mut entries = self.cache.lock();
        let slot = self.slot.take().unwrap();
        // The store and this lease are the last owners of a failed build.
        if slot.value.get().is_none() && Arc::strong_count(&slot) == 2 {
            entries.retain(|e| !Arc::ptr_eq(&e.1, &slot));
        }
        drop(slot);
        self.cache.released.notify_all();
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::{
        sync::atomic::{AtomicUsize, Ordering::SeqCst},
        thread,
        time::Duration,
    };

    fn touch(cache: &Cache<u32, Arc<u32>>, key: u32) -> (Arc<u32>, bool) {
        let lease = cache.lease(key);
        let (value, cached) = lease.get_or_build(|| Ok(Arc::new(key))).unwrap();
        (value.clone(), cached)
    }

    #[test]
    fn evicts_the_least_recently_used_entry() {
        let cache = Cache::new(2);
        let one = touch(&cache, 1).0;
        assert!(!touch(&cache, 2).1);
        assert!(touch(&cache, 1).1);
        // Two is now the oldest.
        assert!(!touch(&cache, 3).1);
        assert_eq!(cache.len(), 2);
        assert!(touch(&cache, 1).1);
        assert_eq!(Arc::strong_count(&one), 2);
        assert!(!touch(&cache, 2).1);
        assert!(touch(&cache, 1).1);
        assert!(!touch(&cache, 3).1);
        assert!(!touch(&cache, 2).1);
        // Eviction dropped the stored value.
        assert_eq!(Arc::strong_count(&one), 1);
        assert_eq!(cache.len(), 2);
    }

    #[test]
    fn entries_in_use_are_never_evicted() {
        let cache = Cache::new(2);
        let held = cache.lease(1);
        held.get_or_build(|| Ok(Arc::new(1))).unwrap();
        touch(&cache, 2);
        // One is older, but only two is idle.
        touch(&cache, 3);
        assert!(touch(&cache, 1).1);

        let full = cache.lease(3);
        thread::scope(|scope| {
            let waiting = scope.spawn(|| touch(&cache, 4).1);
            thread::sleep(Duration::from_millis(20));
            assert!(!waiting.is_finished());
            // A hit needs no room.
            assert!(touch(&cache, 1).1);
            drop(full);
            assert!(!waiting.join().unwrap());
        });
        assert_eq!(cache.len(), 2);
        assert!(touch(&cache, 1).1);
    }

    #[test]
    fn one_build_serves_concurrent_wraps() {
        let cache = Cache::new(1);
        let builds = AtomicUsize::new(0);
        let hits = AtomicUsize::new(0);
        thread::scope(|scope| {
            for _ in 0..4 {
                scope.spawn(|| {
                    let lease = cache.lease(7);
                    let build = || {
                        builds.fetch_add(1, SeqCst);
                        thread::sleep(Duration::from_millis(5));
                        Ok(())
                    };
                    let (_, cached) = lease.get_or_build(build).unwrap();
                    hits.fetch_add(usize::from(cached), SeqCst);
                });
            }
        });
        assert_eq!((builds.into_inner(), hits.into_inner()), (1, 3));
    }

    #[test]
    fn failed_builds_leave_no_entry() {
        let cache = Cache::<u32, ()>::new(1);
        let lease = cache.lease(1);
        assert!(lease.get_or_build(|| Err("build".into())).is_err());
        drop(lease);
        assert!(cache.lock().is_empty());
        let panics = || cache.lease(1).get_or_build(|| panic!("build")).is_ok();
        assert!(std::panic::catch_unwind(std::panic::AssertUnwindSafe(panics)).is_err());
        assert!(cache.lock().is_empty());
        assert!(!cache.lease(1).get_or_build(|| Ok(())).unwrap().1);
        assert_eq!(cache.len(), 1);
    }
}
