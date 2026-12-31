//! Least-recently-used store for values that are expensive to build and hold
//! device memory. Entries in use are never evicted, so the limits bound the
//! live values and not only the reachable ones.
use crate::Result;
use std::sync::{Arc, Condvar, Mutex, MutexGuard, OnceLock, PoisonError};

type Entries<K, V> = Vec<(K, Arc<Slot<V>>)>;

/// Device memory behind one entry.
#[derive(Clone, Copy, Debug, Default)]
pub(crate) struct Need {
    /// Bytes held for as long as the entry lives.
    pub resident: u64,
    /// Bytes of the largest stage that its wraps run beside all entries.
    pub stage: u64,
}

pub(crate) struct Cache<K: PartialEq, V> {
    capacity: usize,
    memory: u64,
    // Least recently used first.
    entries: Mutex<Entries<K, V>>,
    released: Condvar,
}
struct Slot<V> {
    need: Need,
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
    /// Keep at most `capacity` entries, and leave enough of `memory` free for
    /// the largest stage of every entry in use.
    pub fn new(capacity: usize, memory: u64) -> Self {
        Self {
            capacity: capacity.max(1),
            memory,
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
    /// Find or add `key`, evicting the oldest idle entries for lack of room.
    /// Blocks while the entries in use leave none. Hold no other lease or
    /// permit here. The caller checks that `need` fits on its own.
    pub fn lease(&self, key: K, need: Need) -> Lease<'_, K, V> {
        let mut entries = self.lock();
        while !self.fits(&entries, &key, need) {
            let idle = |e: &(K, Arc<Slot<V>>)| e.0 != key && Arc::strong_count(&e.1) == 1;
            if let Some(i) = entries.iter().position(idle) {
                let evicted = entries.remove(i);
                // Release its memory unlocked, and before waiting for others
                // that may need it.
                drop(entries);
                drop(evicted);
                entries = self.lock();
            } else {
                let guard = self.released.wait(entries);
                entries = guard.unwrap_or_else(PoisonError::into_inner);
            }
        }
        let entry = match entries.iter().position(|e| e.0 == key) {
            Some(i) => entries.remove(i),
            None => {
                let slot = Slot {
                    need,
                    value: OnceLock::new(),
                    building: Mutex::default(),
                };
                (key, Arc::new(slot))
            }
        };
        let slot = Some(entry.1.clone());
        entries.push(entry);
        Lease { cache: self, slot }
    }
    /// Whether `key` can be in use beside the other entries. This holds for
    /// all leases at any time, so each of their stages can run eventually.
    fn fits(&self, entries: &Entries<K, V>, key: &K, need: Need) -> bool {
        let others = || entries.iter().filter(|e| e.0 != *key).map(|e| &e.1);
        let resident: u64 = others().map(|slot| slot.need.resident).sum();
        let stages = others().filter(|slot| Arc::strong_count(slot) > 1);
        let stage = stages
            .map(|slot| slot.need.stage)
            .fold(need.stage, u64::max);
        let count = others().count();
        count == 0 || count < self.capacity && resident + need.resident + stage <= self.memory
    }
}

impl<K: PartialEq, V> Lease<'_, K, V> {
    /// The value, if it was already built.
    pub fn get(&self) -> Option<&V> {
        self.slot.as_ref()?.value.get()
    }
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
        let lease = cache.lease(key, Need::default());
        let (value, cached) = lease.get_or_build(|| Ok(Arc::new(key))).unwrap();
        (value.clone(), cached)
    }

    #[test]
    fn evicts_the_least_recently_used_entry() {
        let cache = Cache::new(2, 0);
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
        let cache = Cache::new(2, 0);
        let held = cache.lease(1, Need::default());
        held.get_or_build(|| Ok(Arc::new(1))).unwrap();
        touch(&cache, 2);
        // One is older, but only two is idle.
        touch(&cache, 3);
        assert!(touch(&cache, 1).1);

        let full = cache.lease(3, Need::default());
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
    fn every_stage_in_use_fits_beside_all_entries() {
        let small = Need {
            resident: 3,
            stage: 13,
        };
        let large = Need {
            resident: 4,
            stage: 20,
        };
        let cache = Cache::<u32, ()>::new(9, 28);
        let touch = |key, need| {
            let lease = cache.lease(key, need);
            lease.get_or_build(|| Ok(())).unwrap().1
        };
        // Five small entries leave the 13 units of a small stage.
        for key in 1..=5 {
            assert!(!touch(key, small));
        }
        assert_eq!(cache.len(), 5);
        assert!(!touch(6, small));
        assert_eq!(cache.len(), 5);
        // A large one needs 24 of 28 units and keeps a single small entry.
        let held = cache.lease(7, large);
        held.get_or_build(|| Ok(())).unwrap();
        assert_eq!(cache.len(), 2);
        assert!(touch(6, small));
        // Its stage also limits new small entries, which replace idle ones.
        assert!(!touch(8, small));
        assert_eq!(cache.len(), 2);
        let small_held = cache.lease(8, small);
        thread::scope(|scope| {
            let waiting = scope.spawn(|| touch(9, small));
            thread::sleep(Duration::from_millis(20));
            assert!(!waiting.is_finished());
            drop(small_held);
            assert!(!waiting.join().unwrap());
        });
        drop(held);
        for key in 1..=2 {
            assert!(!touch(key, small));
        }
        // An idle large entry only counts its table, and makes room for its
        // stage when it is used again.
        assert_eq!(cache.len(), 4);
        assert!(touch(7, large));
        assert_eq!(cache.len(), 2);
    }

    #[test]
    fn one_build_serves_concurrent_wraps() {
        let cache = Cache::new(1, 0);
        let builds = AtomicUsize::new(0);
        let hits = AtomicUsize::new(0);
        thread::scope(|scope| {
            for _ in 0..4 {
                scope.spawn(|| {
                    let lease = cache.lease(7, Need::default());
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
        let cache = Cache::<u32, ()>::new(1, 0);
        let lease = cache.lease(1, Need::default());
        assert!(lease.get_or_build(|| Err("build".into())).is_err());
        drop(lease);
        assert!(cache.lock().is_empty());
        let panics = || {
            cache
                .lease(1, Need::default())
                .get_or_build(|| panic!("build"))
                .is_ok()
        };
        assert!(std::panic::catch_unwind(std::panic::AssertUnwindSafe(panics)).is_err());
        assert!(cache.lock().is_empty());
        assert!(
            !cache
                .lease(1, Need::default())
                .get_or_build(|| Ok(()))
                .unwrap()
                .1
        );
        assert_eq!(cache.len(), 1);
    }
}
