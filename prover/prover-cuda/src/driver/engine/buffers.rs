//! Exact-size leases. A buffer returns only after its last owner drops it.
//! Cudarc's per-buffer events order reuse across lanes, and [`Slot::ready`]
//! orders the allocation itself.
use super::*;
use crate::{
    paths::{is_zero, runs},
    pool::Idle,
};
use cudarc::driver::{CudaEvent, CudaViewMut, PinnedHostSlice};
use rayon::prelude::*;
use std::{
    mem::ManuallyDrop,
    ops::{Deref, DerefMut},
};

const CHUNK: usize = 1 << 20; // 8 MiB
const RING: usize = 4;
// Workers share one chunk in 512 KiB pieces.
const PIECE: usize = 1 << 16;
// The driver stages shorter copies itself.
const PAGEABLE: usize = 1 << 17;

#[derive(Default)]
pub(in crate::driver) struct Pool {
    idle: Mutex<Idle<Slot>>,
    staging: Mutex<Vec<Staging>>,
}
impl Pool {
    pub(in crate::driver) fn idle(&self) -> Result<std::sync::MutexGuard<'_, Idle<Slot>>> {
        Ok(self.idle.lock().map_err(|_| "buffer cache poisoned")?)
    }
}

// Cudarc creates a buffer's own events unrecorded, and waiting on such an
// event does nothing. A lease that fails before its first use would then
// reach another stream with no order after its allocation.
pub(in crate::driver) struct Slot {
    buf: Buf,
    ready: CudaEvent,
}

// The host may touch the pinned buffer only after its last copy is done.
struct Staging {
    host: ManuallyDrop<PinnedHostSlice<u64>>,
    done: CudaEvent,
}
impl Drop for Staging {
    fn drop(&mut self) {
        // Leak the buffer if its last copy cannot be shown to be done.
        if self.done.synchronize().is_ok() {
            // SAFETY: This is the only drop, and nothing uses `host` after it.
            unsafe { ManuallyDrop::drop(&mut self.host) };
        }
    }
}

pub(super) struct Buffer {
    pool: Arc<Pool>,
    slot: Option<Slot>,
    bridge: bool,
}
impl Deref for Buffer {
    type Target = Buf;
    fn deref(&self) -> &Buf {
        &self.slot.as_ref().unwrap().buf
    }
}
impl DerefMut for Buffer {
    fn deref_mut(&mut self) -> &mut Buf {
        &mut self.slot.as_mut().unwrap().buf
    }
}
impl Drop for Buffer {
    fn drop(&mut self) {
        if let Ok(mut idle) = self.pool.idle.lock() {
            let slot = self.slot.take().unwrap();
            let words = slot.buf.len();
            idle.put(slot, words, self.bridge);
        }
    }
}
impl Gpu {
    // Every caller must overwrite the complete live region before reading it.
    pub(super) fn buffer(&self, n: usize) -> Result<Buffer> {
        self.lease(n, false)
    }
    pub(super) fn lease(&self, n: usize, bridge: bool) -> Result<Buffer> {
        let cached = self.pool.idle()?.take(n, bridge);
        let hit = cached.is_some();
        let start = Instant::now();
        // A slot that fails here is freed on its own stream, never recycled.
        // The hash stream uses leases only after work submitted here.
        let slot = if let Some(slot) = cached {
            self.stream.wait(&slot.ready)?;
            slot
        } else {
            // SAFETY: Internal scratch only. Each producer initializes its
            // exact-size output before exposing it to a consumer.
            let buf = unsafe { self.alloc(n) }?;
            let ready = self.stream.record_event(None)?;
            Slot { buf, ready }
        };
        if bridge {
            crate::metrics::bridge_lease(hit, start.elapsed());
        }
        Ok(Buffer {
            pool: self.pool.clone(),
            slot: Some(slot),
            bridge,
        })
    }
    pub(super) fn upload(&self, data: &[u64]) -> Result<Buffer> {
        let mut out = self.buffer(data.len())?;
        self.copy(data, &mut out.as_view_mut())?;
        Ok(out)
    }

    fn staging(&self) -> Result<Staging> {
        let lock = || self.pool.staging.lock();
        if let Some(slot) = lock().map_err(|_| "pinned staging poisoned")?.pop() {
            return Ok(slot);
        }
        let done = self.stream.context().new_event(None)?;
        let mut host = pinned(&self.stream, CHUNK)?;
        // SAFETY: The allocation holds CHUNK words and no copy uses it yet.
        // This initializes them before the first slice is formed.
        unsafe { host.as_mut_ptr()?.write_bytes(0, CHUNK) };
        Ok(Staging {
            host: ManuallyDrop::new(host),
            done,
        })
    }

    /// Copy a prefix and clear the rest of the destination.
    pub(super) fn copy_padded(&self, data: &[u64], dst: &mut Buf) -> Result<()> {
        if data.len() < dst.len() {
            self.stream.memset_zeros(&mut dst.slice_mut(data.len()..))?;
        }
        self.copy(data, &mut dst.slice_mut(..data.len()))
    }

    // Fill one pinned chunk while earlier ones are in flight. Tables are
    // column-major with padded rows and many constant zero columns, so pieces
    // that are entirely zero are cleared on the device instead. The source is
    // fully read on return, but the last copies may still be pending. They
    // precede any later use of `dst` through its write event.
    //
    // Rayon can run another proof on this thread while it waits, so callers
    // must not hold a lock here. The ring is owned, never locked.
    pub(super) fn copy(&self, data: &[u64], dst: &mut CudaViewMut<'_, u64>) -> Result<()> {
        let s = &self.stream;
        if data.len() < PAGEABLE {
            return Ok(s.memcpy_htod(data, dst)?);
        }
        let mut ring = Vec::with_capacity(RING);
        for (i, src) in data.chunks(CHUNK).enumerate() {
            if i < RING {
                ring.push(self.staging()?);
            }
            let slot = &mut ring[i % RING];
            slot.done.synchronize()?;
            let host = &mut slot.host.as_mut_slice()?[..src.len()];
            let zero: Vec<bool> = host
                .par_chunks_mut(PIECE)
                .zip(src.par_chunks(PIECE))
                .map(|(dst, src)| {
                    let zero = is_zero(src);
                    if !zero {
                        dst.copy_from_slice(src);
                    }
                    zero
                })
                .collect();
            let sent = runs(&zero, PIECE, src.len()).try_for_each(|(at, zero)| {
                let start = i * CHUNK;
                let mut dst = dst.slice_mut(start + at.start..start + at.end);
                if zero {
                    s.memset_zeros(&mut dst)
                } else {
                    s.memcpy_htod(&host[at], &mut dst)
                }
            });
            if let Err(e) = slot.done.record(s) {
                // The event still names an older copy, so only the stream can
                // show that this one is done. Leak the ring if it cannot.
                if s.synchronize().is_err() {
                    std::mem::forget(ring);
                }
                return Err(e.into());
            }
            sent?;
        }
        let staging = self.pool.staging.lock();
        staging.map_err(|_| "pinned staging poisoned")?.extend(ring);
        Ok(())
    }
}
