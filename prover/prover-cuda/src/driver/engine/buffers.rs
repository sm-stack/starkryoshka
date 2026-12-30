//! Exact-size leases. A buffer returns only after its last owner drops it.
//! Cudarc's per-buffer events order reuse across lanes. [`Gpu::alloc`] records
//! the first one, so even an untouched lease can move to another stream.
use super::*;
use crate::pool::Idle;
use cudarc::driver::{CudaEvent, CudaViewMut, PinnedHostSlice};
use rayon::prelude::*;
use std::ops::{Deref, DerefMut};

const CHUNK: usize = 1 << 20; // 8 MiB
const RING: usize = 4;
// Workers share one chunk in 512 KiB pieces.
const PIECE: usize = 1 << 16;
// The driver stages shorter copies itself.
const PAGEABLE: usize = 1 << 17;

#[derive(Default)]
pub(in crate::driver) struct Pool {
    idle: Mutex<Idle<Buf>>,
    staging: Mutex<Vec<Staging>>,
}
impl Pool {
    pub(in crate::driver) fn idle(&self) -> Result<std::sync::MutexGuard<'_, Idle<Buf>>> {
        Ok(self.idle.lock().map_err(|_| "buffer cache poisoned")?)
    }
}

// The host may touch the pinned buffer only after its last copy is done.
struct Staging {
    host: PinnedHostSlice<u64>,
    done: CudaEvent,
}
impl Drop for Staging {
    fn drop(&mut self) {
        // Freeing the buffer must not race with a copy on an error path.
        // `copy` drains the stream itself if it cannot record this event.
        let _ = self.done.synchronize();
    }
}

pub(super) struct Buffer {
    pool: Arc<Pool>,
    buf: Option<Buf>,
    bridge: bool,
}
impl Deref for Buffer {
    type Target = Buf;
    fn deref(&self) -> &Buf {
        self.buf.as_ref().unwrap()
    }
}
impl DerefMut for Buffer {
    fn deref_mut(&mut self) -> &mut Buf {
        self.buf.as_mut().unwrap()
    }
}
impl Drop for Buffer {
    fn drop(&mut self) {
        if let Ok(mut idle) = self.pool.idle.lock() {
            let buf = self.buf.take().unwrap();
            let words = buf.len();
            idle.put(buf, words, self.bridge);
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
        let buf = if let Some(buf) = cached {
            buf
        } else {
            // SAFETY: Internal scratch only. Each producer initializes its
            // exact-size output before exposing it to a consumer.
            unsafe { self.alloc(n) }?
        };
        if bridge {
            crate::metrics::bridge_lease(hit, start.elapsed());
        }
        Ok(Buffer {
            pool: self.pool.clone(),
            buf: Some(buf),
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
        let mut host = pinned(&self.stream, CHUNK)?;
        // SAFETY: The allocation holds CHUNK words and no copy uses it yet.
        // This initializes them before the first slice is formed.
        unsafe { host.as_mut_ptr()?.write_bytes(0, CHUNK) };
        Ok(Staging {
            host,
            done: self.stream.context().new_event(None)?,
        })
    }

    // Fill one pinned chunk while earlier ones are in flight. The source is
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
            host.par_chunks_mut(PIECE)
                .zip(src.par_chunks(PIECE))
                .for_each(|(dst, src)| dst.copy_from_slice(src));
            let start = i * CHUNK;
            let sent = s.memcpy_htod(&*host, &mut dst.slice_mut(start..start + src.len()));
            if let Err(e) = slot.done.record(s) {
                // The event still names an older copy. Wait for this one
                // before the ring frees its buffers.
                let _ = s.synchronize();
                return Err(e.into());
            }
            sent?;
        }
        let staging = self.pool.staging.lock();
        staging.map_err(|_| "pinned staging poisoned")?.extend(ring);
        Ok(())
    }
}
