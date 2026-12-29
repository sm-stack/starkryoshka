//! Exact-size leases. A buffer returns only after its last owner drops it.
//! The default stream orders reuse, and BEEP joins its consumer before return.
use super::*;
use cudarc::driver::DriverError;
use std::ops::{Deref, DerefMut};

const CHUNK: usize = 1 << 21; // 16 MiB
const IDLE: usize = 1 << 29; // at most 4 GiB of unused allocations
#[derive(Default)]
pub(in crate::driver) struct Pool {
    idle: Mutex<Vec<Buf>>,
    staging: Mutex<Option<cudarc::driver::PinnedHostSlice<u64>>>,
}

pub(super) struct Buffer {
    pool: Arc<Pool>,
    buf: Option<Buf>,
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
        // An oversized lease can never be cached. Leave smaller leases intact.
        if self.len() > IDLE {
            return;
        }
        if let Ok(mut idle) = self.pool.idle.lock() {
            let buf = self.buf.take().unwrap();
            while idle.iter().map(Buf::len).sum::<usize>() + buf.len() > IDLE {
                idle.remove(0);
            }
            idle.push(buf);
        }
    }
}
impl Gpu {
    pub(super) fn trim(&self) -> Result<()> {
        self.pool
            .idle
            .lock()
            .map_err(|_| "buffer cache poisoned")?
            .clear();
        Ok(())
    }
    // Every caller must overwrite the complete live region before reading it.
    pub(super) fn buffer(&self, n: usize) -> Result<Buffer> {
        let mut idle = self.pool.idle.lock().map_err(|_| "buffer cache poisoned")?;
        let buf = if let Some(i) = idle.iter().position(|b| b.len() == n) {
            idle.swap_remove(i)
        } else {
            drop(idle); // trim takes the same lock on an allocation failure.
            // SAFETY: Internal scratch only. Each producer initializes its
            // exact-size output before exposing it to a consumer.
            let allocate = || unsafe { self.stream.alloc(n) };
            match allocate() {
                Err(DriverError(sys::CUresult::CUDA_ERROR_OUT_OF_MEMORY)) => {
                    self.trim()?;
                    self.stream.synchronize()?;
                    allocate()?
                }
                result => result?,
            }
        };
        Ok(Buffer {
            pool: self.pool.clone(),
            buf: Some(buf),
        })
    }
    pub(super) fn upload(&self, data: &[u64]) -> Result<Buffer> {
        let mut out = self.buffer(data.len())?;
        let s = &self.stream;
        if data.len() < CHUNK || !data.len().is_multiple_of(CHUNK) {
            s.memcpy_htod(data, &mut *out)?;
            return Ok(out);
        }
        let mut slot = self
            .pool
            .staging
            .lock()
            .map_err(|_| "pinned staging poisoned")?;
        if slot.is_none() {
            let mut host = pinned(s, CHUNK)?;
            // Initialize the allocation before obtaining a Rust slice.
            s.memcpy_dtoh(&s.alloc_zeros::<u64>(CHUNK)?, &mut host)?;
            *slot = Some(host);
        }
        let host = slot.as_mut().unwrap();
        for (i, src) in data.as_chunks::<CHUNK>().0.iter().enumerate() {
            // cudarc 0.19.10 does not track this copy on the default stream.
            s.synchronize()?;
            host.as_mut_slice()?.copy_from_slice(src);
            s.memcpy_htod(&*host, &mut out.slice_mut(i * CHUNK..(i + 1) * CHUNK))?;
        }
        s.synchronize()?;
        Ok(out)
    }
}
