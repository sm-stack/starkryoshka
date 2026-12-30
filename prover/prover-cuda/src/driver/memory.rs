//! Accounting for the driver's stream-ordered pool, which backs every buffer.
use super::*;
use crate::pool::{Idle, reclaiming};
use cudarc::driver::{
    DevicePtrMut, DriverError,
    result::{device, mem_pool},
};
use sys::CUmemPool_attribute as Attribute;

impl Gpu {
    fn driver_pool(&self) -> Result<Option<sys::CUmemoryPool>> {
        let ctx = self.stream.context();
        ctx.bind_to_thread()?;
        if !ctx.has_async_alloc() {
            return Ok(None);
        }
        // SAFETY: The live context owns this device handle.
        Ok(Some(unsafe { device::get_mem_pool(ctx.cu_device()) }?))
    }

    // By default each synchronize returns freed blocks to the OS, so every
    // proof maps its multi-GiB codewords again. Keep them until a trim.
    pub(super) fn retain(&self) -> Result<()> {
        if let Some(pool) = self.driver_pool()? {
            let mut bytes = u64::MAX;
            let value = (&raw mut bytes).cast();
            // SAFETY: The pool is live and this attribute is a 64-bit integer.
            unsafe {
                mem_pool::set_attribute(pool, Attribute::CU_MEMPOOL_ATTR_RELEASE_THRESHOLD, value)
            }?;
        }
        Ok(())
    }

    // Free and total bytes. Blocks retained by the driver pool are free.
    pub(super) fn memory(&self) -> Result<(usize, usize)> {
        let (free, total) = self.stream.context().mem_get_info()?;
        let Some(pool) = self.driver_pool()? else {
            return Ok((free, total));
        };
        let read = |attribute| -> Result<u64> {
            let mut bytes = 0u64;
            // SAFETY: The pool is live and both attributes are 64-bit integers.
            unsafe { mem_pool::get_attribute(pool, attribute, (&raw mut bytes).cast()) }?;
            Ok(bytes)
        };
        let used = read(Attribute::CU_MEMPOOL_ATTR_USED_MEM_CURRENT)?;
        let reserved = read(Attribute::CU_MEMPOOL_ATTR_RESERVED_MEM_CURRENT)?;
        let retained = usize::try_from(reserved.saturating_sub(used))?;
        Ok(((free + retained).min(total), total))
    }

    // Drop idle leases, then return every unused block to the OS. The pool
    // can only release blocks whose stream-ordered frees have completed.
    // Returns whether it dropped a lease or another lane returned one during
    // the wait. Either way a further attempt can find more memory.
    pub(super) fn trim(&self) -> Result<bool> {
        let idle: Idle<Buf> = std::mem::take(&mut *self.pool.idle()?);
        let dropped = idle.words() > 0;
        drop(idle);
        self.stream.context().synchronize()?;
        if let Some(pool) = self.driver_pool()? {
            // SAFETY: The pool is live. Outstanding allocations are unaffected.
            unsafe { mem_pool::trim_to(pool, 0) }?;
        }
        Ok(dropped || self.pool.idle()?.words() > 0)
    }

    // Retained blocks can be too fragmented for a large request, so trim
    // before giving up.
    //
    // SAFETY: The caller must write every word before it is read.
    pub(super) unsafe fn alloc(&self, words: usize) -> Result<Buf> {
        const OOM: DriverError = DriverError(sys::CUresult::CUDA_ERROR_OUT_OF_MEMORY);
        let s = &self.stream;
        // SAFETY: Forwarded to the caller.
        let allocate = || match unsafe { s.alloc(words) } {
            Err(OOM) => Ok(None),
            result => Ok(Some(result?)),
        };
        let mut buf: Buf = reclaiming(allocate, || self.trim())?.ok_or(OOM)?;
        // The allocation is ordered on this stream only. Cudarc creates its
        // events unrecorded, and waiting on such an event does nothing.
        // Taking the pointer for a write records one after the allocation.
        drop(buf.device_ptr_mut(s));
        s.context().check_err()?;
        Ok(buf)
    }
}
