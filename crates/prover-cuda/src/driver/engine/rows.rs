use super::*;
use crate::rows::{BLOCK, Plan};
use starkryoshka_rvm::RvmError;

struct Session {
    gpu: Arc<Gpu>,
    table: Buf,
    base: bool,
    height: usize,
    width: usize,
    offset: usize,
    code: Buf,
    blocks: Buf,
    constants: Buf,
    scratch: Buf,
    slots: u32,
}

impl Provider {
    fn prepare(&self, job: row::Job<'_>) -> Result<Option<Box<dyn row::Rows>>> {
        let Some(p) = Plan::new(job)? else {
            return Ok(None);
        };
        let gpu = &self.0.gpu;
        let s = &gpu.stream;
        let words = p.height / 2 * 9 * 3 * p.slots;
        // The scratch indices in row_samples are 32-bit word offsets.
        u32::try_from(words)?;
        // SAFETY: The straight-line compiler assigns each lane's scratch
        // slots on first definition, before any instruction reads them.
        let scratch = unsafe { s.alloc(words)? };
        Ok(Some(Box::new(Session {
            gpu: gpu.clone(),
            table: s.clone_htod(&p.base)?,
            base: true,
            height: p.height,
            width: p.width,
            offset: 0,
            code: s.clone_htod(p.code.as_flattened())?,
            blocks: s.clone_htod(p.blocks.as_flattened())?,
            constants: s.clone_htod(&ef_words(&p.constants))?,
            scratch,
            slots: u32::try_from(p.slots)?,
        })))
    }
}

impl row::Accelerator for Provider {
    fn start(
        &self,
        job: row::Job<'_>,
    ) -> std::result::Result<Option<Box<dyn row::Rows>>, RvmError> {
        self.prepare(job)
            .map_err(|e| failure(e, RvmError::Relation))
    }
}
impl Session {
    fn evaluate(&mut self, eq: &[Ef], skip: u16) -> Result<[Ef; 9]> {
        if eq.len() != self.height / 2 || self.height < 2 * BLOCK {
            return Err("row evaluation dimensions".into());
        }
        let blocks = u32::try_from(eq.len() / BLOCK)?;
        let cfg = |n| LaunchConfig {
            grid_dim: (n, 9, 1),
            block_dim: (BLOCK as u32, 1, 1),
            shared_mem_bytes: 0,
        };
        let s = &self.gpu.stream;
        let weights = s.clone_htod(&ef_words(eq))?;
        let mut partial = s.alloc_zeros::<u64>(27 * blocks as usize)?;
        let mut sums = s.alloc_zeros(27)?;
        let descriptors = self
            .blocks
            .slice(2 * self.offset..2 * (self.offset + blocks as usize));
        launch!(
            self.gpu,
            "row_samples",
            cfg(blocks),
            &self.table,
            &weights,
            &descriptors,
            &self.code,
            &self.constants,
            &mut self.scratch,
            &mut partial,
            &self.slots,
            &u32::from(self.base),
            &u32::from(skip)
        )?;
        launch!(
            self.gpu,
            "zero_reduce",
            cfg(1),
            &partial,
            &mut sums,
            &blocks
        )?;
        Ok(extensions(&s.clone_dtoh(&sums)?).try_into().unwrap())
    }
    fn advance(&mut self, coin: Ef, tail: &mut [Ef]) -> Result<()> {
        let n = self.height / 2;
        let count = u32::try_from(n * self.width)?;
        if n < BLOCK || tail.len() != if n == BLOCK { count as usize } else { 0 } {
            return Err("row fold dimensions".into());
        }
        let s = &self.gpu.stream;
        let challenge = s.clone_htod(&lanes(&coin.0))?;
        // SAFETY: Both fold variants initialize all three limbs of every cell.
        let mut next = unsafe { s.alloc(3 * count as usize)? };
        let name = if self.base {
            "row_fold_base"
        } else {
            "zero_fold"
        };
        launch!(
            self.gpu,
            name,
            grid(count),
            &self.table,
            &mut next,
            &challenge,
            &count
        )?;
        self.base = false;
        self.table = next;
        self.height = n;
        self.offset += n / BLOCK;
        if !tail.is_empty() {
            let values = extensions(&s.clone_dtoh(&self.table)?);
            for (i, dst) in tail.chunks_exact_mut(self.width).enumerate() {
                for (col, v) in dst.iter_mut().enumerate() {
                    *v = values[col * n + i];
                }
            }
        }
        Ok(())
    }
}
impl row::Rows for Session {
    fn samples(&mut self, eq: &[Ef], skip: u16) -> std::result::Result<[Ef; 9], RvmError> {
        self.evaluate(eq, skip)
            .map_err(|e| failure(e, RvmError::Relation))
    }
    fn fold(&mut self, coin: Ef, tail: &mut [Ef]) -> std::result::Result<(), RvmError> {
        self.advance(coin, tail)
            .map_err(|e| failure(e, RvmError::Relation))
    }
}
