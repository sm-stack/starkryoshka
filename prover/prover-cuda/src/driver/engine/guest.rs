use super::*;
use starkryoshka_leanvm_verifier::VerifierError;

struct GuestTree {
    tree: Tree,
    code: Buffer,
    width: u32,
}
impl GuestTree {
    fn gather(&self, ids: &[usize]) -> Result<Vec<u64>> {
        let gpu = &self.tree.gpu;
        let ids: Vec<_> = ids.iter().map(|&i| i as u64).collect();
        crate::paths::offsets(self.tree.leaves, self.tree.active_leaves, 2, &ids)?;
        let count = u32::try_from(ids.len() * self.width as usize)?;
        let indices = gpu.stream.clone_htod(&ids)?;
        let mut out = gpu.stream.alloc_zeros(count as usize)?;
        launch!(
            gpu,
            "guest_rows",
            grid(count),
            &*self.code,
            &indices,
            &mut out,
            &self.width,
            &count
        )?;
        Ok(gpu.stream.clone_dtoh(&out)?)
    }
}
impl opening::Resident for GuestTree {
    fn rows(&self, ids: &[usize]) -> std::result::Result<Vec<u64>, VerifierError> {
        self.gather(ids)
            .map_err(|e| failure(e, VerifierError::MerkleRootMismatch))
    }
    fn root(&self) -> Digest {
        self.tree.root.map(Fp::from_u64)
    }
    fn siblings(&self, ids: &[usize]) -> std::result::Result<Vec<Digest>, VerifierError> {
        let ids: Vec<_> = ids.iter().map(|&i| i as u64).collect();
        self.tree
            .siblings(&ids)
            .map(|v| v.into_iter().map(|d| d.map(Fp::from_u64)).collect())
            .map_err(|e| failure(e, VerifierError::MerkleRootMismatch))
    }
}

impl Gpu {
    fn guest(self: &Arc<Self>, rows: &[u64], width: u32) -> Result<GuestTree> {
        self.guest_code(self.upload(rows)?, width)
    }
    fn encode_guest(
        self: &Arc<Self>,
        message: &[u64],
        width: u32,
        mu: u32,
        basis: &[u64],
        depth: u32,
    ) -> Result<GuestTree> {
        let input = self.upload(message)?;
        let mut code = self.buffer((width as usize) << depth)?;
        let twists = self.stream.clone_htod(basis)?;
        launch!(
            self,
            "guest_replicate",
            grid(width << depth),
            &*input,
            &mut *code,
            &(width << mu)
        )?;
        drop(input);
        let cfg = |blocks| LaunchConfig {
            grid_dim: (blocks, 1, 1),
            block_dim: (256, 1, 1),
            shared_mem_bytes: 0,
        };
        for bit in (8..mu).rev() {
            launch!(
                self,
                "guest_bytes",
                cfg(1 << (depth - 9)),
                &mut *code,
                &twists,
                &mu,
                &bit,
                &width
            )?;
        }
        for low in [4u32, 0] {
            let layers = (mu - low).min(4);
            if layers != 0 {
                launch!(
                    self,
                    "guest_nibbles",
                    cfg(1 << (depth - layers)),
                    &mut *code,
                    &twists,
                    &mu,
                    &low,
                    &layers,
                    &width
                )?;
            }
        }
        self.guest_code(code, width)
    }
    fn guest_code(self: &Arc<Self>, input: Buffer, width: u32) -> Result<GuestTree> {
        let count = u32::try_from(input.len() / width as usize)?;
        // SAFETY: The leaf and parent kernels populate contiguous levels
        // in order. The first read of any level follows its full write.
        let mut nodes = self.buffer(8 * count as usize - 4)?;
        launch!(
            self,
            "guest_leaves",
            grid(count),
            &*input,
            &self.keys,
            &mut *nodes,
            &width,
            &count
        )?;
        let tree = Tree::new(self.clone(), nodes, count, Some(Binary::Guest))?;
        Ok(GuestTree {
            tree,
            code: input,
            width,
        })
    }
    fn guest_nonce(&self, capacity: Digest, mask: u64) -> Result<Option<u64>> {
        const WINDOW: u32 = 1 << 18;
        let input = self.stream.clone_htod(&lanes(&capacity))?;
        let mut best = self.stream.clone_htod(&[u64::MAX])?;
        let mut start = 0u64;
        while let Some(next) = start.checked_add(u64::from(WINDOW)) {
            launch!(
                self,
                "guest_grind",
                grid(WINDOW),
                &input,
                &self.keys,
                &mut best,
                &start,
                &mask
            )?;
            let n = self.read(&best, 0..1)?[0];
            if n != u64::MAX {
                return Ok(Some(n));
            }
            start = next;
        }
        Ok(None)
    }
}
impl opening::Accelerator for Provider {
    fn encode_tree(
        &self,
        message: &[u64],
        width: usize,
        mu: usize,
        basis: &[u64],
    ) -> std::result::Result<Option<Box<dyn opening::Resident>>, VerifierError> {
        if !matches!(width, 48 | 64)
            || !(4..=21).contains(&mu)
            || message.len() != width << mu
            || !basis.len().is_multiple_of(mu)
        {
            crate::metrics::declined();
            return Ok(None);
        }
        let depth = basis.len() / mu;
        if !(mu..=21).contains(&depth) {
            crate::metrics::declined();
            return Ok(None);
        }
        self.engine()
            .gpu
            .encode_guest(message, width as u32, mu as u32, basis, depth as u32)
            .map(|tree| Some(Box::new(tree) as Box<dyn opening::Resident>))
            .map_err(|e| failure(e, VerifierError::MerkleRootMismatch))
    }
    fn tree(
        &self,
        rows: &[u64],
        width: usize,
    ) -> std::result::Result<Option<Box<dyn opening::Resident>>, VerifierError> {
        if !matches!(width, 48 | 64)
            || !rows.len().is_multiple_of(width)
            || !(rows.len() / width).is_power_of_two()
            || rows.len() > 1 << 27
        {
            crate::metrics::declined();
            return Ok(None);
        }
        self.engine()
            .gpu
            .guest(rows, width as u32)
            .map(|tree| Some(Box::new(tree) as Box<dyn opening::Resident>))
            .map_err(|e| failure(e, VerifierError::MerkleRootMismatch))
    }
    fn grind(
        &self,
        capacity: Digest,
        mask: u64,
    ) -> std::result::Result<Option<u64>, VerifierError> {
        self.engine()
            .gpu
            .guest_nonce(capacity, mask)
            .map_err(|e| failure(e, VerifierError::GrindingNonce))
    }
}
