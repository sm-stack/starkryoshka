use super::*;
use starkryoshka_leanvm_verifier::VerifierError;

impl opening::Resident for Tree {
    fn root(&self) -> Digest {
        self.root.map(Fp::from_u64)
    }
    fn siblings(&self, ids: &[usize]) -> std::result::Result<Vec<Digest>, VerifierError> {
        let ids: Vec<_> = ids.iter().map(|&i| i as u64).collect();
        self.siblings(&ids)
            .map(|v| v.into_iter().map(|d| d.map(Fp::from_u64)).collect())
            .map_err(|e| failure(e, VerifierError::MerkleRootMismatch))
    }
}

impl Gpu {
    fn guest(self: &Arc<Self>, rows: &[u64], width: u32) -> Result<Tree> {
        let count = u32::try_from(rows.len() / width as usize)?;
        let input = self.stream.clone_htod(rows)?;
        // SAFETY: The leaf and parent kernels populate contiguous levels
        // in order. The first read of any level follows its full write.
        let mut nodes = unsafe { self.stream.alloc(8 * count as usize - 4)? };
        launch!(
            self,
            "guest_leaves",
            grid(count),
            &input,
            &self.keys,
            &mut nodes,
            &width,
            &count
        )?;
        Tree::new(self.clone(), nodes, count, Some(Binary::Guest))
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
            return Ok(None);
        }
        self.0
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
        self.0
            .gpu
            .guest_nonce(capacity, mask)
            .map_err(|e| failure(e, VerifierError::GrindingNonce))
    }
}
