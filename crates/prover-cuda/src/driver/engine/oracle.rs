use super::*;

struct Oracle {
    tree: Tree,
    code: Buf,
    a: u32,
    b: u32,
    degree: u32,
}

impl Resident for Oracle {
    fn root(&self) -> Digest {
        self.tree.root.map(Fp::from_u64)
    }
    fn open(&self, ids: &[u64]) -> std::result::Result<(Vec<Fp>, Vec<Digest>), whir::Error> {
        self.gather(ids)
            .map_err(|e| failure(e, whir::Error::Encoding))
    }
}

impl Oracle {
    fn gather(&self, ids: &[u64]) -> Result<(Vec<Fp>, Vec<Digest>)> {
        // Validate all indices before using them for either device lookup.
        let siblings = self
            .tree
            .siblings(ids)?
            .into_iter()
            .map(|d| d.map(Fp::from_u64))
            .collect();
        let gpu = &self.tree.gpu;
        let count = u32::try_from(ids.len() * 16 * self.degree as usize)?;
        let indices = gpu.stream.clone_htod(ids)?;
        let mut out = gpu.stream.alloc_zeros(count as usize)?;
        launch!(
            gpu,
            "open_rows",
            grid(count),
            &self.code,
            &indices,
            &mut out,
            &self.a,
            &self.b,
            &self.degree,
            &count
        )?;
        let rows = gpu
            .stream
            .clone_dtoh(&out)?
            .into_iter()
            .map(Fp::from_u64)
            .collect();
        Ok((rows, siblings))
    }
}

impl Engine {
    fn oracle(&self, table: Table<'_>, b: u32) -> Result<Arc<dyn Resident>> {
        let gpu = &self.gpu;
        let s = &gpu.stream;
        let (input, mut a, degree) = match table {
            Table::Base(v) => (s.clone_htod(&lanes(v))?, v.len().ilog2(), 1u32),
            Table::Extension(v) => {
                let mut input = s.alloc_zeros(3 * v.len())?;
                for i in 0..3 {
                    let limb: Vec<_> = v.iter().map(|x| x.0[i].as_u64()).collect();
                    s.memcpy_htod(&limb, &mut input.slice_mut(i * v.len()..(i + 1) * v.len()))?;
                }
                (input, v.len().ilog2(), 3)
            }
        };
        let total = degree << b;
        let mut code = s.alloc_zeros(total as usize)?;
        // Preserve the benchmark's 64-column fast path for n26 and n22.
        let fast = degree == 1 && b == a + 2 && matches!(a, 22 | 26);
        let (tw, p) = if fast {
            a -= 4;
            powers(a)?
        } else {
            (twiddles(a)?, shifts(a, b)?)
        };
        let tw = s.clone_htod(&tw)?;
        let p = s.clone_htod(&p)?;
        if fast {
            launch!(
                gpu,
                "cosets",
                grid(total / 8),
                &input,
                &p,
                &tw,
                &mut code,
                &(1u32 << a)
            )?;
        } else {
            launch!(
                gpu,
                "scale_cosets",
                grid(total),
                &input,
                &p,
                &mut code,
                &a,
                &b
            )?;
        }
        let mut size = 1u32 << a;
        while size > 1024 {
            if size >= 16384 {
                size /= 16;
                launch!(gpu, "dif_global", grid(total / 8), &mut code, &tw, &size)?;
            } else {
                size /= 2;
                launch!(gpu, "dif_pair", grid(total / 2), &mut code, &tw, &size)?;
            }
        }
        launch!(gpu, "dif_tile", grid(total / 4), &mut code, &tw)?;
        let leaves = 1u32 << (b - 4);
        let mut nodes = s.alloc_zeros(((4 * leaves - 1) / 3 * 4) as usize)?;
        let kernel = if degree == 1 {
            "whir_base"
        } else {
            "whir_extension"
        };
        launch!(
            gpu,
            kernel,
            grid(leaves),
            &code,
            &gpu.keys,
            &mut nodes,
            &a,
            &b
        )?;
        let tree = Tree::new(gpu.clone(), nodes, leaves, None)?;
        Ok(Arc::new(Oracle {
            tree,
            code,
            a,
            b,
            degree,
        }))
    }
}

impl Gpu {
    fn fold_table(&self, table: &[Ef], coin: Ef) -> Result<Vec<Ef>> {
        let s = &self.stream;
        let count = u32::try_from(table.len() / 2)?;
        let src = s.clone_htod(&ef_words(table))?;
        let challenge = s.clone_htod(&lanes(&coin.0))?;
        let mut dst = s.alloc_zeros(3 * count as usize)?;
        launch!(
            self,
            "zero_fold",
            grid(count),
            &src,
            &mut dst,
            &challenge,
            &count
        )?;
        Ok(extensions(&s.clone_dtoh(&dst)?))
    }
    fn products(&self, table: &[Ef], weights: &[Ef]) -> Result<[Ef; 2]> {
        let s = &self.stream;
        let blocks = u32::try_from(table.len() / 512)?;
        let cfg = |x| LaunchConfig {
            grid_dim: (x, 2, 1),
            block_dim: (256, 1, 1),
            shared_mem_bytes: 0,
        };
        let x = s.clone_htod(&ef_words(table))?;
        let y = s.clone_htod(&ef_words(weights))?;
        let mut partial = s.alloc_zeros::<u64>(6 * blocks as usize)?;
        let mut out = s.alloc_zeros(6)?;
        launch!(self, "whir_messages", cfg(blocks), &x, &y, &mut partial)?;
        launch!(self, "zero_reduce", cfg(1), &partial, &mut out, &blocks)?;
        let result = extensions(&s.clone_dtoh(&out)?);
        Ok([result[0], result[1]])
    }
}

impl Accelerator for Provider {
    fn commit(
        &self,
        table: Table<'_>,
        b: u32,
    ) -> std::result::Result<Option<Arc<dyn Resident>>, whir::Error> {
        let n = match table {
            Table::Base(v) => v.len(),
            Table::Extension(v) => v.len(),
        };
        if !n.is_power_of_two()
            || !(10..=26).contains(&n.ilog2())
            || !(18..=28).contains(&b)
            || !b.is_multiple_of(2)
            || b <= n.ilog2()
            || b - n.ilog2() > 12
        {
            return Ok(None);
        }
        self.0
            .oracle(table, b)
            .map(Some)
            .map_err(|e| failure(e, whir::Error::Params))
    }
    fn fold(&self, table: &[Ef], coin: Ef) -> std::result::Result<Option<Vec<Ef>>, whir::Error> {
        if !table.len().is_power_of_two() || table.len() <= 4096 {
            return Ok(None);
        }
        self.0
            .gpu
            .fold_table(table, coin)
            .map(Some)
            .map_err(|e| failure(e, whir::Error::Relation))
    }
    fn messages(
        &self,
        table: &[Ef],
        weights: &[Ef],
    ) -> std::result::Result<Option<[Ef; 2]>, whir::Error> {
        if table.len() != weights.len() || !table.len().is_power_of_two() || table.len() <= 4096 {
            return Ok(None);
        }
        self.0
            .gpu
            .products(table, weights)
            .map(Some)
            .map_err(|e| failure(e, whir::Error::Relation))
    }
}
