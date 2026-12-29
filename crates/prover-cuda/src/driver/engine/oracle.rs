type WResult<T> = std::result::Result<T, whir::Error>;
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

pub(super) struct Domain {
    tw: Buf,
    shifts: Buf,
}
impl Engine {
    fn domain(&self, a: u32, b: u32, fast: bool) -> Result<Arc<Domain>> {
        // Key by the original coefficient exponent. Extension commitments
        // with the same (a,b) can require a different coset decomposition.
        let key = (a, b, fast);
        let mut cache = self.domains.lock().map_err(|_| "domain cache poisoned")?;
        if let Some(d) = cache.get(&key) {
            return Ok(d.clone());
        }
        let (tw, p) = if fast {
            powers(a - 4)?
        } else {
            (twiddles(a)?, shifts(a, b)?)
        };
        let s = &self.gpu.stream;
        let domain = Arc::new(Domain {
            tw: s.clone_htod(&tw)?,
            shifts: s.clone_htod(&p)?,
        });
        cache.insert(key, domain.clone());
        Ok(domain)
    }

    fn oracle(&self, table: Table<'_>, b: u32) -> Result<Arc<dyn Resident>> {
        let gpu = &self.gpu;
        let s = &gpu.stream;
        let (input, mut a, degree) = match table {
            Table::Base(v) => (s.clone_htod(base_words(v))?, v.len().ilog2(), 1u32),
            Table::Extension(v) => {
                // SAFETY: The following disjoint copies initialize every plane.
                let mut input = unsafe { s.alloc(3 * v.len())? };
                for i in 0..3 {
                    let limb: Vec<_> = v.iter().map(|x| x.0[i].as_u64()).collect();
                    s.memcpy_htod(&limb, &mut input.slice_mut(i * v.len()..(i + 1) * v.len()))?;
                }
                (input, v.len().ilog2(), 3)
            }
        };
        let total = degree << b;
        // SAFETY: Both coset kernels overwrite the entire output domain.
        let mut code = unsafe { s.alloc::<u64>(total as usize)? };
        // Preserve the benchmark's 64-column fast path for n26 and n22.
        let fast = degree == 1 && b == a + 2 && matches!(a, 22 | 26);
        let domain = self.domain(a, b, fast)?;
        let Domain { tw, shifts: p } = domain.as_ref();
        if fast {
            a -= 4;
            launch!(
                gpu,
                "cosets",
                grid(total / 8),
                &input,
                p,
                tw,
                &mut code,
                &(1u32 << a)
            )?;
        } else {
            launch!(
                gpu,
                "scale_cosets",
                grid(total),
                &input,
                p,
                &mut code,
                &a,
                &b
            )?;
        }
        let mut size = 1u32 << a;
        while size > 1024 {
            if size >= 16384 {
                size /= 16;
                launch!(gpu, "dif_global", grid(total / 8), &mut code, tw, &size)?;
            } else {
                size /= 2;
                launch!(gpu, "dif_pair", grid(total / 2), &mut code, tw, &size)?;
            }
        }
        launch!(gpu, "dif_tile", grid(total / 4), &mut code, tw)?;
        let leaves = 1u32 << (b - 4);
        // SAFETY: whir_base/whir_extension write all leaves. Each tree
        // level writes every parent before the following level reads it.
        let mut nodes = unsafe { s.alloc(((4 * leaves - 1) / 3 * 4) as usize)? };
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

struct Pair {
    gpu: Arc<Gpu>,
    table: Buf,
    weights: Buf,
    cells: usize,
    next: Buf,
    partial: Buf,
    out: Buf,
}

impl Pair {
    fn advance(&mut self, coin: Ef) -> Result<()> {
        let gpu = &self.gpu;
        let s = &gpu.stream;
        let count = u32::try_from(self.cells / 2)?;
        if count == 0 {
            return Err("empty WHIR fold".into());
        }
        s.memcpy_htod(base_words(&coin.0), &mut self.out)?;
        // Rotate three allocations. The first destination holds half a
        // vector. Every subsequent write is at most that long.
        for src in [&mut self.table, &mut self.weights] {
            launch!(
                gpu,
                "zero_fold",
                grid(count),
                &*src,
                &mut self.next,
                &self.out,
                &count
            )?;
            std::mem::swap(src, &mut self.next);
        }
        self.cells /= 2;
        Ok(())
    }
    fn products(&mut self) -> Result<[Ef; 2]> {
        let gpu = &self.gpu;
        let s = &gpu.stream;
        let blocks = u32::try_from(self.cells / 512)?;
        if blocks == 0 {
            return Err("short WHIR block".into());
        }
        let cfg = |x| LaunchConfig {
            grid_dim: (x, 2, 1),
            block_dim: (256, 1, 1),
            shared_mem_bytes: 0,
        };
        launch!(
            gpu,
            "whir_messages",
            cfg(blocks),
            &self.table,
            &self.weights,
            &mut self.partial
        )?;
        launch!(
            gpu,
            "zero_reduce",
            cfg(1),
            &self.partial,
            &mut self.out,
            &blocks
        )?;
        let result = extensions(&s.clone_dtoh(&self.out)?);
        Ok([result[0], result[1]])
    }
}

fn relation(e: Box<dyn std::error::Error>) -> whir::Error {
    failure(e, whir::Error::Relation)
}

impl Dense for Pair {
    fn fold(&mut self, coin: Ef) -> WResult<()> {
        self.advance(coin).map_err(relation)
    }
    fn messages(&mut self) -> WResult<[Ef; 2]> {
        self.products().map_err(relation)
    }
    fn read(self: Box<Self>, table: Option<&mut [Ef]>, weights: &mut [Ef]) -> WResult<()> {
        let read = |src: &Buf, dst: &mut [Ef]| -> Result<()> {
            if dst.len() != self.cells {
                return Err("WHIR fold length".into());
            }
            let raw = self.gpu.read(src, 0..3 * self.cells)?;
            for (x, limbs) in dst.iter_mut().zip(raw.as_chunks::<3>().0) {
                *x = Ef(limbs.map(Fp::from_u64));
            }
            Ok(())
        };
        if let Some(t) = table {
            read(&self.table, t).map_err(relation)?;
        }
        read(&self.weights, weights).map_err(relation)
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
    fn dense(&self, table: &[Ef], weights: &[Ef], folds: usize) -> WResult<Option<Box<dyn Dense>>> {
        let n = table.len();
        if n != weights.len()
            || !n.is_power_of_two()
            || n <= 4096
            || n > 1 << 26
            || folds > n.ilog2() as usize - 8
        {
            return Ok(None);
        }
        let gpu = &self.0.gpu;
        let upload = |v| {
            gpu.stream
                .clone_htod(extension_words(v))
                .map_err(|e| relation(e.into()))
        };
        // SAFETY: zero_fold, whir_messages, zero_reduce and the coin
        // upload initialize each active prefix before use.
        let alloc = |words| unsafe { gpu.stream.alloc(words) }.map_err(|e| relation(e.into()));
        Ok(Some(Box::new(Pair {
            cells: n,
            next: alloc(3 * n / 2)?,
            partial: alloc(6 * (n / 512))?,
            out: alloc(6)?,
            gpu: gpu.clone(),
            table: upload(table)?,
            weights: upload(weights)?,
        })))
    }
}
