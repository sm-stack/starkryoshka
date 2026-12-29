type WResult<T> = std::result::Result<T, whir::Error>;
use super::*;

pub(super) fn base(handle: &dyn Resident) -> Option<Arc<Buffer>> {
    (handle as &dyn std::any::Any)
        .downcast_ref::<Oracle>()?
        .base
        .clone()
}

struct Oracle {
    tree: Tree,
    code: Buffer,
    base: Option<Arc<Buffer>>,
    engine: Arc<Engine>,
    a: u32,
    b: u32,
    degree: u32,
}

fn supported(n: usize, b: u32) -> bool {
    n.is_power_of_two()
        && (10..=26).contains(&n.ilog2())
        && (18..=28).contains(&b)
        && b.is_multiple_of(2)
        && b > n.ilog2()
        && b - n.ilog2() <= 12
}

impl Resident for Oracle {
    fn fold_pair(
        &self,
        setup: &dyn Resident,
        [eq, scaled]: [&[Ef]; 2],
        log: u32,
        out: &mut [Ef],
    ) -> WResult<Option<Arc<dyn Resident>>> {
        let (Some(w), Some(s)) = (&self.base, base(setup)) else {
            crate::metrics::declined();
            eprintln!("CUDA WHIR fold_pair declined: missing resident base");
            return Ok(None);
        };
        if !supported(out.len(), log)
            || eq.len() != 16
            || scaled.len() != 16
            || w.len() != out.len() * 16
            || s.len() != w.len()
        {
            crate::metrics::declined();
            eprintln!(
                "CUDA WHIR fold_pair declined: n={} log={log} weights={}/{}",
                out.len(),
                eq.len(),
                scaled.len()
            );
            return Ok(None);
        }
        let mut compute = || -> Result<Arc<dyn Resident>> {
            let gpu = &self.tree.gpu;
            let n = out.len() as u32;
            let weights = gpu
                .stream
                .clone_htod(extension_words(&[eq, scaled].concat()))?;
            let mut buf = gpu.buffer(out.len() * 3)?;
            launch!(
                gpu,
                "whir_fold_base",
                grid(n),
                &***w,
                &**s,
                &weights,
                &mut *buf,
                &n
            )?;
            let tree = self.engine.extension(&buf, n, log)?;
            out.copy_from_slice(&extensions(&gpu.read(&buf, 0..buf.len())?));
            Ok(tree)
        };

        compute().map(Some).map_err(relation)
    }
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
            &*self.code,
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

    fn oracle(self: &Arc<Self>, table: Table<'_>, b: u32) -> Result<Arc<dyn Resident>> {
        match table {
            Table::Base(v) => {
                self.commit_input(self.gpu.upload(base_words(v))?, v.len().ilog2(), b, 1)
            }
            Table::Extension(v) => {
                let triples = self.gpu.upload(extension_words(v))?;
                self.extension(&triples, v.len() as u32, b)
            }
        }
    }

    fn extension(self: &Arc<Self>, triples: &Buf, n: u32, b: u32) -> Result<Arc<dyn Resident>> {
        let mut planes = self.gpu.buffer(3 * n as usize)?;
        launch!(self.gpu, "whir_planes", grid(n), triples, &mut *planes, &n)?;
        self.commit_input(planes, n.ilog2(), b, 3)
    }

    fn commit_input(
        self: &Arc<Self>,
        input: Buffer,
        mut a: u32,
        b: u32,
        degree: u32,
    ) -> Result<Arc<dyn Resident>> {
        let gpu = &self.gpu;
        let total = degree << b;
        // SAFETY: Both coset kernels overwrite the entire output domain.
        let mut code = gpu.buffer(total as usize)?;
        // Preserve the benchmark's 64-column fast path for n26 and n22.
        let fast = degree == 1 && b == a + 2 && matches!(a, 22 | 26);
        let domain = self.domain(a, b, fast)?;
        let Domain { tw, shifts: p } = domain.as_ref();
        let radix4 = !fast && a >= 12 && (a - 10) % 4 == 2;
        if fast {
            a -= 4;
            launch!(
                gpu,
                "cosets",
                grid(total / 8),
                &*input,
                p,
                tw,
                &mut *code,
                &(1u32 << a)
            )?;
        } else if radix4 {
            launch!(
                gpu,
                "scale_dif4",
                grid(total / 4),
                &*input,
                p,
                tw,
                &mut *code,
                &a,
                &b
            )?;
        } else {
            launch!(
                gpu,
                "scale_cosets",
                grid(total),
                &*input,
                p,
                &mut *code,
                &a,
                &b
            )?;
        }
        let mut size = 1u32 << (a - if radix4 { 2 } else { 0 });
        while size > 1024 {
            if size >= 16384 {
                size /= 16;
                launch!(gpu, "dif_global", grid(total / 8), &mut *code, tw, &size)?;
            } else {
                size /= 2;
                launch!(gpu, "dif_pair", grid(total / 2), &mut *code, tw, &size)?;
            }
        }
        let leaves = 1u32 << (b - 4);
        let mut nodes = gpu.buffer(((4 * leaves - 1) / 3 * 4) as usize)?;
        if degree == 1 {
            let cfg = LaunchConfig {
                grid_dim: (total / 1024, 1, 1),
                block_dim: (64, 1, 1),
                shared_mem_bytes: 0,
            };
            launch!(
                gpu,
                "finish_base",
                cfg,
                &mut *code,
                tw,
                &gpu.keys,
                &mut *nodes,
                &a,
                &b
            )?;
        } else {
            launch!(gpu, "dif_tile", grid(total / 4), &mut *code, tw)?;
            launch!(
                gpu,
                "whir_extension",
                grid(leaves),
                &*code,
                &gpu.keys,
                &mut *nodes,
                &a,
                &b
            )?;
        }
        let tree = Tree::new(gpu.clone(), nodes, leaves, None)?;
        Ok(Arc::new(Oracle {
            tree,
            engine: self.clone(),
            base: (degree == 1).then(|| Arc::new(input)),
            code,
            a,
            b,
            degree,
        }))
    }
}

struct Pair {
    engine: Arc<Engine>,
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
    fn commit(&self, log: u32) -> WResult<Option<Arc<dyn Resident>>> {
        if !supported(self.cells, log) {
            crate::metrics::declined();
            eprintln!(
                "CUDA WHIR Pair::commit declined: n={} log={log}",
                self.cells
            );
            return Ok(None);
        }
        self.engine
            .extension(&self.table, self.cells as u32, log)
            .map(Some)
            .map_err(relation)
    }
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
        if !supported(n, b) {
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
            engine: self.0.clone(),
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
