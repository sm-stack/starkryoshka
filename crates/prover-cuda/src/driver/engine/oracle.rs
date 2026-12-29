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

pub(super) fn supported(n: usize, b: u32) -> bool {
    n.is_power_of_two() && supports_domain(n.ilog2(), b)
}

impl Resident for Oracle {
    fn project(
        &self,
        setup: &dyn Resident,
        alpha: Ef,
        term: &whir::Tensor,
    ) -> WResult<Option<whir::accelerator::Projection>> {
        let (Some(w), Some(s)) = (&self.base, base(setup)) else {
            crate::metrics::declined();
            return Ok(None);
        };
        let n = term.rows.len();
        if !(4096..=1 << 26).contains(&n)
            || !n.is_power_of_two()
            || term.cols.is_empty()
            || term.cols.len() > w.len() / n
            || s.len() != w.len()
        {
            crate::metrics::declined();
            return Ok(None);
        }
        let compute = || -> Result<whir::accelerator::Projection> {
            let gpu = &self.tree.gpu;
            let mut cols = term.cols.clone();
            cols.extend(term.cols.iter().map(|&v| v * alpha));
            let packed = gpu.stream.clone_htod(extension_words(&cols))?;
            let mut pair = Pair::new(&self.engine, n)?;
            gpu.stream
                .memcpy_htod(extension_words(&term.rows), &mut pair.weights)?;
            launch!(
                gpu,
                "whir_project",
                grid(n as u32),
                &***w,
                &**s,
                &packed,
                &pair.weights,
                &mut pair.table,
                &mut pair.partial,
                &(n as u32),
                &(term.cols.len() as u32)
            )?;
            Ok((pair.reduce()?, Box::new(pair)))
        };
        compute().map(Some).map_err(relation)
    }

    fn expand(
        &self,
        setup: &dyn Resident,
        [eq, scaled]: [&[Ef]; 2],
        terms: &[whir::Tensor],
    ) -> WResult<Option<Box<dyn Dense>>> {
        let (Some(w), Some(s)) = (&self.base, base(setup)) else {
            crate::metrics::declined();
            return Ok(None);
        };
        let n = w.len() / 16;
        let Some(rows) = terms.first().map(|t| t.rows.len()) else {
            crate::metrics::declined();
            return Ok(None);
        };
        if eq.len() != 16
            || scaled.len() != 16
            || s.len() != w.len()
            || n < 1024
            || rows == 0
            || !n.is_multiple_of(rows)
            || terms
                .iter()
                .any(|t| t.rows.len() != rows || t.cols.len() > n / rows)
        {
            crate::metrics::declined();
            return Ok(None);
        }
        let compute = || -> Result<Box<dyn Dense>> {
            let gpu = &self.tree.gpu;
            let mut pair = Pair::new(&self.engine, n)?;
            let weights = gpu
                .stream
                .clone_htod(extension_words(&[eq, scaled].concat()))?;
            launch!(
                gpu,
                "whir_fold_base",
                grid(n as u32),
                &***w,
                &**s,
                &weights,
                &mut pair.table,
                &(n as u32)
            )?;
            let cols = n / rows;
            let mut vectors = Vec::new();
            for term in terms {
                vectors.extend_from_slice(&term.rows);
                vectors.extend_from_slice(&term.cols);
                vectors.resize(vectors.len() + cols - term.cols.len(), Ef::ZERO);
            }
            let vectors = gpu.stream.clone_htod(extension_words(&vectors))?;
            launch!(
                gpu,
                "whir_tensor",
                grid(n as u32),
                &vectors,
                &mut pair.weights,
                &(rows as u32),
                &(cols as u32),
                &u32::try_from(terms.len())?
            )?;
            Ok(Box::new(pair))
        };
        compute().map(Some).map_err(relation)
    }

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

    pub(super) fn commit_input(
        self: &Arc<Self>,
        input: Buffer,
        mut a: u32,
        b: u32,
        degree: u32,
    ) -> Result<Arc<dyn Resident>> {
        let gpu = &self.gpu;
        let total = degree << b;
        // SAFETY: Both coset kernels overwrite the entire output domain.
        let bridge = (a, b, degree) == (22, 26, 1);
        let mut code = gpu.lease(total as usize, bridge)?;
        // Only 4x schedules use the 64-column decomposition. leanVM
        // keeps a=25 and scales eight cosets before the resident DIF.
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
        let mut nodes = gpu.lease(((4 * leaves - 1) / 3 * 4) as usize, bridge)?;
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
    fn new(engine: &Arc<Engine>, n: usize) -> Result<Self> {
        let gpu = &engine.gpu;
        // SAFETY: callers initialize both vectors by transfer or kernel.
        // Fold and reduction kernels overwrite each live scratch prefix.
        let alloc = |words| unsafe { gpu.stream.alloc(words) };
        Ok(Self {
            engine: engine.clone(),
            gpu: gpu.clone(),
            cells: n,
            table: alloc(3 * n)?,
            weights: alloc(3 * n)?,
            next: alloc(3 * n / 2)?,
            partial: alloc(6 * (n / 512))?,
            out: alloc(6)?,
        })
    }
    fn reduce(&mut self) -> Result<Ef> {
        let blocks = (self.cells / 256) as u32;
        launch!(
            self.gpu,
            "zero_reduce",
            grid(256),
            &self.partial,
            &mut self.out,
            &blocks
        )?;
        Ok(extensions(&self.gpu.read(&self.out, 0..3)?)[0])
    }
    fn powers(&self, terms: &[(Ef, Ef)]) -> Result<(Buffer, u32)> {
        if terms.is_empty() || !self.cells.is_multiple_of(256) {
            return Err("WHIR powers dimensions".into());
        }
        let data: Vec<_> = terms.iter().flat_map(|&(x, y)| [x, y]).collect();
        let input = self.gpu.stream.clone_htod(extension_words(&data))?;
        let stride = 1024 + self.cells.div_ceil(1024) as u32;
        let mut buf = self.gpu.buffer(3 * stride as usize * terms.len())?;
        let mut cfg = grid(stride);
        cfg.grid_dim.1 = u16::try_from(terms.len())?.into();
        launch!(self.gpu, "whir_powers", cfg, &input, &mut *buf, &stride)?;
        Ok((buf, stride))
    }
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
    fn evaluate(&mut self, point: Ef) -> WResult<Ef> {
        let (powers, _) = self.powers(&[(point, Ef::ONE)]).map_err(relation)?;
        launch!(
            self.gpu,
            "whir_ood",
            grid(self.cells as u32),
            &self.table,
            &*powers,
            &mut self.partial
        )
        .map_err(relation)?;
        self.reduce().map_err(relation)
    }
    fn combine(&mut self, terms: &[(Ef, Ef)]) -> WResult<()> {
        let (powers, stride) = self.powers(terms).map_err(relation)?;
        launch!(
            self.gpu,
            "whir_combine",
            grid(self.cells as u32),
            &mut self.weights,
            &*powers,
            &stride,
            &(terms.len() as u32)
        )
        .map_err(relation)
    }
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
            crate::metrics::declined();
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
            crate::metrics::declined();
            return Ok(None);
        }
        let gpu = &self.0.gpu;
        let mut pair = Pair::new(&self.0, n).map_err(relation)?;
        gpu.stream
            .memcpy_htod(extension_words(table), &mut pair.table)
            .map_err(|e| relation(e.into()))?;
        gpu.stream
            .memcpy_htod(extension_words(weights), &mut pair.weights)
            .map_err(|e| relation(e.into()))?;
        Ok(Some(Box::new(pair)))
    }
}
