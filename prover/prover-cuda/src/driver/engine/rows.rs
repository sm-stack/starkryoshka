use super::*;
use crate::rows::{BLOCK, Base, Inputs, Key, Plan, WORK_BYTES};
use cudarc::driver::{CudaEvent, DriverError};
use starkryoshka_rvm::RvmError;
use std::collections::VecDeque;

struct Compiled {
    key: Key,
    plan: Plan,
    code: Buf,
    blocks: Buf,
}

#[derive(Default)]
pub(super) struct Cache {
    programs: Mutex<VecDeque<Arc<Compiled>>>,
    scratch: Mutex<Option<Buf>>,
}

struct Session {
    engine: Arc<Engine>,
    program: Arc<Compiled>,
    sources: Vec<Arc<Buffer>>,
    table: Buf,
    next: Buf,
    mode: u32,
    height: usize,
    width: usize,
    offset: usize,
    constants: Buf,
    weights: Buf,
    partial: Buf,
    sums: Buf,
    cached: bool,
    start: Instant,
    events: Vec<(CudaEvent, CudaEvent)>,
}

const TIMING: Option<sys::CUevent_flags> = Some(sys::CUevent_flags::CU_EVENT_DEFAULT);

impl Provider {
    fn prepare(
        &self,
        job: row::Job<'_>,
        handles: &[Option<&dyn Resident>],
    ) -> Result<Option<Box<dyn row::Rows>>> {
        let start = Instant::now();
        let sources: Vec<_> = handles.iter().filter_map(|v| oracle::base((*v)?)).collect();
        let expected = match job {
            row::Job::Generic(..) => 2,
            row::Job::Late(..) => 4,
            _ => 0,
        };
        let sources = if sources.len() == expected && handles.len() == expected {
            sources
        } else {
            Vec::new()
        };
        let input = if sources.is_empty() {
            Inputs::new(job)?
        } else {
            Inputs::prepare(job, true)?
        };
        let Some(input) = input else {
            return Ok(None);
        };
        let name = match job {
            row::Job::Generic(..) => "generic",
            row::Job::Outer(..) => "n17",
            row::Job::Fixed(..) => "fixed",
            row::Job::Late(shape, ..) => std::str::from_utf8(shape).unwrap_or("dedicated"),
        };
        let s = &self.0.gpu.stream;
        let cache = &self.0.rows;
        let mut programs = cache.programs.lock().map_err(|_| "row cache poisoned")?;
        let hit = programs.iter().find(|c| c.key == input.key);
        let cached = hit.is_some();
        let program = if let Some(p) = hit {
            p.clone()
        } else {
            let plan = match Plan::compile(job, &input) {
                Ok(p) => p,
                Err(e) => {
                    eprintln!("CUDA rows declined before round zero: {e}");
                    return Ok(None);
                }
            };
            let p = Arc::new(Compiled {
                key: input.key,
                code: s.clone_htod(plan.code.as_flattened())?,
                blocks: s.clone_htod(plan.blocks.as_flattened())?,
                plan,
            });
            if programs.len() == 8 {
                programs.pop_front();
            }
            programs.push_back(p.clone());
            p
        };
        drop(programs);
        let p = &program.plan;
        let (height, width) = (input.height, input.width);
        let pairs = height / 2;
        // Four 64-column tables fit the second fold (252 columns'
        // worth of base limbs). Generic/fixed base buffers fit it too.
        if sources.iter().any(|b| b.len() != height * 64) {
            return Err("resident dimensions".into());
        }
        let folded = 3 * pairs * width;
        let (mode, words) = match &input.base {
            Base::Packed(_) if !sources.is_empty() => (4, folded / 2),
            Base::Tables(_) if !sources.is_empty() => (3, folded / 2),
            Base::Packed(v) => (1, v.len()),
            Base::Tables(t) => (2, 4 * t[0].len()),
        };
        let weights = 3 * pairs;
        let partial = 27 * (pairs / BLOCK);
        let mut scratch = cache.scratch.lock().map_err(|_| "row scratch poisoned")?;
        let allocate = scratch.is_none();
        let reserve = words
            + folded
            + weights
            + partial
            + 27
            + 3 * p.constants.len()
            + if allocate { WORK_BYTES / 8 } else { 0 };
        s.synchronize()?;
        let (mut free, total) = s.context().mem_get_info()?;
        if reserve * 8 + (512 << 20) > free {
            self.0.gpu.trim()?;
            s.synchronize()?;
            free = s.context().mem_get_info()?.0;
        }
        if words < folded / 2 || reserve * 8 + (512 << 20) > free {
            eprintln!(
                "CUDA rows declined: slots={} scratch={} reserve={} free={free}",
                p.slots,
                p.scratch_words() * 8,
                reserve * 8
            );
            return Ok(None);
        }
        if allocate {
            // SAFETY: The compiler defines all scratch operands before use.
            *scratch = Some(unsafe { s.alloc(WORK_BYTES / 8)? });
        }
        drop(scratch);
        // SAFETY: Modes 1 and 2 fill the entire base. In mode 3 the
        // kernel reads only sources. Mode 4 also reads the selector prefix.
        // The second fold overwrites the entire active destination.
        let mut table = unsafe { s.alloc(words)? };
        match input.base {
            Base::Packed(v) => s.memcpy_htod(&v, &mut table.slice_mut(..v.len()))?,
            Base::Tables(_) if mode == 3 => {}
            Base::Tables(t) => {
                for (i, col) in t.into_iter().enumerate() {
                    s.memcpy_htod(
                        base_words(col),
                        &mut table.slice_mut(i * col.len()..(i + 1) * col.len()),
                    )?;
                }
            }
        }
        let constants = s.clone_htod(extension_words(&p.bind(&input.params)))?;
        // SAFETY: Fold, coefficient upload and both reductions fully
        // initialize the active prefixes before their first read.
        let (next, weights, partial, sums) = unsafe {
            (
                s.alloc(folded)?,
                s.alloc(weights)?,
                s.alloc(partial)?,
                s.alloc(27)?,
            )
        };
        s.synchronize()?;
        let used = total - s.context().mem_get_info()?.0;
        crate::metrics::sample(used);
        eprintln!(
            "CUDA rows {name} {height}x{width} cached={cached} slots={} instructions={} wave_blocks={} scratch_bytes={} device_used_gib={:.3} setup_ms={:.2}",
            p.slots,
            p.code.len(),
            p.wave,
            p.scratch_words() * 8,
            used as f64 / 1073741824.,
            start.elapsed().as_secs_f64() * 1000.
        );
        Ok(Some(Box::new(Session {
            engine: self.0.clone(),
            program,
            sources,
            table,
            next,
            mode,
            height,
            width,
            offset: 0,
            constants,
            weights,
            partial,
            sums,
            start,
            cached,
            events: Vec::new(),
        })))
    }
}

impl row::Accelerator for Provider {
    fn lookup(
        &self,
        job: row::Lookup<'_>,
        handles: &[&dyn Resident],
    ) -> std::result::Result<row::Generated, RvmError> {
        self.generate(job, handles)
            .map_err(|e| failure(e, RvmError::Relation))
    }
    fn start(
        &self,
        job: row::Job<'_>,
    ) -> std::result::Result<Option<Box<dyn row::Rows>>, RvmError> {
        self.committed(job, &[])
    }
    fn committed(
        &self,
        job: row::Job<'_>,
        handles: &[Option<&dyn Resident>],
    ) -> std::result::Result<Option<Box<dyn row::Rows>>, RvmError> {
        match self.prepare(job, handles) {
            Ok(session) => {
                if session.is_none() {
                    crate::metrics::declined();
                }
                Ok(session)
            }
            // Free memory can change between the preflight and allocation.
            // No accelerator round has been submitted at this point.
            Err(e)
                if matches!(
                    e.downcast_ref::<DriverError>(),
                    Some(DriverError(sys::CUresult::CUDA_ERROR_OUT_OF_MEMORY))
                ) =>
            {
                eprintln!("CUDA rows declined before round zero: {e}");
                crate::metrics::declined();
                Ok(None)
            }
            Err(e) => Err(failure(e, RvmError::Relation)),
        }
    }
}
impl Session {
    fn evaluate(&mut self, eq: &[Ef], skip: u16) -> Result<[Ef; 9]> {
        if eq.len() != self.height / 2 || self.height < 2 * BLOCK {
            return Err("row evaluation dimensions".into());
        }
        let blocks = eq.len() / BLOCK;
        let gpu = &self.engine.gpu;
        let s = &gpu.stream;
        let mut work = self
            .engine
            .rows
            .scratch
            .lock()
            .map_err(|_| "row scratch poisoned")?;
        let scratch = work.as_mut().ok_or("missing row scratch")?;
        let code = &self.program;
        let descriptors = code
            .blocks
            .slice(2 * self.offset..2 * (self.offset + blocks));
        s.memcpy_htod(extension_words(eq), &mut self.weights)?;
        let start = s.record_event(TIMING)?;
        let wave = code.plan.wave;
        let [t0, t1, t2, t3] = sources(&self.sources, &self.table);
        for first in (0..9 * blocks).step_by(wave) {
            let n = wave.min(9 * blocks - first);
            launch!(
                gpu,
                "row_samples",
                grid((n * BLOCK) as u32),
                &self.table,
                t0,
                t1,
                t2,
                t3,
                &self.weights,
                &descriptors,
                &code.code,
                &self.constants,
                &mut *scratch,
                &mut self.partial,
                &(code.plan.slots as u32),
                &self.mode,
                &u32::from(skip),
                &(blocks as u32),
                &(first as u32)
            )?;
        }
        let cfg = LaunchConfig {
            grid_dim: (1, 9, 1),
            ..grid(256)
        };
        launch!(
            gpu,
            "zero_reduce",
            cfg,
            &self.partial,
            &mut self.sums,
            &(blocks as u32)
        )?;
        self.events.push((start, s.record_event(TIMING)?));
        Ok(extensions(&s.clone_dtoh(&self.sums)?).try_into().unwrap())
    }

    fn advance(&mut self, coin: Ef, tail: &mut [Ef]) -> Result<()> {
        let n = self.height / 2;
        let count = u32::try_from(n * self.width)?;
        if n < BLOCK || tail.len() != if n == BLOCK { count as usize } else { 0 } {
            return Err("row fold dimensions".into());
        }
        let gpu = &self.engine.gpu;
        let s = &gpu.stream;
        s.memcpy_htod(base_words(&coin.0), &mut self.weights)?;
        let start = s.record_event(TIMING)?;
        if self.mode != 0 {
            let [t0, t1, t2, t3] = sources(&self.sources, &self.table);
            launch!(
                gpu,
                "row_fold_base",
                grid(count),
                &self.table,
                t0,
                t1,
                t2,
                t3,
                &mut self.next,
                &self.weights,
                &count,
                &(n as u32),
                &self.mode
            )?;
            self.mode = 0;
        } else {
            launch!(
                gpu,
                "zero_fold",
                grid(count),
                &self.table,
                &mut self.next,
                &self.weights,
                &count
            )?;
        }
        self.events.push((start, s.record_event(TIMING)?));
        std::mem::swap(&mut self.table, &mut self.next);
        self.height = n;
        self.offset += n / BLOCK;
        if !tail.is_empty() {
            let values = extensions(&gpu.read(&self.table, 0..3 * tail.len())?);
            for (i, dst) in tail.chunks_exact_mut(self.width).enumerate() {
                for (col, v) in dst.iter_mut().enumerate() {
                    *v = values[col * n + i];
                }
            }
            let mut elapsed = 0.;
            for (a, b) in &self.events {
                elapsed += a.elapsed_ms(b)?;
            }
            crate::metrics::rows(
                elapsed,
                self.start.elapsed().as_secs_f64() * 1000.,
                self.program.plan.slots,
                self.program.plan.code.len(),
                self.cached,
            );
            eprintln!(
                "CUDA rows through {BLOCK} rows: gpu_ms={elapsed:.2} wall_ms={:.2}",
                self.start.elapsed().as_secs_f64() * 1000.
            );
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

// Unused arguments point at a live allocation. The mode determines which
// pointers the base-pair loader reads. Extension rounds read only table.
fn sources<'a>(base: &'a [Arc<Buffer>], table: &'a Buf) -> [&'a Buf; 4] {
    std::array::from_fn(|i| base.get(i).map_or(table, |b| &***b))
}
