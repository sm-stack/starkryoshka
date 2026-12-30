use super::*;
use crate::rows::lookup::{Launch, auxiliary, lut, segments};
use starkryoshka_rvm::{RvmError, proof::late::Air};
use starkryoshka_sp1_verifier::Shrink;

struct Witness {
    engine: Arc<Engine>,
    input: Buffer,
}
impl row::Witness for Witness {
    fn commit(self: Box<Self>, log: u32) -> std::result::Result<Arc<dyn Resident>, RvmError> {
        if !oracle::supported(self.input.len(), log) {
            return Err(RvmError::Statement);
        }
        let a = self.input.len().ilog2();
        self.engine
            .commit_input(self.input, a, log, 1)
            .map_err(|e| failure(e, RvmError::Whir))
    }
}

struct Scan<'a> {
    gpu: &'a Gpu,
    params: &'a Buf,
    h: u32,
    n: u32,
    check: u32,
}
impl Scan<'_> {
    fn run(
        &self,
        values: &mut Buf,
        out: &mut Buf,
        arithmetic: u32,
        error: &mut CudaSlice<u32>,
    ) -> Result<()> {
        let tiles = self.n.div_ceil(256);
        let mut sums = self.gpu.buffer(3 * tiles as usize)?;
        launch!(
            self.gpu,
            "lookup_scan",
            grid(self.n),
            &mut *values,
            &mut *sums,
            &self.n
        )?;
        let one = LaunchConfig {
            grid_dim: (1, 1, 1),
            block_dim: (1, 1, 1),
            shared_mem_bytes: 0,
        };
        launch!(
            self.gpu,
            "lookup_totals",
            one,
            &mut *sums,
            self.params,
            &tiles,
            &arithmetic,
            &self.check,
            &mut *error
        )?;
        launch!(
            self.gpu,
            "lookup_store",
            grid(self.n),
            &*values,
            &*sums,
            &mut *out,
            &self.h,
            &self.n,
            &arithmetic
        )
    }
}

impl Provider {
    pub(super) fn generate(
        &self,
        job: row::Lookup<'_>,
        handles: &[&dyn Resident],
    ) -> Result<row::Generated> {
        // RVM only dispatches concrete lookup jobs. Stages without a
        // lookup skip this method, so either refusal below runs on CPU.
        let Some(inputs) = handles
            .iter()
            .map(|h| oracle::base(*h))
            .collect::<Option<Vec<_>>>()
        else {
            crate::metrics::declined();
            return Ok(None);
        };
        let Some(Launch {
            h,
            n,
            groups,
            check,
            params,
        }) = Launch::new(&job)
        else {
            crate::metrics::declined();
            return Ok(None);
        };
        if n == 0 || n > h || inputs.iter().any(|x| x.len() != 64 * h) {
            return Err("lookup dimensions".into());
        }
        let engine = self.engine();
        let g = &engine.gpu;
        let s = &g.stream;
        let params = s.clone_htod(extension_words(&params))?;
        let mut error = s.alloc_zeros::<u32>(1)?;
        let mut out = g.buffer(64 * h)?;
        s.memset_zeros(&mut *out)?;
        let mut bus = g.buffer(3 * h)?;
        let mut scratch = g.buffer(3 * h * groups)?;
        let (h, n) = (h as u32, n as u32);
        let scan = Scan {
            gpu: g,
            params: &params,
            h,
            n,
            check,
        };
        let name = match (job, inputs.as_slice()) {
            (row::Lookup::First(fixed, rows, cells, _), [f, m]) => {
                let desc = s.clone_htod(&segments(fixed, rows, cells)?)?;
                let count = cells as u32;
                let mut chunks = g.buffer(6 * h as usize)?;
                let mut data = g.buffer(6 * cells)?;
                let mut delta = g.buffer(3 * h as usize)?;
                s.memset_zeros(&mut *delta)?;
                launch!(
                    g,
                    "case_first",
                    grid(n),
                    &***f,
                    &***m,
                    &params,
                    &mut *out,
                    &mut *scratch,
                    &mut *bus,
                    &mut *chunks,
                    &n,
                    &h,
                    &mut error
                )?;
                launch!(
                    g,
                    "case_segments",
                    grid(count),
                    &desc,
                    &params,
                    &*chunks,
                    &mut *out,
                    &mut *data,
                    &mut *delta,
                    &count,
                    &h
                )?;
                launch!(
                    g,
                    "case_wires",
                    grid(n),
                    &***f,
                    &*data,
                    &mut *out,
                    &mut *delta,
                    &count,
                    &n,
                    &h,
                    &mut error
                )?;
                scan.run(&mut delta, &mut out, 1, &mut error)?;
                "first"
            }
            (row::Lookup::Second(shape, ..), [f, m, l]) => {
                if shape == Shrink.shape() {
                    let inverse = s.clone_htod(base_words(lut()))?;
                    launch!(
                        g,
                        "sp1_second",
                        grid(n),
                        &***f,
                        &***m,
                        &***l,
                        &params,
                        &inverse,
                        &mut *out,
                        &mut *scratch,
                        &mut *bus,
                        &mut error
                    )?;
                } else {
                    launch!(
                        g,
                        "case_second",
                        grid(n),
                        &***f,
                        &***m,
                        &***l,
                        &params,
                        &mut *out,
                        &mut *scratch,
                        &mut *bus,
                        &n,
                        &h,
                        &mut error
                    )?;
                }
                "second"
            }
            (row::Lookup::Auxiliary(l, r), [m]) => {
                let a = auxiliary(l, r)?;
                let order = s.clone_htod(&a.order)?;
                let blocks = s.clone_htod(a.blocks.as_flattened())?;
                let code = s.clone_htod(a.code.as_flattened())?;
                let constants = s.clone_htod(extension_words(&a.constants))?;
                let mut work = g.buffer(a.slots * 3 * h as usize)?;
                launch!(
                    g,
                    "rvm_aux",
                    grid(n),
                    &***m,
                    &order,
                    &blocks,
                    &code,
                    &constants,
                    &mut *work,
                    &mut *out,
                    &mut *scratch,
                    &mut *bus,
                    &h,
                    &(a.slots as u32),
                    &mut error
                )?;
                "aux"
            }
            _ => return Err("lookup input count".into()),
        };
        scan.run(&mut bus, &mut out, 0, &mut error)?;
        let status = s.clone_dtoh(&error)?[0];
        if status != 0 {
            return Err(format!("lookup relation error flags {status}").into());
        }
        crate::metrics::lookup(name);
        Ok(Some(Box::new(Witness {
            engine: engine.clone(),
            input: out,
        })))
    }
}
