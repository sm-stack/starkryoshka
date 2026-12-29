use super::*;
use crate::rows::lookup::{auxiliary, lut, segments};
use starkryoshka_rvm::{RvmError, leanvm::CaseA, proof::late::Air};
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
        let Some(inputs) = handles
            .iter()
            .map(|h| oracle::base(*h))
            .collect::<Option<Vec<_>>>()
        else {
            return Ok(None);
        };
        let mut params = [Ef::ZERO; 7];
        let (h, n, groups, check) = match &job {
            row::Lookup::Auxiliary(l, _) if matches!(l.row_log, 14 | 16) => {
                (l.rows(), l.rows(), 12, 0)
            }
            row::Lookup::First(fixed, n, _, p) if fixed.len() == 1 << 26 => {
                let b = &p.early.bus;
                params = [
                    b.powers[1],
                    b.powers[192],
                    b.gamma,
                    p.z,
                    p.w,
                    p.early.rho,
                    Ef::ZERO - p.quotient,
                ];
                (1 << 20, *n, 12, 1)
            }
            row::Lookup::Second(shape, n, p, b)
                if *shape == CaseA.shape() || *shape == Shrink.shape() =>
            {
                let sp1 = *shape == Shrink.shape();
                params[..5].copy_from_slice(&[
                    b.powers[1],
                    b.powers[if sp1 { 2 } else { 192 }],
                    b.gamma,
                    p.z,
                    p.w,
                ]);
                if sp1 {
                    (1 << 20, 1 << 20, 18, 1)
                } else {
                    (1 << 20, *n, 7, 1)
                }
            }
            _ => return Ok(None),
        };
        if n == 0 || n > h || inputs.iter().any(|x| x.len() != 64 * h) {
            return Err("lookup dimensions".into());
        }
        let g = &self.0.gpu;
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
        match (job, inputs.as_slice()) {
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
                    &count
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
                    &mut error
                )?;
                scan.run(&mut delta, &mut out, 1, &mut error)?;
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
                        &mut error
                    )?;
                }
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
            }
            _ => return Err("lookup input count".into()),
        }
        scan.run(&mut bus, &mut out, 0, &mut error)?;
        let status = s.clone_dtoh(&error)?[0];
        if status != 0 {
            return Err(format!("lookup relation error flags {status}").into());
        }
        Ok(Some(Box::new(Witness {
            engine: self.0.clone(),
            input: out,
        })))
    }
}
