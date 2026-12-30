use super::*;
use encoding::{Encoder, Resident as Authentication};
use rayon::prelude::*;

pub(super) struct Plan {
    plan: beep::EvaluationPlan,
    tw: Buf,
    spectra: Buf,
    stride: usize,
    width: usize,
}

impl Plan {
    pub(super) fn new(s: &Arc<CudaStream>, round: u8) -> Result<Self> {
        let width: usize = if round == 0 { 4096 } else { 128 };
        let plan = beep::EvaluationPlan::new(width)?;
        let stride = width * (6 + 2 * (width.ilog2() as usize - 4));
        let (tw, itw) = plan.twiddles();
        let tw = s.clone_htod(&[lanes(tw), lanes(itw)].concat())?;
        let blocks = (1usize << (22 - round)) / width;
        // Stream public spectra into their final allocation in bounded batches.
        let mut spectra = s.alloc_zeros(stride * blocks)?;
        let mut batch = vec![0u64; stride * 32];
        for start in (0..blocks).step_by(32) {
            batch
                .par_chunks_exact_mut(stride)
                .enumerate()
                .try_for_each(|(j, dst)| {
                    let first = (start + j) * width;
                    let points = (first..first + width)
                        .map(|i| beep::point(round, i as u64))
                        .collect();
                    let values = plan.spectra(points)?;
                    dst.copy_from_slice(&lanes(&values));
                    Ok::<_, beep::Error>(())
                })?;
            s.memcpy_htod(
                &batch,
                &mut spectra.slice_mut(start * stride..(start + 32) * stride),
            )?;
        }
        Ok(Self {
            plan,
            tw,
            spectra,
            stride,
            width,
        })
    }
}

impl Engine {
    fn encode(&self, round: u8, polys: &[Vec<Fp>], binary: bool) -> Result<Tree> {
        let plan = self
            .shared
            .plans
            .get(round as usize)
            .ok_or("unknown domain")?;
        let gpu = &self.gpu;
        let s = &gpu.stream;
        let rows = match (round, binary) {
            (0, true) => 32,
            (0, false) => 128,
            _ => 96,
        };
        if polys.len() != rows || polys.iter().any(|p| p.len() != plan.width) {
            return Err("wrong polynomial dimensions".into());
        }
        let mut rev = vec![0; 2 * rows * plan.width];
        rev.par_chunks_exact_mut(2 * plan.width)
            .zip(polys)
            .try_for_each(|(dst, p)| {
                dst.copy_from_slice(base_words(&plan.plan.reversed(p)?));
                Ok::<_, beep::Error>(())
            })?;
        let rev = gpu.upload(&rev)?;
        let points = 1usize << (22 - round);
        let leaves = if binary { points } else { 1 << 22 };
        let words = if binary {
            2 * leaves - 1
        } else {
            (4 * leaves - 1) / 3
        };
        // Unwritten upper half of recursive D1 must be zero digests.
        let mut nodes = gpu.buffer(4 * words)?;
        if !binary && round == 1 {
            s.memset_zeros(&mut nodes.slice_mut(4 * points..4 * leaves))?;
        }
        let (kernel, threads, teams, blocks) = if round == 0 {
            ("tree4096", 512, 1, 32)
        } else {
            ("tree128", 128, 4, 1024)
        };
        let tile = blocks * plan.width;
        let cfg = LaunchConfig {
            grid_dim: ((rows / teams) as u32, blocks as u32, 1),
            block_dim: (threads, 1, 1),
            shared_mem_bytes: 0,
        };
        let mut arena = self.arena.lock().map_err(|_| "BEEP arena poisoned")?;
        for i in 0..points / tile {
            let buf = &mut arena[i % 2];
            let size = blocks * plan.stride;
            let spectra = plan.spectra.slice(i * size..(i + 1) * size);
            launch!(gpu, kernel, cfg, &spectra, &*rev, &plan.tw, &mut *buf)?;
            let mut dst = nodes.slice_mut(4 * i * tile..4 * (i + 1) * tile);
            // Cudarc tracks read/write dependencies per allocation. Reusing
            // slot i waits for its hash from i-2, while i-1 hashes concurrently.
            if binary {
                let name = if round == 0 {
                    "indexed_d0"
                } else {
                    "indexed_d1"
                };
                launch_on!(
                    gpu,
                    self.consumer,
                    name,
                    grid(tile as u32),
                    &*buf,
                    &mut dst,
                    &((i * tile) as u64)
                )?;
            } else {
                let name = if round == 0 { "beep_d0" } else { "beep_d1" };
                launch_on!(
                    gpu,
                    self.consumer,
                    name,
                    grid(tile as u32),
                    &*buf,
                    &gpu.keys,
                    &mut dst
                )?;
            }
        }
        s.join(&self.consumer)?;
        drop(arena);
        Tree::new(
            gpu.clone(),
            nodes,
            leaves as u32,
            binary.then_some(Binary::Beep(round)),
        )
    }
}

type Bytes = [u8; 32];
fn bytes(d: [u64; 4]) -> Bytes {
    d.map(u64::to_le_bytes).as_flattened().try_into().unwrap()
}

impl Authentication<Bytes> for Tree {
    fn root(&self) -> Bytes {
        bytes(self.root)
    }
    fn open(&self, ids: &[u64]) -> std::result::Result<Vec<Bytes>, beep::Error> {
        Ok(self
            .siblings(ids)
            .map_err(|e| failure(e, beep::Error::Encoding))?
            .into_iter()
            .map(bytes)
            .collect())
    }
}
impl Authentication<Digest> for Tree {
    fn root(&self) -> Digest {
        self.root.map(Fp::from_u64)
    }
    fn open(&self, ids: &[u64]) -> std::result::Result<Vec<Digest>, beep::Error> {
        Ok(self
            .siblings(ids)
            .map_err(|e| failure(e, beep::Error::Encoding))?
            .into_iter()
            .map(|d| d.map(Fp::from_u64))
            .collect())
    }
}
type Encoded<D> = std::result::Result<Option<Box<dyn Authentication<D>>>, beep::Error>;
impl Encoder for Provider {
    fn keccak(&self, round: u8, log: u32, polys: &[Vec<Fp>]) -> Encoded<Bytes> {
        if !matches!((round, log, polys.len()), (0, 22, 32) | (1, 21, 96)) {
            return Ok(None);
        }
        Ok(Some(Box::new(
            self.engine()
                .encode(round, polys, true)
                .map_err(|e| failure(e, beep::Error::Params))?,
        )))
    }
    fn recursive(&self, round: u8, polys: &[Vec<Fp>]) -> Encoded<Digest> {
        Ok(Some(Box::new(
            self.engine()
                .encode(round, polys, false)
                .map_err(|e| failure(e, beep::Error::Params))?,
        )))
    }
}
