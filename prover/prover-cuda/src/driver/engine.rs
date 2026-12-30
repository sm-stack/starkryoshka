//! One engine per process. Immutable commitments own their buffers and
//! outlive the launch that built them, including shared registration trees.
use super::*;
use starkryoshka_beep::{self as beep, accelerator as encoding};
use starkryoshka_transcript::{
    TranscriptError,
    grinding::{GRINDER, Grinder},
    poseidon2::Digest,
};
use starkryoshka_whir::{
    self as whir,
    accelerator::{ACCELERATOR, Accelerator, Dense, Resident, Table},
};
use std::sync::Mutex;

pub(super) mod buffers;
use buffers::Buffer;
mod beep_tree;
mod guest;
mod lookup;
mod oracle;
mod rows;
use starkryoshka_leanvm_verifier::opening;
use starkryoshka_rvm::accelerator as row;

// Read-only transfer views. Never construct field elements from device
// memory this way: returned residues still go through Fp::from_u64.
fn base_words(v: &[Fp]) -> &[u64] {
    // SAFETY: Fp is repr(transparent) over u64. Length, alignment and
    // lifetime are unchanged and the returned slice is immutable.
    unsafe { std::slice::from_raw_parts(v.as_ptr().cast(), v.len()) }
}

fn extension_words(v: &[Ef]) -> &[u64] {
    // SAFETY: Ef is repr(transparent) over [Fp; 3], with no padding.
    unsafe { std::slice::from_raw_parts(v.as_ptr().cast(), 3 * v.len()) }
}

struct Engine {
    rows: rows::Cache,
    gpu: Arc<Gpu>,
    plans: [beep_tree::Plan; 2],
    arena: Mutex<[Buf; 2]>,
    consumer: Arc<CudaStream>,
    domains: Mutex<HashMap<(u32, u32, bool), Arc<oracle::Domain>>>,
}

#[derive(Clone)]
struct Provider(Arc<Engine>);

pub fn install() -> Result<()> {
    if row::ACCELERATOR.get().is_some()
        || opening::ACCELERATOR.get().is_some()
        || GRINDER.get().is_some()
        || ACCELERATOR.get().is_some()
        || encoding::ENCODER.get().is_some()
    {
        return Err("prover provider already installed".into());
    }
    let gpu = Arc::new(Gpu::new(false)?);
    let s = &gpu.stream;
    let consumer = s.fork()?;
    let plans = [beep_tree::Plan::new(s, 0)?, beep_tree::Plan::new(s, 1)?];
    let arena = Mutex::new([s.alloc_zeros(1 << 24)?, s.alloc_zeros(1 << 24)?]);
    s.synchronize()?;
    let provider = Provider(Arc::new(Engine {
        gpu,
        plans,
        arena,
        consumer,
        domains: Mutex::default(),
        rows: rows::Cache::default(),
    }));
    GRINDER
        .set(Box::new(provider.clone()))
        .map_err(|_| "grinder already installed")?;
    ACCELERATOR
        .set(Box::new(provider.clone()))
        .map_err(|_| "WHIR already installed")?;
    row::ACCELERATOR
        .set(Box::new(provider.clone()))
        .map_err(|_| "row prover already installed")?;
    opening::ACCELERATOR
        .set(Box::new(provider.clone()))
        .map_err(|_| "guest prover already installed")?;
    encoding::ENCODER
        .set(Box::new(provider))
        .map_err(|_| "BEEP already installed")?;
    Ok(())
}

fn failure<E>(error: Box<dyn std::error::Error>, code: E) -> E {
    eprintln!("CUDA prover error: {error}");
    code
}

impl Grinder for Provider {
    fn stage_a(
        &self,
        capacity: Digest,
        bits: u32,
    ) -> std::result::Result<Option<u64>, TranscriptError> {
        self.0
            .gpu
            .search(&lanes(&capacity), bits, 0, starkryoshka_field::MODULUS)
            .map_err(|e| failure(e, TranscriptError::InvalidNonce))
    }
    fn keccak(
        &self,
        state: &[u8; 32],
        round: u32,
        bits: u32,
        first: u64,
    ) -> std::result::Result<Option<u64>, TranscriptError> {
        self.0
            .gpu
            .search(&grind_frame(state, round), bits, first, u64::MAX)
            .map_err(|e| failure(e, TranscriptError::InvalidNonce))
    }
}

impl Gpu {
    fn search(&self, seed: &[u64], bits: u32, mut start: u64, end: u64) -> Result<Option<u64>> {
        // Keep short searches small. The n19 24-bit search benefits from
        // sixteen times fewer blocking readbacks.
        let window: u64 = 1 << bits.clamp(18, 22);
        let input = self.stream.clone_htod(seed)?;
        let mut best = self.stream.clone_htod(&[u64::MAX])?;
        while end.saturating_sub(start) >= window {
            if seed.len() == 4 {
                launch!(
                    self,
                    "grind_stage_a",
                    grid(window as u32),
                    &input,
                    &self.keys,
                    &mut best,
                    &start,
                    &bits
                )?;
            } else {
                launch!(
                    self,
                    "grind_keccak",
                    grid(window as u32),
                    &input,
                    &mut best,
                    &start,
                    &bits
                )?;
            }
            let hit = self.read(&best, 0..1)?[0];
            if hit != u64::MAX {
                return Ok(Some(hit));
            }
            start += window;
        }
        // Scalar search handles the partial tail and the u64::MAX sentinel.
        Ok(None)
    }
}

enum Binary {
    Beep(u8),
    Guest,
}
struct Tree {
    gpu: Arc<Gpu>,
    nodes: Buffer,
    leaves: u64,
    arity: u64,
    root: [u64; 4],
}

impl Tree {
    fn new(gpu: Arc<Gpu>, mut nodes: Buffer, leaves: u32, binary: Option<Binary>) -> Result<Self> {
        let arity = if let Some(kind) = binary {
            let mut src = 0usize;
            for depth in (0..leaves.ilog2()).rev() {
                let count = 1u32 << depth;
                let dst = src + 8 * count as usize;
                let (children, mut parents) = nodes.split_at_mut(dst);
                // node05 has no bounds check. Tail levels use exact blocks.
                let cfg = LaunchConfig {
                    grid_dim: (count.div_ceil(256), 1, 1),
                    block_dim: (count.min(256), 1, 1),
                    shared_mem_bytes: 0,
                };
                match kind {
                    Binary::Guest => launch!(
                        gpu,
                        "guest_nodes",
                        cfg,
                        &children.slice(src..),
                        &gpu.keys,
                        &mut parents,
                        &count
                    )?,
                    Binary::Beep(round) => launch!(
                        gpu,
                        "node05",
                        cfg,
                        &children.slice(src..),
                        &mut parents,
                        &u32::from(round),
                        &depth
                    )?,
                }
                src = dst;
            }
            2
        } else {
            gpu.tree(&mut nodes, leaves)?;
            4
        };
        let root = gpu
            .read(&nodes, nodes.len() - 4..nodes.len())?
            .try_into()
            .unwrap();
        let (free, total) = gpu.stream.context().mem_get_info()?;
        crate::metrics::sample(total - free);
        Ok(Self {
            gpu,
            nodes,
            leaves: leaves.into(),
            arity,
            root,
        })
    }

    fn siblings(&self, ids: &[u64]) -> Result<Vec<[u64; 4]>> {
        let offsets = crate::paths::offsets(self.leaves, self.arity, ids)?;
        if offsets.is_empty() {
            return Ok(Vec::new());
        }
        let words = u32::try_from(offsets.len() * 4)?;
        let stream = &self.gpu.stream;
        let indices = stream.clone_htod(&offsets)?;
        let mut out = stream.alloc_zeros(words as usize)?;
        launch!(
            self.gpu,
            "open_nodes",
            grid(words),
            &*self.nodes,
            &indices,
            &mut out,
            &words
        )?;
        Ok(stream.clone_dtoh(&out)?.as_chunks::<4>().0.to_vec())
    }
}
