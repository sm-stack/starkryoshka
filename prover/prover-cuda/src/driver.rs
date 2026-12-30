//! Only this private module launches the bundled CUBIN. One context.
//! D0 hashes on a second stream with per-buffer events.
//! No pointer values or user-selected kernels cross the API.
use crate::{Result, reference::*};
use cudarc::{
    driver::{
        CudaContext, CudaFunction, CudaSlice, CudaStream, LaunchArgs, LaunchConfig, PushKernelArg,
        sys,
    },
    nvrtc::Ptx,
};
use serde_json::json;
use starkryoshka_field::{Ef, Fp, poseidon2_keys::KEYS_16};
use starkryoshka_transcript::{
    Hasher, Keccak256Hasher as KH,
    poseidon2::{Poseidon2, StageATranscript},
    protocol::Coins,
};
use std::{collections::HashMap, sync::Arc, time::Instant};

type Buf = CudaSlice<u64>;
struct Gpu {
    pool: Arc<engine::buffers::Pool>,
    stream: Arc<CudaStream>,
    kernels: HashMap<&'static str, CudaFunction>,
    keys: Buf,
}

fn grid(n: u32) -> LaunchConfig {
    LaunchConfig {
        grid_dim: (n.div_ceil(256), 1, 1),
        block_dim: (256, 1, 1),
        shared_mem_bytes: 0,
    }
}

fn submit(args: &mut LaunchArgs<'_>, cfg: LaunchConfig) -> Result<()> {
    // SAFETY: All call sites in this module use the signatures in bench.cu.
    // Inputs and outputs are device slices sized for each fixed launch, with
    // scalar widths matching unsigned (u32) and F (u64). cuda copies the
    // parameters on submission. Cudarc orders slice access and destruction.
    unsafe {
        args.launch(cfg)?;
    }
    Ok(())
}

macro_rules! launch_on {
    ($g:expr,$stream:expr,$name:expr,$cfg:expr $(,$arg:expr)* $(,)?) => {
        submit(&mut $stream.launch_builder(&$g.kernels[$name])$(.arg($arg))*, $cfg)
    };
}

macro_rules! launch {
    ($g:expr,$name:expr,$cfg:expr $(,$arg:expr)* $(,)?) => {
        launch_on!($g, $g.stream, $name, $cfg $(,$arg)*)
    };
}

fn parity(name: &str, got: &[u64], expected: &[u64]) -> Result<()> {
    if got.len() != expected.len() {
        return Err(format!(
            "{name}: expected {} words, got {}",
            expected.len(),
            got.len()
        )
        .into());
    }
    if let Some(i) = got.iter().zip(expected).position(|(a, b)| a != b) {
        return Err(format!(
            "{name} KAT failed at word {i}: got {:#018x}, expected {:#018x}",
            got[i], expected[i]
        )
        .into());
    }
    Ok(())
}

impl Gpu {
    fn new(benchmark: bool) -> Result<Self> {
        let ctx = CudaContext::new(0)?;
        let (major, minor) = ctx.compute_capability()?;
        let arch = format!("sm_{major}{minor}");
        let file = format!("{}/target/{arch}.cubin", env!("CARGO_MANIFEST_DIR"));
        let module = ctx.load_module(Ptx::from_file(file))?;
        let mut kernels = HashMap::new();
        for name in [
            "scale_cosets",
            "scale_dif2",
            "scale_dif4",
            "scale_dif8",
            "scale_dif16",
            "whir_extension",
            "open_rows",
            "open_nodes",
            "whir_messages",
            "indexed_d0",
            "indexed_d1",
            "empty",
            "touch",
            "check_touch",
            "mul64",
            "mul32",
            "cubic",
            "permute16",
            "hash16",
            "parent16",
            "tree_top",
            "beep_d0",
            "beep_d1",
            "grind_stage_a",
            "cosets",
            "finish_base",
            "whir_planes",
            "whir_fold_base",
            "whir_project",
            "whir_tensor",
            "whir_powers",
            "whir_combine",
            "whir_ood",
            "dif_global",
            "dif_tile",
            "gather16",
            "keccak_f",
            "leaf3",
            "leaf6",
            "node05",
            "grind_keccak",
            "tree4096",
            "tree128",
            "horner128",
            "zero_samples",
            "zero_reduce",
            "zero_fold",
            "case_first",
            "case_segments",
            "case_wires",
            "case_second",
            "sp1_second",
            "rvm_aux",
            "lookup_scan",
            "lookup_totals",
            "lookup_store",
            "row_samples",
            "row_fold_base",
            "guest_replicate",
            "guest_bytes",
            "guest_nibbles",
            "guest_leaves",
            "guest_nodes",
            "guest_rows",
            "guest_grind",
        ] {
            kernels.insert(name, module.load_function(name)?);
        }
        let stream = ctx.default_stream();
        let keys = stream.clone_htod(&lanes(&KEYS_16))?;
        let link = std::process::Command::new("nvidia-smi")
            .args([
                concat!(
                    "--query-gpu=name,uuid,driver_version,",
                    "pcie.link.gen.current,pcie.link.gen.max,",
                    "pcie.link.width.current,pcie.link.width.max"
                ),
                "--format=csv,noheader",
            ])
            .output()?;
        if !link.status.success() {
            return Err(String::from_utf8_lossy(&link.stderr).to_string().into());
        }
        let links = String::from_utf8(link.stdout)?;
        let meta = json!({"gpu":ctx.name()?,"arch":arch,"vram_bytes":ctx.total_mem()?,"nvidia_smi":links.trim()});
        eprintln!(
            "{} ({arch}), {:.2} GiB\nPCIe (GPU, UUID, driver, gen current/max, lanes current/max)\n{links}",
            ctx.name()?,
            ctx.total_mem()? as f64 / 1073741824.
        );
        if benchmark {
            println!("{meta}");
        }
        Ok(Self {
            stream,
            pool: Arc::default(),
            kernels,
            keys,
        })
    }

    // Another stream over the same kernels and buffer pool.
    fn fork(&self) -> Result<Self> {
        let stream = self.stream.fork()?;
        Ok(Self {
            keys: stream.clone_htod(&lanes(&KEYS_16))?,
            stream,
            pool: self.pool.clone(),
            kernels: self.kernels.clone(),
        })
    }

    fn read(&self, b: &Buf, range: std::ops::Range<usize>) -> Result<Vec<u64>> {
        Ok(self.stream.clone_dtoh(&b.slice(range))?)
    }

    // Call only after the untimed parity pass, which also warms the module.
    fn time(
        &self,
        name: &str,
        count: usize,
        unit: &str,
        reps: usize,
        mut run: impl FnMut() -> Result<()>,
    ) -> Result<f64> {
        let flags = Some(sys::CUevent_flags::CU_EVENT_DEFAULT);
        self.stream.synchronize()?;
        let clock = Instant::now();
        let start = self.stream.record_event(flags)?;
        for _ in 0..reps {
            run()?;
        }
        let end = self.stream.record_event(flags)?;
        end.synchronize()?;
        let wall_ms = clock.elapsed().as_secs_f64() * 1000. / reps as f64;
        let ms = f64::from(start.elapsed_ms(&end)?) / reps as f64;
        let rate = count as f64 / (ms * if unit.starts_with('G') { 1e6 } else { 1e3 });
        eprintln!("{name:<32} {ms:10.4} {wall_ms:10.4} {rate:12.3} {unit}");
        println!(
            "{}",
            json!({"bench":name,"kat":"pass","repetitions":reps,"operations":count,"gpu_ms":ms,"wall_ms":wall_ms,"rate":rate,"unit":unit})
        );
        Ok(ms)
    }
}

mod engine;
pub use engine::{Device, install_lanes};
mod hash;
mod io;
mod memory;
mod polynomial;
mod zerocheck;

pub fn run() -> Result<()> {
    let gpu = Gpu::new(true)?;
    eprintln!(
        "{:<32} {:>10} {:>10} {:>12} unit",
        "benchmark", "GPU ms", "wall ms", "rate"
    );
    gpu.link()?;
    gpu.arithmetic()?;
    gpu.poseidon()?;
    gpu.whir()?;
    gpu.keccak()?;
    gpu.beep()?;
    gpu.residency()?;
    gpu.zerocheck()
}

fn pinned(s: &CudaStream, n: usize) -> Result<cudarc::driver::PinnedHostSlice<u64>> {
    // SAFETY: The caller initializes every word before the host reads it. The
    // link benchmark does so by D2H, the upload ring by zeroing. Cudarc 0.19.10
    // does not record the slice's own event with a single stream or for a plain
    // `&[u64]` view, so callers never rely on it. The benchmark synchronizes
    // the stream or waits on the end event. The ring waits on `Staging::done`.
    Ok(unsafe { s.context().alloc_pinned_with_flags(n, 0)? })
}
