//! Fresh proofs only. Fixtures are comparison inputs, never stage inputs. The
//! exceptions are `aggregate` and `aggregate4`, which start from their pinned
//! children.
use serde_json::{Value, json};
use starkryoshka_adapter_common::{PublicInputs, ZkVmId};
use starkryoshka_field::Fp;
use starkryoshka_leanvm_verifier::{opening, vectors};
use starkryoshka_prover_cuda::{
    budget::Budget,
    metrics,
    stages::{
        Fixed, Keys, Lane, N25_GIB, Normalized, Observer, Tail, aggregate, aggregate4,
        pinned_children, pinned_children4, reuse,
    },
    threads::together,
};
use starkryoshka_rvm::{
    self as rvm,
    leanvm::{Execution, LeanVm},
    proof::late::{self, Prover},
};
use starkryoshka_sp1_verifier::{self as sp1, Shrink};
use starkryoshka_transcript::{phase, poseidon2::encode, prover_pool};
use starkryoshka_zisk_verifier::{self as zisk, Vadcop};
use std::{
    process::ExitCode,
    sync::{Arc, OnceLock},
    thread,
    time::Instant,
};

type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
const USAGE: &str = "usage: cuda-prove --route zisk|sp1|leanvm|leanpcs|gkr-keccak|aggregate|aggregate4|all [--warm] [--verify-intermediate] [--concurrent 1..8]";
const ROM: [u64; 4] = [
    7_446_428_795_450_488_681,
    14_079_471_120_546_152_230,
    10_336_116_091_114_721_665,
    560_677_452_129_968_275,
];

// Peak device GiB of the leanVM guest opening.
const GUEST_GIB: u64 = 4;

struct Route {
    name: &'static str,
    // Peak device GiB of the first proof, excluding its registered fixed tree.
    gib: u64,
    registry: &'static str,
    proofs: [Option<&'static [u8]>; 5],
}

macro_rules! fixture {
    ($dir:literal,$file:literal) => {
        Some(include_bytes!(concat!(
            "../../../../",
            $dir,
            "/fixtures/",
            $file
        )))
    };
}
const ROUTES: [Route; 7] = [
    Route {
        name: "zisk",
        gib: 2,
        registry: include_str!("../../../../adapters/zisk-verifier/fixtures/zisk.json"),
        proofs: [
            fixture!("adapters/zisk-verifier", "zisk.n22"),
            fixture!("adapters/zisk-verifier", "zisk.bridge.n22"),
            fixture!("adapters/zisk-verifier", "zisk.n20"),
            fixture!("adapters/zisk-verifier", "zisk.n19"),
            fixture!("adapters/zisk-verifier", "zisk.bin"),
        ],
    },
    Route {
        name: "sp1",
        gib: 16,
        registry: include_str!("../../../../adapters/sp1-verifier/fixtures/sp1.json"),
        proofs: [
            fixture!("adapters/sp1-verifier", "sp1.n26"),
            fixture!("adapters/sp1-verifier", "sp1.n22"),
            fixture!("adapters/sp1-verifier", "sp1.n20"),
            fixture!("adapters/sp1-verifier", "sp1.n19"),
            fixture!("adapters/sp1-verifier", "sp1.bin"),
        ],
    },
    Route {
        name: "leanvm",
        gib: N25_GIB,
        registry: include_str!("../../../../core/l1-verifier/fixtures/leanvm.json"),
        proofs: [
            fixture!("core/l1-verifier", "leanvm.n25"),
            fixture!("core/l1-verifier", "leanvm.n22"),
            fixture!("core/l1-verifier", "leanvm.n20"),
            None,
            fixture!("core/l1-verifier", "vmless/leanvm.bin"),
        ],
    },
    Route {
        name: "leanpcs",
        gib: N25_GIB,
        registry: include_str!("../../../../core/l1-verifier/fixtures/leanpcs.json"),
        proofs: [
            fixture!("core/l1-verifier", "leanpcs.n25"),
            fixture!("core/l1-verifier", "leanpcs.n22"),
            fixture!("core/l1-verifier", "leanpcs.n20"),
            fixture!("core/l1-verifier", "leanpcs.n19"),
            fixture!("core/l1-verifier", "vmless/leanpcs.bin"),
        ],
    },
    Route {
        name: "gkr-keccak",
        gib: N25_GIB,
        registry: include_str!("../../../../core/l1-verifier/fixtures/gkr_keccak.json"),
        proofs: [
            fixture!("core/l1-verifier", "gkr_keccak.n25"),
            fixture!("core/l1-verifier", "gkr_keccak.n22"),
            fixture!("core/l1-verifier", "gkr_keccak.n20"),
            fixture!("core/l1-verifier", "gkr_keccak.n19"),
            fixture!("core/l1-verifier", "vmless/gkr_keccak.bin"),
        ],
    },
    Route {
        name: "aggregate",
        gib: 0, // No first proof.
        registry: include_str!("../../../../core/l1-verifier/fixtures/aggregate.json"),
        proofs: [
            None,
            fixture!("core/l1-verifier", "aggregate.n22"),
            fixture!("core/l1-verifier", "aggregate.n20"),
            fixture!("core/l1-verifier", "aggregate.n19"),
            fixture!("core/l1-verifier", "vmless/aggregate.bin"),
        ],
    },
    Route {
        name: "aggregate4",
        gib: 0, // No first proof.
        registry: include_str!("../../../../core/l1-verifier/fixtures/aggregate4.json"),
        proofs: [
            None,
            fixture!("core/l1-verifier", "aggregate4.n22"),
            fixture!("core/l1-verifier", "aggregate4.n20"),
            fixture!("core/l1-verifier", "aggregate4.n19"),
            fixture!("core/l1-verifier", "vmless/aggregate4.bin"),
        ],
    },
];
impl Route {
    /// Starts from normalized children, so it has four stages and not five.
    fn joins(&self) -> bool {
        matches!(self.name, "aggregate" | "aggregate4")
    }
}

fn compare(name: &str, got: &[u8], expected: &[u8]) -> Result<()> {
    if got != expected {
        use std::io::Write;
        use std::os::unix::fs::OpenOptionsExt;
        let path = format!(
            "/tmp/cuda-prove-{}-{}.bin",
            std::process::id(),
            name.replace(' ', "-")
        );
        match std::fs::OpenOptions::new()
            .write(true)
            .create_new(true)
            .mode(0o600)
            .open(&path)
            .and_then(|mut f| f.write_all(got))
        {
            Ok(()) => eprintln!("wrote mismatched bytes to {path}"),
            Err(e) => eprintln!("could not write {path}: {e}"),
        }
        let i = got
            .iter()
            .zip(expected)
            .position(|(x, y)| x != y)
            .unwrap_or(got.len().min(expected.len()));
        return Err(format!(
            "{name} byte parity FAIL at offset {i}, lengths {} and {}",
            got.len(),
            expected.len()
        )
        .into());
    }
    Ok(())
}
fn ms(start: Instant) -> f64 {
    start.elapsed().as_secs_f64() * 1000.
}

/// Public inputs to every wrap of one route, built by its first pass.
#[derive(Default)]
struct Warm {
    keys: OnceLock<Keys>,
    guest: OnceLock<opening::Guest>,
    fixed: OnceLock<Fixed>,
    // First n19 bytes of the route without a checked-in reference.
    core: OnceLock<Vec<u8>>,
}
impl Warm {
    /// Reuse the registered commitment for an identical table, and share its
    /// allocation so the prover's own comparison is a pointer check. The rest
    /// of the key is constant for ZisK and SP1. `binary` derives it again.
    fn fixed(
        &self,
        table: &mut Arc<Vec<Fp>>,
        compiled: late::RegisteredTable,
        register: impl FnOnce(&Arc<Vec<Fp>>) -> Result<(late::Key, late::FixedCommitment)>,
    ) -> Result<&Fixed> {
        if let Some(fixed) = self.fixed.get() {
            reuse(fixed.table.table(), table)?;
            return Ok(fixed);
        }
        let (key, commitment) = register(compiled.table())?;
        Ok(self.fixed.get_or_init(|| Fixed {
            table: compiled,
            key,
            commitment,
        }))
    }
}

struct Run<'a> {
    route: &'a Route,
    pass: &'static str,
    warm: &'a Warm,
    verify_intermediate: bool,
    rows: &'a mut Vec<Value>,
    start: Instant,
    lane: usize,
    // Present only when other wraps share the device.
    budget: Option<&'a Budget>,
}
impl<'a> Run<'a> {
    fn stream(&self) -> Lane<'a> {
        Lane {
            index: self.lane,
            budget: self.budget,
        }
    }
    fn device<T: Send>(&self, gib: u64, f: impl FnOnce() -> T + Send) -> Result<T> {
        self.stream().run(gib, f)
    }
    fn record(&mut self, stage: &str, proof: Option<&[u8]>, expected: Option<&[u8]>) -> Result<()> {
        let elapsed = ms(self.start);
        // Concurrent wraps share one set of counters, checked at the end.
        let metrics = if self.budget.is_none() {
            metrics::take(elapsed)
        } else {
            Value::Null
        };
        let status = match (proof, expected) {
            (Some(got), Some(reference)) => {
                let mut name = format!("{} {stage}", self.route.name);
                if self.budget.is_some() {
                    name += &format!(" lane {}", self.lane);
                }
                compare(&name, got, reference)?;
                "PASS"
            }
            (Some(_), None) => "verified",
            _ => "-",
        };
        let size = proof.map_or(0, <[u8]>::len);
        if self.budget.is_none() {
            eprintln!(
                "{:<9} {stage:<16} {elapsed:12.2} {size:9} {status}",
                self.route.name
            );
        }
        self.rows.push(json!({
            "route":self.route.name, "stage":stage, "wall_ms":elapsed,
            "bytes":size, "parity":status,"pass":self.pass,"metrics":metrics
        }));
        self.start = Instant::now();
        Ok(())
    }
    fn prove_gpu(&mut self) -> Result<()> {
        let start = self.rows.len();
        self.prove()?;
        if self.route.joins() || matches!(self.route.name, "leanpcs" | "gkr-keccak") {
            for row in &self.rows[start..] {
                check_metrics(row["stage"].as_str().ok_or("stage")?, &row["metrics"])?;
            }
        }
        Ok(())
    }
    fn prove(&mut self) -> Result<()> {
        match self.route.name {
            "zisk" => {
                let timer = phase("prep");
                let exec = zisk::Execution::new(
                    ROM,
                    include_bytes!(
                        "../../../../adapters/zisk-verifier/fixtures/poseidon2_leaf.bin"
                    ),
                )?;
                let mut table = exec.base()?.columns[0].clone();
                let register = |_: &_| Ok(exec.checked_registration_with_fixed()?);
                let plain = late::RegisteredTable::new(table.clone());
                let fixed = self.warm.fixed(&mut table, plain, register)?;
                let key = fixed.key;
                let public = PublicInputs {
                    zkvm_id: ZkVmId::Zisk,
                    program_vkey: key.vk(&Vadcop)?,
                    public_values_hash: exec.hash(),
                };
                drop(timer);
                self.record("registration", None, None)?;
                let proof = self.device(self.route.gib, || {
                    late::prove_with_fixed(&Vadcop, &key, public, &exec, &fixed.commitment)
                })??;
                drop(exec);
                self.finish(&Vadcop, key, public, proof)
            }
            "sp1" => {
                let timer = phase("prep");
                let shrink =
                    include_bytes!("../../../../adapters/sp1-verifier/fixtures/shrink.words");
                let (exec, mut tables, registered) = if self.warm.fixed.get().is_some() {
                    let (exec, tables) = sp1::Execution::prepare_proof(sp1::PROGRAM, shrink)?;
                    (exec, tables, None)
                } else {
                    let (exec, tables, key, fixed) =
                        sp1::Execution::prepare_registered(sp1::PROGRAM, shrink)?;
                    (exec, tables, Some((key, fixed)))
                };
                let register = |_: &_| registered.ok_or_else(|| "SP1 registration".into());
                let table = &mut tables.0.columns[0];
                let plain = late::RegisteredTable::new(table.clone());
                let fixed = self.warm.fixed(table, plain, register)?;
                let key = fixed.key;
                let public = PublicInputs {
                    zkvm_id: ZkVmId::Sp1,
                    program_vkey: key.vk(&Shrink)?,
                    public_values_hash: exec.hash(),
                };
                drop(timer);
                self.record("prep + register", None, None)?;
                let proof = self.device(self.route.gib, || {
                    let fixed = Some(&fixed.commitment);
                    late::prove_prepared(&Shrink, &key, public, &exec, fixed, tables)
                })??;
                self.finish(&Shrink, key, public, proof)
            }
            "leanvm" => self.leanvm(),
            "leanpcs" => {
                let timer = phase("prep");
                let exec = rvm::leanpcs::fixture::execution()?;
                drop(timer);
                self.binary(
                    exec.air(),
                    exec.pvh,
                    exec,
                    |e, fixed| e.key(fixed),
                    fixture!("core/l1-verifier", "leanpcs.key"),
                )
            }
            "gkr-keccak" => {
                let timer = phase("prep");
                let exec = rvm::gkr_keccak::fixture::execution()?;
                drop(timer);
                self.binary(
                    exec.air(),
                    exec.pvh,
                    exec,
                    |e, fixed| e.key(fixed),
                    fixture!("core/l1-verifier", "gkr_keccak.key"),
                )
            }
            "aggregate" => {
                let children = pinned_children()?;
                self.children(&children)?;
                let (lane, check) = (self.stream(), self.verify_intermediate);
                aggregate(&lane, children.each_ref(), check, self).map(drop)
            }
            "aggregate4" => {
                let children = pinned_children4()?;
                self.children(&children)?;
                let (lane, check) = (self.stream(), self.verify_intermediate);
                aggregate4(&lane, children.each_ref(), check, self).map(drop)
            }
            _ => Err(USAGE.into()),
        }
    }
    fn children(&mut self, children: &[Normalized]) -> Result<()> {
        for child in children {
            child.verify()?;
        }
        self.record("children", None, None)
    }
    fn leanvm(&mut self) -> Result<()> {
        let timer = phase("guest_setup");
        let claims = vectors::claims().ok_or("guest claims")?;
        let cache = if let Some(guest) = self.warm.guest.get() {
            guest
        } else {
            let words = vectors::guest_words().ok_or("guest words")?;
            let guest = opening::Guest::new(words, *vectors::GUEST_IV)?;
            self.warm.guest.get_or_init(|| guest)
        };
        let root = cache.root();
        drop(timer);
        // This runs partly outside the pool, so its device calls use lane 0.
        let permit = self.budget.map(|b| b.acquire(GUEST_GIB << 30));
        let (exec, opening) = Execution::with_guest(vectors::PROOF, &claims, cache)?;
        drop(permit);
        let mut guest = encode(root).to_vec();
        guest.extend_from_slice(&opening);
        self.record("guest", Some(&guest), Some(vectors::OPENING))?;
        self.binary(
            LeanVm,
            exec.pvh,
            exec,
            |_, fixed| late::Key {
                bytecode: root,
                iv: *vectors::GUEST_IV,
                fixed,
            },
            fixture!("core/l1-verifier", "leanvm.key"),
        )
    }
    fn binary<P: Prover + Sync>(
        &mut self,
        air: impl late::Air + Sync,
        pvh: [u8; 32],
        exec: P,
        registered: impl Fn(&P, late::Commitment) -> late::Key,
        reference: Option<&[u8]>,
    ) -> Result<()> {
        let timer = phase("prep");
        // Each route proves a single program.
        let known = self.warm.fixed.get().map(|fixed| &fixed.table);
        let (mut base, table) = prover_pool()?.install(|| exec.base_with(known))?;
        let fixed = self.warm.fixed(&mut base.columns[0], table, |table| {
            let fixed = late::FixedCommitment::new(&air, table.clone())?;
            Ok((registered(&exec, fixed.commitment()), fixed))
        })?;
        // The guest root and IV come from this execution, not the first one.
        let key = registered(&exec, fixed.commitment.commitment());
        let public = PublicInputs {
            zkvm_id: air.zkvm_id(),
            program_vkey: key.vk(&air)?,
            public_values_hash: pvh,
        };
        let mut raw = encode(key.fixed.0).to_vec();
        raw.extend(key.fixed.1.to_be_bytes());
        raw.extend(public.program_vkey);
        raw.extend(public.public_values_hash);
        drop(timer);
        self.record("prep + key", Some(&raw), reference)?;
        let proof = self.device(self.route.gib, || {
            let fixed = Some(&fixed.commitment);
            late::prove_prepared(&air, &key, public, &exec, fixed, (base, None))
        })??;
        drop(exec);
        self.finish(&air, key, public, proof)
    }
    fn finish(
        &mut self,
        air: &(impl late::Air + Sync),
        key: late::Key,
        public: PublicInputs,
        proof: Vec<u8>,
    ) -> Result<()> {
        let tail = Tail {
            lane: self.stream(),
            keys: &self.warm.keys,
            verify_intermediate: self.verify_intermediate,
        };
        tail.finish(air, key, public, proof, self)?;
        Ok(())
    }
}

impl Observer for Run<'_> {
    fn proof(&mut self, i: usize, bytes: &[u8]) -> Result<()> {
        let [first, n22] = match self.route.name {
            "zisk" => ["n22", "bridge n22"],
            "leanvm" | "leanpcs" | "gkr-keccak" => ["n25", "bridge n22"],
            "sp1" => ["n26", "bridge n22"],
            "aggregate" | "aggregate4" => ["", "aggregate n22"],
            _ => return Err(USAGE.into()),
        };
        let warm = self.warm;
        let first_pass = || {
            let core = warm.core.get();
            if core.is_none() {
                warm.core.get_or_init(|| bytes.to_vec());
            }
            core.map(Vec::as_slice)
        };
        let expected = self.route.proofs[i].or_else(first_pass);
        self.record([first, n22, "n20", "n19", "n17"][i], Some(bytes), expected)
    }
    fn outer(&mut self, outer: PublicInputs) -> Result<()> {
        let pinned: Value = serde_json::from_str(self.route.registry)?;
        let hex = |data: [u8; 32]| format!("0x{}", data.map(|b| format!("{b:02x}")).concat());
        if pinned["v"] != hex(outer.program_vkey) || pinned["pvh"] != hex(outer.public_values_hash)
        {
            return Err("outer statement differs from registered fixture".into());
        }
        Ok(())
    }
}

// Require positive evidence of resident lookup generation and row execution.
// A missing resident handle can otherwise select the CPU before dispatch.
fn check_metrics(stage: &str, metrics: &Value) -> Result<()> {
    let expected = match stage {
        "n25" => json!(["first", "second"]),
        "bridge n22" | "aggregate n22" | "n20" => json!(["aux"]),
        "prep + key" | "children" | "n19" | "n17" => json!([]),
        _ => return Err("unexpected stage".into()),
    };
    let host = matches!(stage, "prep + key" | "children");
    if metrics["declined"] != 0
        || metrics["lookups"] != expected
        || (!host && metrics["row_sessions"][0].is_null())
    {
        return Err(format!("{stage} incomplete CUDA execution").into());
    }
    Ok(())
}

#[derive(Debug, PartialEq, Eq)]
struct Options {
    route: String,
    warm: bool,
    verify_intermediate: bool,
    // Zero without --concurrent.
    concurrent: usize,
}
impl Options {
    fn parse(args: &[String]) -> Option<Self> {
        let [flag, route, rest @ ..] = args else {
            return None;
        };
        if flag != "--route" || !(route == "all" || ROUTES.iter().any(|r| r.name == route)) {
            return None;
        }
        let mut options = Self {
            route: route.clone(),
            warm: false,
            verify_intermediate: false,
            concurrent: 0,
        };
        let mut rest = rest.iter();
        while let Some(arg) = rest.next() {
            match arg.as_str() {
                "--warm" => options.warm = true,
                "--verify-intermediate" => options.verify_intermediate = true,
                // More wraps than pool workers cannot make progress together.
                "--concurrent" => {
                    options.concurrent = rest.next()?.parse().ok()?;
                    (1..=8).contains(&options.concurrent).then_some(())?;
                    // Compare against a warm serial wrap, never a cold one.
                    options.warm = true;
                }
                _ => return None,
            }
        }
        Some(options)
    }
}

/// Lookup names in order, declined operations and row sessions.
fn counters<'a>(metrics: impl Iterator<Item = &'a Value>) -> (Vec<String>, u64, usize) {
    let mut total = (Vec::new(), 0, 0);
    for m in metrics {
        let names = m["lookups"].as_array().into_iter().flatten();
        total
            .0
            .extend(names.filter_map(Value::as_str).map(String::from));
        total.1 += m["declined"].as_u64().unwrap_or(0);
        total.2 += m["row_sessions"].as_array().map_or(0, Vec::len);
    }
    total.0.sort();
    total
}

/// Prove `options.concurrent` complete warm wraps at once, one per lane,
/// within `memory` bytes. Every stage of every wrap is compared to the same
/// bytes as a serial wrap.
fn concurrent(
    route: &Route,
    warm: &Warm,
    options: &Options,
    memory: u64,
    serial: &[Value],
) -> Result<Value> {
    let n = options.concurrent;
    let budget = Budget::new(memory);
    metrics::take(1.);
    let clock = Instant::now();
    let wrap = |lane| -> std::result::Result<(f64, Vec<Value>), String> {
        let mut rows = Vec::new();
        let start = Instant::now();
        Run {
            route,
            pass: "concurrent",
            warm,
            verify_intermediate: options.verify_intermediate,
            rows: &mut rows,
            start,
            lane,
            budget: Some(&budget),
        }
        .prove()
        .map_err(|e| format!("lane {lane}: {e}"))?;
        Ok((ms(start), rows))
    };
    let results = together(n, |_| Ok(thread::Builder::new()), wrap)
        .map_err(|e| format!("could not start {n} wraps: {e}"))?;
    let wall = ms(clock);
    let metrics = metrics::take(wall);
    let mut latency = Vec::new();
    let mut stages = std::collections::BTreeMap::<String, f64>::new();
    for result in results {
        let (elapsed, rows) = result.ok_or("concurrent wrap panicked")??;
        latency.push(elapsed);
        for row in rows {
            let name = row["stage"].as_str().ok_or("stage")?.to_owned();
            *stages.entry(name).or_default() += row["wall_ms"].as_f64().ok_or("wall")? / n as f64;
        }
    }
    latency.sort_by(f64::total_cmp);

    // The device must have done exactly n times the serial work. A silent
    // CPU fallback would still produce the right bytes.
    let mut expected = counters(serial.iter().map(|r| &r["metrics"]));
    expected.0 = expected
        .0
        .into_iter()
        .flat_map(|name| vec![name; n])
        .collect();
    expected.1 *= n as u64;
    expected.2 *= n;
    if counters(std::iter::once(&metrics)) != expected {
        return Err(format!("{} concurrent wraps left the device", route.name).into());
    }
    let serial_ms: f64 = serial.iter().filter_map(|r| r["wall_ms"].as_f64()).sum();
    let mean = latency.iter().sum::<f64>() / n as f64;
    let rate = n as f64 * 1000. / wall;
    let speedup = n as f64 * serial_ms / wall;
    eprintln!(
        "{:<9} {n} concurrent wraps {wall:.2} ms, {rate:.3} proofs/s ({speedup:.2}x serial), \
         latency mean {mean:.2} max {:.2} ms, serial {serial_ms:.2} ms, parity PASS",
        route.name,
        latency[n - 1]
    );
    Ok(json!({
        "route":route.name, "wraps":n, "wall_ms":wall, "proofs_per_sec":rate,
        "speedup":speedup, "serial_ms":serial_ms, "latency_ms":latency,
        "latency_mean_ms":mean, "stage_mean_ms":stages, "parity":"PASS",
        "peak_vram_bytes":metrics["peak_vram_bytes"]
    }))
}

fn run(options: &Options, rows: &mut Vec<Value>, throughput: &mut Vec<Value>) -> Result<()> {
    let start = Instant::now();
    let device = starkryoshka_prover_cuda::install_lanes(options.concurrent.max(1))?;
    let warmup = ms(start);
    rows.push(json!({"stage":"initialization","wall_ms":warmup}));
    eprintln!("CUDA and public spectra ready in {warmup:.2} ms");
    eprintln!(
        "{:<9} {:<16} {:>12} {:>9} parity",
        "route", "stage", "wall ms", "bytes"
    );
    metrics::enable();
    for route in &ROUTES {
        if options.route != "all" && options.route != route.name {
            continue;
        }
        let warm = Warm::default();
        let mut last = rows.len();
        for pass in ["cold", "warm"]
            .into_iter()
            .take(1 + usize::from(options.warm))
        {
            last = rows.len();
            Run {
                route,
                pass,
                warm: &warm,
                verify_intermediate: options.verify_intermediate,
                rows,
                start: Instant::now(),
                lane: 0,
                budget: None,
            }
            .prove_gpu()?;
        }
        if options.concurrent > 0 {
            // Leave room for query buffers and allocator rounding.
            let memory = device.available()?.saturating_sub(1 << 30);
            throughput.push(concurrent(route, &warm, options, memory, &rows[last..])?);
        }
    }
    Ok(())
}
fn route_totals(rows: &[Value]) -> Vec<Value> {
    // Match the Phase 1A five-stage convention. Report initialization,
    // registration and guest/prep separately in the stage list. An aggregate
    // has four stages, since its children are inputs.
    let mut totals = Vec::new();
    for pass in ["cold", "warm"] {
        for route in &ROUTES {
            let stages = rows
                .iter()
                .filter(|r| r["route"] == route.name && r["pass"] == pass);
            let times: Vec<_> = stages
                .clone()
                .filter(|r| {
                    matches!(
                        r["stage"].as_str(),
                        Some(
                            "n22"
                                | "n25"
                                | "n26"
                                | "bridge n22"
                                | "aggregate n22"
                                | "n20"
                                | "n19"
                                | "n17"
                        )
                    )
                })
                .filter_map(|r| r["wall_ms"].as_f64())
                .collect();
            let (count, key, name) = if route.joins() {
                (4, "four_stage_ms", "four")
            } else {
                (5, "five_stage_ms", "five")
            };
            if times.len() == count {
                let tail: f64 = times[1..].iter().sum();
                let max_session = |key: &str| {
                    stages
                        .clone()
                        .filter_map(|r| r["metrics"]["row_sessions"].as_array())
                        .flatten()
                        .filter_map(|s| s[key].as_u64())
                        .max()
                };
                totals.push(json!({
                    "route":route.name, "pass":pass, key:times[0]+tail,
                    "common_tail_ms":tail, "max_live_slots":max_session("live_slots"),
                    "max_instructions":max_session("instructions"),
                    "declined":stages.clone().filter_map(|r|r["metrics"]["declined"].as_u64()).sum::<u64>(),
                    "peak_vram_bytes":stages.filter_map(|r|r["metrics"]["peak_vram_bytes"].as_u64()).max()
                }));
                eprintln!(
                    "{:<9} {name} stages {:.2} ms, common tail {:.2} ms",
                    route.name,
                    times[0] + tail,
                    tail
                );
            }
        }
    }
    totals
}

fn main() -> ExitCode {
    let args: Vec<_> = std::env::args().skip(1).collect();
    let options = Options::parse(&args);
    if options.as_ref().is_some_and(|o| o.concurrent > 1) {
        // A pool worker that waits inside one proof can start a stage of
        // another on the same stack, once per concurrent wrap.
        // SAFETY: No other thread exists yet.
        unsafe { std::env::set_var("RUST_MIN_STACK", "67108864") };
    }
    let (mut rows, mut throughput) = (Vec::new(), Vec::new());
    let result = match &options {
        Some(options) => run(options, &mut rows, &mut throughput),
        None => Err(USAGE.into()),
    };
    let status = if result.is_ok() { "PASS" } else { "FAIL" };
    let error = result.err().map(|e| e.to_string());
    let totals = route_totals(&rows);
    let mut summary = json!({"status":status,"stages":rows,"totals":totals,"error":error});
    if !throughput.is_empty() {
        summary["concurrent"] = throughput.into();
    }
    println!("{summary}");
    if let Some(e) = error {
        eprintln!("cuda-prove FAIL: {e}");
        ExitCode::FAILURE
    } else {
        eprintln!("cuda-prove PASS");
        ExitCode::SUCCESS
    }
}

// Exercise the route and its embedded references without installing a
// device provider. The normal entry point still requires CUDA.
#[test]
#[ignore = "regenerates all five leanVM proofs on CPU, run in release"]
fn leanvm_fixture_chain() -> Result<()> {
    binary_fixture_chain("leanvm")
}

#[test]
#[ignore = "regenerates all five leanPCS proofs on CPU, run in release"]
fn leanpcs_fixture_chain() -> Result<()> {
    binary_fixture_chain("leanpcs")
}

#[test]
#[ignore = "regenerates all five GKR-Keccak proofs on CPU, run in release"]
fn gkr_keccak_fixture_chain() -> Result<()> {
    binary_fixture_chain("gkr-keccak")
}

#[test]
#[ignore = "regenerates the four proofs of the aggregate on CPU, run in release"]
fn aggregate_fixture_chain() -> Result<()> {
    joined_fixture_chain("aggregate")
}

#[test]
#[ignore = "regenerates the four proofs of the aggregate of four on CPU, run in release"]
fn aggregate4_fixture_chain() -> Result<()> {
    joined_fixture_chain("aggregate4")
}

#[cfg(test)]
fn joined_fixture_chain(name: &str) -> Result<()> {
    let rows = fixture_chain(name)?;
    let stages: Vec<_> = rows.iter().map(|r| (&r["stage"], &r["parity"])).collect();
    let pass = ["aggregate n22", "n20", "n19", "n17"].map(|stage| (json!(stage), json!("PASS")));
    let children = (json!("children"), json!("-"));
    let expected: Vec<_> = std::iter::once(&children).chain(&pass).collect();
    assert_eq!(
        stages,
        expected.iter().map(|(a, b)| (a, b)).collect::<Vec<_>>()
    );
    Ok(())
}

#[cfg(test)]
fn fixture_chain(name: &str) -> Result<Vec<Value>> {
    let route = ROUTES
        .iter()
        .find(|route| route.name == name)
        .ok_or(USAGE)?;
    let mut rows = Vec::new();
    Run {
        route,
        pass: "cold",
        warm: &Warm::default(),
        verify_intermediate: true,
        rows: &mut rows,
        start: Instant::now(),
        lane: 0,
        budget: None,
    }
    .prove()?;
    Ok(rows)
}

#[cfg(test)]
fn binary_fixture_chain(name: &str) -> Result<()> {
    let rows = fixture_chain(name)?;
    let stages: Vec<_> = rows.iter().map(|r| r["stage"].as_str().unwrap()).collect();
    let expected = [
        "guest",
        "prep + key",
        "n25",
        "bridge n22",
        "n20",
        "n19",
        "n17",
    ];
    assert_eq!(stages, &expected[usize::from(name != "leanvm")..]);
    if name != "leanvm" {
        assert!(rows.iter().all(|r| r["parity"] == "PASS"));
    }
    Ok(())
}

#[test]
fn binary_cold_and_warm_totals_include_n25() {
    let mut rows = Vec::new();
    for route in ["leanvm", "leanpcs", "gkr-keccak"] {
        for pass in ["cold", "warm"] {
            for stage in ["prep + key", "n25", "bridge n22", "n20", "n19", "n17"] {
                let wall = if stage == "n25" { 7 } else { 1 };
                rows.push(json!({"route":route,"pass":pass,"stage":stage,"wall_ms":wall}));
            }
        }
    }
    let totals = route_totals(&rows);
    assert_eq!(totals.len(), 6);
    for (i, total) in totals.iter().enumerate() {
        assert_eq!(total["route"], ["leanvm", "leanpcs", "gkr-keccak"][i % 3]);
        assert_eq!(total["pass"], ["cold", "warm"][i / 3]);
        assert_eq!(total["five_stage_ms"], 11.0);
        assert_eq!(total["common_tail_ms"], 4.0);
    }
}

/// The four stages of an aggregate have their own total. Its other fields are
/// those of a full chain.
#[test]
fn aggregate_totals_have_four_stages() {
    for route in ["aggregate", "aggregate4"] {
        let mut rows = Vec::new();
        for pass in ["cold", "warm"] {
            for (stage, wall) in [
                ("children", 100),
                ("aggregate n22", 5),
                ("n20", 1),
                ("n19", 1),
                ("n17", 1),
            ] {
                let metrics = json!({"declined":0,"row_sessions":[{"live_slots":80}]});
                rows.push(
                    json!({"route":route,"pass":pass,"stage":stage,"wall_ms":wall,
                    "metrics":metrics}),
                );
            }
        }
        let totals = route_totals(&rows);
        assert_eq!(totals.len(), 2);
        for total in &totals {
            assert_eq!(total["route"], route);
            assert_eq!(
                (&total["four_stage_ms"], &total["common_tail_ms"]),
                (&json!(8.0), &json!(3.0))
            );
            assert_eq!(
                (&total["max_live_slots"], &total["declined"]),
                (&json!(80), &json!(0))
            );
            assert!(total["five_stage_ms"].is_null());
        }
        // An unfinished pass has no total.
        assert_eq!(route_totals(&rows[..9]).len(), 1);
    }
}

/// The outer statement is compared with the registration of the aggregate.
#[test]
fn aggregate_routes_start_from_the_pinned_children() -> Result<()> {
    use starkryoshka_rvm::aggregate::{Aggregate4, aggregate_l1_statement};
    fn outer(name: &str, statement: PublicInputs) -> Result<()> {
        let route = ROUTES.iter().find(|r| r.name == name).ok_or(USAGE)?;
        assert!(route.joins() && route.proofs[0].is_none());
        assert!(route.proofs[1..].iter().all(Option::is_some));
        let mut run = Run {
            route,
            pass: "cold",
            warm: &Warm::default(),
            verify_intermediate: false,
            rows: &mut Vec::new(),
            start: Instant::now(),
            lane: 0,
            budget: None,
        };
        run.outer(statement)
    }
    let [a, b] = pinned_children()?.each_ref().map(Normalized::leaf);
    let two = aggregate_l1_statement(&[a, b])?;
    outer("aggregate", two)?;
    assert!(outer("aggregate", aggregate_l1_statement(&[b, a])?).is_err());

    let [a, b, c, d] = pinned_children4()?.each_ref().map(Normalized::leaf);
    let four = Aggregate4::l1_statement(&[a, b, c, d])?;
    outer("aggregate4", four)?;
    assert!(outer("aggregate4", Aggregate4::l1_statement(&[b, a, c, d])?).is_err());
    // Neither route takes the statement of the other.
    assert!(outer("aggregate", four).is_err() && outer("aggregate4", two).is_err());
    Ok(())
}

#[test]
fn options_keep_existing_flags_and_bound_concurrency() {
    let parse = |s: &str| Options::parse(&s.split(' ').map(String::from).collect::<Vec<_>>());
    let options = |warm, verify_intermediate, concurrent| {
        Some(Options {
            route: "zisk".into(),
            warm,
            verify_intermediate,
            concurrent,
        })
    };
    assert_eq!(parse("--route zisk"), options(false, false, 0));
    assert_eq!(parse("--route zisk --warm"), options(true, false, 0));
    assert_eq!(
        parse("--route zisk --verify-intermediate --warm"),
        options(true, true, 0)
    );
    assert_eq!(
        parse("--route zisk --concurrent 2"),
        options(true, false, 2)
    );
    assert!(parse("--route all --warm --concurrent 8").is_some());
    for route in ["aggregate", "aggregate4"] {
        let options = parse(&format!("--route {route} --warm --verify-intermediate")).unwrap();
        assert!(options.route == route && options.warm && options.verify_intermediate);
    }
    // The usage names every route.
    let named = USAGE.split([' ', '|']).collect::<Vec<_>>();
    assert!(ROUTES.iter().all(|route| named.contains(&route.name)));
    for bad in [
        "--route",
        "--route none",
        "--route aggregate2",
        "--warm --route zisk",
        "--route zisk --concurrent",
        "--route zisk --concurrent 0",
        "--route zisk --concurrent 9",
        "--route zisk --concurrent two",
        "--route zisk --fast",
    ] {
        assert_eq!(parse(bad), None, "{bad}");
    }
}

#[test]
fn concurrent_counters_ignore_completion_order() {
    let stage =
        |names: &[&str], declined| json!({"lookups":names,"declined":declined,"row_sessions":[{}]});
    let serial = [
        stage(&["first", "second"], 0),
        stage(&["aux"], 1),
        Value::Null,
    ];
    let shared = stage(&["aux", "second", "first"], 1);
    let (names, declined, sessions) = counters(serial.iter());
    assert_eq!((declined, sessions), (1, 2));
    assert_eq!(names, counters(std::iter::once(&shared)).0);
}

#[test]
fn routes_require_gpu_execution() {
    let mut m =
        json!({"declined":0,"lookups":["first","second"],"row_sessions":[{"live_slots":80}]});
    assert!(check_metrics("n25", &m).is_ok());
    assert!(check_metrics("bridge n22", &m).is_err());
    m["lookups"] = json!(["aux"]);
    assert!(check_metrics("n25", &m).is_err());
    assert!(check_metrics("bridge n22", &m).is_ok());
    m["declined"] = json!(1);
    assert!(check_metrics("n20", &m).is_err());
    assert!(check_metrics("aggregate n22", &m).is_err());
    m["declined"] = json!(0);
    assert!(check_metrics("aggregate n22", &m).is_ok());
    assert!(check_metrics("children", &m).is_err());
    m["row_sessions"] = json!([]);
    assert!(check_metrics("n20", &m).is_err());
    assert!(check_metrics("aggregate n22", &m).is_err());
    m["lookups"] = json!([]);
    assert!(check_metrics("children", &m).is_ok());
    assert!(check_metrics("n17", &m).is_err());
}
