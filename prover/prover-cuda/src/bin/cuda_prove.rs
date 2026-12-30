//! Fresh proofs only. Fixtures are comparison inputs, never stage inputs.
use serde_json::{Value, json};
use starkryoshka_adapter_common::{PublicInputs, ZkVmId};
use starkryoshka_leanvm_verifier::{opening, vectors};
use starkryoshka_prover_cuda::metrics;
use starkryoshka_rvm::{
    self as rvm, Key, Policy,
    leanvm::{Execution, LeanVm},
    proof::late::{self, Prover},
    recursion::{
        ProofReader, complete,
        late::{bridge, build_bridge},
        shrink, shrink_key,
    },
};
use starkryoshka_sp1_verifier::{self as sp1, Shrink};
use starkryoshka_stage_b_core_pcs::vmless;
use starkryoshka_transcript::phase;
use starkryoshka_transcript::poseidon2::encode;
use starkryoshka_zisk_verifier::{self as zisk, Vadcop};
use std::{process::ExitCode, time::Instant};

type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
const USAGE: &str = "usage: cuda-prove --route zisk|sp1|leanvm|leanpcs|gkr-keccak|all [--warm] [--verify-intermediate]";
const ROM: [u64; 4] = [
    7_446_428_795_450_488_681,
    14_079_471_120_546_152_230,
    10_336_116_091_114_721_665,
    560_677_452_129_968_275,
];

struct Route {
    name: &'static str,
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
const ROUTES: [Route; 5] = [
    Route {
        name: "zisk",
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
        registry: include_str!("../../../../core/stage-b-core-pcs/fixtures/leanvm.json"),
        proofs: [
            fixture!("core/stage-b-core-pcs", "leanvm.n25"),
            fixture!("core/stage-b-core-pcs", "leanvm.n22"),
            fixture!("core/stage-b-core-pcs", "leanvm.n20"),
            None,
            fixture!("core/stage-b-core-pcs", "vmless/leanvm.bin"),
        ],
    },
    Route {
        name: "leanpcs",
        registry: include_str!("../../../../core/stage-b-core-pcs/fixtures/leanpcs.json"),
        proofs: [
            fixture!("core/stage-b-core-pcs", "leanpcs.n25"),
            fixture!("core/stage-b-core-pcs", "leanpcs.n22"),
            fixture!("core/stage-b-core-pcs", "leanpcs.n20"),
            fixture!("core/stage-b-core-pcs", "leanpcs.n19"),
            fixture!("core/stage-b-core-pcs", "vmless/leanpcs.bin"),
        ],
    },
    Route {
        name: "gkr-keccak",
        registry: include_str!("../../../../core/stage-b-core-pcs/fixtures/gkr_keccak.json"),
        proofs: [
            fixture!("core/stage-b-core-pcs", "gkr_keccak.n25"),
            fixture!("core/stage-b-core-pcs", "gkr_keccak.n22"),
            fixture!("core/stage-b-core-pcs", "gkr_keccak.n20"),
            fixture!("core/stage-b-core-pcs", "gkr_keccak.n19"),
            fixture!("core/stage-b-core-pcs", "vmless/gkr_keccak.bin"),
        ],
    },
];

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

struct Run<'a> {
    route: &'a Route,
    pass: &'static str,
    keys: Option<([u8; 32], PublicInputs, Key, Key)>,
    guest: Option<opening::Guest>,
    verify_intermediate: bool,
    rows: &'a mut Vec<Value>,
    start: Instant,
}
impl Run<'_> {
    fn record(&mut self, stage: &str, proof: Option<&[u8]>, expected: Option<&[u8]>) -> Result<()> {
        let elapsed = ms(self.start);
        let metrics = metrics::take(elapsed);
        let status = match (proof, expected) {
            (Some(got), Some(reference)) => {
                compare(&format!("{} {stage}", self.route.name), got, reference)?;
                "PASS"
            }
            (Some(_), None) => "verified",
            _ => "-",
        };
        let size = proof.map_or(0, <[u8]>::len);
        eprintln!(
            "{:<9} {stage:<16} {elapsed:12.2} {size:9} {status}",
            self.route.name
        );
        self.rows.push(json!({
            "route":self.route.name, "stage":stage, "wall_ms":elapsed,
            "bytes":size, "parity":status,"pass":self.pass,"metrics":metrics
        }));
        self.start = Instant::now();
        Ok(())
    }
    fn proof(&mut self, i: usize, bytes: &[u8]) -> Result<()> {
        let first = match self.route.name {
            "zisk" => "n22",
            "leanvm" | "leanpcs" | "gkr-keccak" => "n25",
            "sp1" => "n26",
            _ => return Err(USAGE.into()),
        };
        self.record(
            [first, "bridge n22", "n20", "n19", "n17"][i],
            Some(bytes),
            self.route.proofs[i],
        )
    }
    fn prove_gpu(&mut self) -> Result<()> {
        let start = self.rows.len();
        self.prove()?;
        if matches!(self.route.name, "leanpcs" | "gkr-keccak") {
            for row in &self.rows[start..] {
                check_membership_metrics(row["stage"].as_str().ok_or("stage")?, &row["metrics"])?;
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
                let (key, fixed) = exec.checked_registration_with_fixed()?;
                let public = PublicInputs {
                    zkvm_id: ZkVmId::Zisk,
                    program_vkey: key.vk(&Vadcop)?,
                    public_values_hash: exec.hash(),
                };
                drop(timer);
                self.record("registration", None, None)?;
                let proof = late::prove_with_fixed(&Vadcop, &key, public, &exec, &fixed)?;
                drop((exec, fixed));
                self.finish(&Vadcop, key, public, proof)
            }
            "sp1" => {
                let timer = phase("prep");
                let (exec, tables, key, fixed) = sp1::Execution::prepare_registered(
                    sp1::PROGRAM,
                    include_bytes!("../../../../adapters/sp1-verifier/fixtures/shrink.words"),
                )?;

                let public = PublicInputs {
                    zkvm_id: ZkVmId::Sp1,
                    program_vkey: key.vk(&Shrink)?,
                    public_values_hash: exec.hash(),
                };
                drop(timer);
                self.record("prep + register", None, None)?;
                let proof =
                    late::prove_prepared(&Shrink, &key, public, &exec, Some(&fixed), tables)?;
                drop(fixed);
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
                    fixture!("core/stage-b-core-pcs", "leanpcs.key"),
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
                    fixture!("core/stage-b-core-pcs", "gkr_keccak.key"),
                )
            }
            _ => Err(USAGE.into()),
        }
    }
    fn leanvm(&mut self) -> Result<()> {
        let timer = phase("guest_setup");
        let claims = vectors::claims().ok_or("guest claims")?;
        if self.guest.is_none() {
            self.guest = Some(opening::Guest::new(
                vectors::guest_words().ok_or("guest words")?,
                *vectors::GUEST_IV,
            )?);
        }
        let cache = self.guest.as_ref().ok_or("guest cache")?;
        let root = cache.root();
        drop(timer);
        let (exec, opening) = Execution::with_guest(vectors::PROOF, &claims, cache)?;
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
            fixture!("core/stage-b-core-pcs", "leanvm.key"),
        )
    }
    fn binary<P: Prover + Sync>(
        &mut self,
        air: impl late::Air + Sync,
        pvh: [u8; 32],
        exec: P,
        registered: impl FnOnce(&P, late::Commitment) -> late::Key,
        reference: Option<&[u8]>,
    ) -> Result<()> {
        let timer = phase("prep");
        let base = exec.base()?;
        let fixed = late::FixedCommitment::new(&air, base.columns[0].clone())?;
        let key = registered(&exec, fixed.commitment());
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
        let proof = late::prove_prepared(&air, &key, public, &exec, Some(&fixed), (base, None))?;
        drop((exec, fixed));
        self.finish(&air, key, public, proof)
    }
    fn finish(
        &mut self,
        air: &(impl late::Air + Sync),
        key: late::Key,
        public: PublicInputs,
        proof: Vec<u8>,
    ) -> Result<()> {
        self.proof(0, &proof)?;
        let timer = phase("prep");
        let pool = starkryoshka_transcript::prover_pool()?;
        let trusted = self.keys.filter(|(vk, ..)| *vk == public.program_vkey);
        let (trusted, actual) = pool.install(|| {
            rayon::join(
                || {
                    if let Some((_, mut statement, bridge_key, _)) = trusted {
                        statement.public_values_hash = public.public_values_hash;
                        return Ok((statement, bridge_key));
                    }
                    let (statement, blank) = bridge(air, &key, public, None)?;
                    let machine = complete(Policy::BRIDGE_N22, blank)?;
                    Ok::<_, rvm::RvmError>((
                        statement,
                        Key {
                            policy: Policy::BRIDGE_N22,
                            layout: machine.layout,
                            program: machine.program_digest(),
                        },
                    ))
                },
                || {
                    let (bound, circuit) = if self.verify_intermediate {
                        bridge(air, &key, public, Some(&proof))?
                    } else {
                        build_bridge(air, &key, public, Some(&proof))?
                    };
                    Ok::<_, rvm::RvmError>((bound, complete(Policy::BRIDGE_N22, circuit)?.trace()))
                },
            )
        });
        let (statement, bridge_key) = trusted?;
        // Trace construction already hashed the program to populate memory.
        let (bound, trace) = actual?;
        if bound != statement || trace.program != bridge_key.program {
            return Err("bridge binding".into());
        }
        drop(timer);
        let proof = rvm::prove(&bridge_key, statement, &trace)?;
        drop(trace);
        if self.verify_intermediate {
            let _timer = phase("verify");
            rvm::verify(&bridge_key, statement, &proof)?;
        }
        self.proof(1, &proof)?;

        let timer = phase("prep");
        let (key20, actual) = pool.install(|| {
            rayon::join(
                || {
                    self.keys
                        .filter(|(vk, ..)| *vk == public.program_vkey)
                        .map_or_else(
                            || shrink_key(Policy::SHRINK_N20, &bridge_key),
                            |(_, _, _, key)| Ok(key),
                        )
                },
                || {
                    let (n20, circuit) =
                        shrink(&bridge_key, statement, &mut ProofReader::new(&proof))?;
                    Ok::<_, rvm::RvmError>((n20, complete(Policy::SHRINK_N20, circuit)?.trace()))
                },
            )
        });
        let key20 = key20?;
        let (n20, trace) = actual?;
        if trace.program != key20.program {
            return Err("shrink binding".into());
        }
        self.keys = Some((public.program_vkey, statement, bridge_key, key20));
        drop(timer);
        let proof = rvm::prove(&key20, n20, &trace)?;
        drop(trace);
        if self.verify_intermediate {
            let _timer = phase("verify");
            rvm::verify(&key20, n20, &proof)?;
        }
        self.proof(2, &proof)?;

        let timer = phase("prep");
        let (outer, table) = rvm::fixed::materialize_proved(&key20, n20, &proof)?;
        let pinned: Value = serde_json::from_str(self.route.registry)?;
        let hex = |data: [u8; 32]| format!("0x{}", data.map(|b| format!("{b:02x}")).concat());
        if outer.zkvm_id != public.zkvm_id
            || pinned["v"] != hex(outer.program_vkey)
            || pinned["pvh"] != hex(outer.public_values_hash)
        {
            return Err("outer statement differs from registered fixture".into());
        }
        drop(timer);
        let (core, checked) = vmless::prove_checked_core(outer, &table)?;
        self.proof(3, &core)?;
        let proof = checked.prove()?;
        {
            let _timer = phase("verify");
            vmless::verify(outer, &proof)?;
        }
        self.proof(4, &proof)
    }
}

// Require positive evidence of resident lookup generation and row execution.
// A missing resident handle can otherwise select the CPU before dispatch.
fn check_membership_metrics(stage: &str, metrics: &Value) -> Result<()> {
    let expected = match stage {
        "n25" => json!(["first", "second"]),
        "bridge n22" | "n20" => json!(["aux"]),
        "prep + key" | "n19" | "n17" => json!([]),
        _ => return Err("unexpected membership stage".into()),
    };
    if metrics["declined"] != 0
        || metrics["lookups"] != expected
        || (stage != "prep + key" && metrics["row_sessions"][0].is_null())
    {
        return Err(format!("membership {stage} incomplete CUDA execution").into());
    }
    Ok(())
}

fn run(rows: &mut Vec<Value>) -> Result<()> {
    let args: Vec<_> = std::env::args().skip(1).collect();
    let [flag, route, options @ ..] = args.as_slice() else {
        return Err(USAGE.into());
    };
    if options
        .iter()
        .any(|s| !matches!(s.as_str(), "--warm" | "--verify-intermediate"))
        || flag != "--route"
        || !(route == "all" || ROUTES.iter().any(|r| r.name == route))
    {
        return Err(USAGE.into());
    }
    let start = Instant::now();
    starkryoshka_prover_cuda::install()?;
    let warmup = ms(start);
    rows.push(json!({"stage":"initialization","wall_ms":warmup}));
    eprintln!("CUDA and public spectra ready in {warmup:.2} ms");
    eprintln!(
        "{:<9} {:<16} {:>12} {:>9} parity",
        "route", "stage", "wall ms", "bytes"
    );
    metrics::enable();
    for r in &ROUTES {
        if route == "all" || route == r.name {
            let mut run = Run {
                route: r,
                pass: "cold",
                keys: None,
                guest: None,
                verify_intermediate: options.iter().any(|s| s == "--verify-intermediate"),
                rows,
                start: Instant::now(),
            };
            run.prove_gpu()?;
            if options.iter().any(|s| s == "--warm") {
                run.pass = "warm";
                run.start = Instant::now();
                run.prove_gpu()?;
            }
        }
    }
    Ok(())
}
fn route_totals(rows: &[Value]) -> Vec<Value> {
    // Match the Phase 1A five-stage convention. Report initialization,
    // registration and guest/prep separately in the stage list.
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
                        Some("n22" | "n25" | "n26" | "bridge n22" | "n20" | "n19" | "n17")
                    )
                })
                .filter_map(|r| r["wall_ms"].as_f64())
                .collect();
            if times.len() == 5 {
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
                    "route":route.name, "pass":pass, "five_stage_ms":times[0]+tail,
                    "common_tail_ms":tail, "max_live_slots":max_session("live_slots"),
                    "max_instructions":max_session("instructions"),
                    "declined":stages.clone().filter_map(|r|r["metrics"]["declined"].as_u64()).sum::<u64>(),
                    "peak_vram_bytes":stages.filter_map(|r|r["metrics"]["peak_vram_bytes"].as_u64()).max()
                }));
                eprintln!(
                    "{:<9} five stages {:.2} ms, common tail {:.2} ms",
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
    let mut rows = Vec::new();
    let result = run(&mut rows);
    let status = if result.is_ok() { "PASS" } else { "FAIL" };
    let error = result.err().map(|e| e.to_string());
    let totals = route_totals(&rows);
    println!(
        "{}",
        json!({"status":status,"stages":rows,"totals":totals,"error":error})
    );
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

#[cfg(test)]
fn binary_fixture_chain(name: &str) -> Result<()> {
    let route = ROUTES
        .iter()
        .find(|route| route.name == name)
        .ok_or(USAGE)?;
    let mut rows = Vec::new();
    Run {
        route,
        pass: "cold",
        keys: None,
        guest: None,
        verify_intermediate: true,
        rows: &mut rows,
        start: Instant::now(),
    }
    .prove()?;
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

#[test]
fn leanpcs_requires_gpu_execution() {
    let mut m =
        json!({"declined":0,"lookups":["first","second"],"row_sessions":[{"live_slots":80}]});
    assert!(check_membership_metrics("n25", &m).is_ok());
    assert!(check_membership_metrics("bridge n22", &m).is_err());
    m["lookups"] = json!(["aux"]);
    assert!(check_membership_metrics("n25", &m).is_err());
    assert!(check_membership_metrics("bridge n22", &m).is_ok());
    m["declined"] = json!(1);
    assert!(check_membership_metrics("n20", &m).is_err());
    m["declined"] = json!(0);
    m["row_sessions"] = json!([]);
    assert!(check_membership_metrics("n20", &m).is_err());
}
