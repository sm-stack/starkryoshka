//! Generate and replay complete mini-circuit proofs.
use super::{Digest, Fixture, Result, WrapMode, fs, words};
use starkryoshka_adapter_common::{PublicInputs, ZkVmId};
use starkryoshka_circuit_dsl::{encode, hash};
use starkryoshka_field::Fp;
use starkryoshka_wrapper_core::{
    SetupMode,
    mini::{Fixed, Policy},
};
use std::{
    path::{Path, PathBuf},
    time::Instant,
};
const CASES: [&str; 4] = ["direct", "direct-zk", "tree", "tree-zk"];
fn public() -> PublicInputs {
    let input = [1, 0x1234_5678_9abc_def0, 0xfeed_face, 0xffff_ffff_0000_0000].map(Fp::from_u64);
    PublicInputs {
        zkvm_id: ZkVmId::Zisk,
        program_vkey: encode(input),
        public_values_hash: encode(hash(input)),
    }
}
fn params(profile: &str, name: &str) -> Result<(Policy, PathBuf)> {
    if !CASES.contains(&name) {
        return Err("expected direct, direct-zk, tree or tree-zk".into());
    }
    let mode = if name.ends_with("-zk") {
        WrapMode::Zk
    } else {
        WrapMode::NonZk
    };
    let setup = if name.starts_with("direct") {
        SetupMode::DirectEval
    } else {
        SetupMode::CommittedTree
    };
    let base = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    match profile {
        "n16" => Ok((
            Policy::new(mode, setup),
            base.join(format!("contracts/test/fixtures/e2e-n16-{name}.json")),
        )),
        "fast" => Ok((
            Policy::test_only(mode, setup),
            base.join(format!("contracts/test/fixtures/e2e-fast-{name}.json")),
        )),
        _ => Err("expected n16 or fast".into()),
    }
}
fn replay(p: Policy, f: &Fixture) -> Result<()> {
    let word = |key: &str| -> Result<Digest> {
        match words(f, key)?.as_slice() {
            [one] => Ok(*one),
            _ => Err("expected one word".into()),
        }
    };
    let public = public();
    if word("programVkey")? != public.program_vkey
        || word("publicValuesHash")? != public.public_values_hash
        || word("params")? != p.param_digest()?
    {
        return Err("fixture binding mismatch".into());
    }
    let nodes = words(f, "frontier")?;
    let fixed = Fixed {
        root: word("setupRoot")?,
        frontier: (!nodes.is_empty()).then_some(&nodes),
    };
    let bytes = hex::decode(
        f.get("proof")
            .and_then(|s| s.strip_prefix("0x"))
            .ok_or("bad proof")?,
    )?;
    let start = Instant::now();
    p.verify(public, fixed, &bytes)?;
    let elapsed = start.elapsed();
    let zero = p.zero_len();
    println!(
        "verified {elapsed:?}, 32 + {zero} + {} = {} B",
        bytes.len().saturating_sub(32 + zero),
        bytes.len()
    );
    Ok(())
}
#[cfg(feature = "prover")]
pub fn emit(profile: &str, name: &str) -> Result<()> {
    use super::encoded;
    let (p, path) = params(profile, name)?;
    let public = public();
    let now = Instant::now();
    let proof = p.prove(public)?;
    println!("{profile} {name} proved in {:?}", now.elapsed());
    let f = Fixture::from([
        ("programVkey".into(), encoded(&public.program_vkey)),
        (
            "publicValuesHash".into(),
            encoded(&public.public_values_hash),
        ),
        ("setupRoot".into(), encoded(&proof.root)),
        ("params".into(), encoded(&p.param_digest()?)),
        ("frontier".into(), encoded(proof.frontier.as_flattened())),
        ("proof".into(), encoded(&proof.bytes)),
    ]);
    replay(p, &f)?;
    if let Some(parent) = path.parent() {
        fs::create_dir_all(parent)?;
    }
    fs::write(path, serde_json::to_string_pretty(&f)? + "\n")?;
    Ok(())
}
/// Separate processes give each case its own peak RSS on macOS.
#[cfg(feature = "prover")]
pub fn bench(profile: &str) -> Result<()> {
    let exe = std::env::current_exe()?;
    for name in CASES {
        let _ = params(profile, name)?;
        let mut command = std::process::Command::new("/usr/bin/time");
        command.arg(if cfg!(target_os = "macos") {
            "-l"
        } else {
            "-v"
        });
        let status = command
            .arg(&exe)
            .args(["emit-e2e", profile, name])
            .status()?;
        if !status.success() {
            return Err(format!("benchmark failed for {profile} {name}: {status}").into());
        }
    }
    Ok(())
}
pub fn verify(profile: &str, case: Option<&str>) -> Result<()> {
    let cases = case.as_ref().map_or(CASES.as_slice(), std::slice::from_ref);
    for &name in cases {
        let (p, path) = params(profile, name)?;
        print!("{profile} {name} ");
        replay(p, &serde_json::from_slice(&fs::read(path)?)?)?;
    }
    Ok(())
}
