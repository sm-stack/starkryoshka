//! Regenerate or replay the SP1 chain. Each cache hit is verified under
//! a key derived from the guest and a proof-independent fixed program.
use starkryoshka_adapter_common::{PublicInputs, ZkVmId};
use starkryoshka_rvm::{
    self as rvm, Key, Policy,
    layout::Layout,
    proof::late,
    recursion::{ProofReader, complete, late::bridge, shrink},
    registry::chain_vkey,
};
use starkryoshka_sp1_verifier::{Execution, PROGRAM, Shrink};
use starkryoshka_stage_b_core_pcs::vmless;
use starkryoshka_transcript::{poseidon2::encode, prover_threads};
use std::{fmt::Write, fs, path::Path, time::Instant};

type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

fn hex(bytes: &[u8]) -> Result<String> {
    let mut out = String::from("0x");
    for b in bytes {
        write!(out, "{b:02x}")?;
    }
    Ok(out)
}

fn layer<T>(
    path: &Path,
    make: impl FnOnce() -> Result<Vec<u8>>,
    verify: impl FnOnce(&[u8]) -> Result<T>,
) -> Result<(Vec<u8>, T)> {
    let start = Instant::now();
    let exists = path.exists();
    let proof = if exists { fs::read(path)? } else { make()? };
    let checked = verify(&proof)?;
    if !exists {
        fs::write(path, &proof)?;
    }
    println!(
        "{} verified {} bytes in {:?}",
        path.display(),
        proof.len(),
        start.elapsed()
    );
    Ok((proof, checked))
}

fn register(shared: bool) -> Result<(late::Key, Option<late::FixedCommitment>)> {
    let start = Instant::now();
    let (key, fixed) = if shared {
        let (key, handle) = Execution::registration_with_fixed(PROGRAM)?;
        (key, Some(handle))
    } else {
        (Execution::registration(PROGRAM)?, None)
    };
    println!("registration {:?} shared {shared}", start.elapsed());
    println!(
        "fixed {} first {}",
        hex(&encode(key.fixed.0))?,
        key.fixed.1.as_u64()
    );
    Ok((key, fixed))
}

fn prove_n26(
    path: &Path,
    execution: &Execution<'_>,
    key: &late::Key,
    public: PublicInputs,
    fixed: Option<&late::FixedCommitment>,
    prepared: Option<late::Prepared>,
) -> Result<(PublicInputs, rvm::circuit::Circuit)> {
    let (_, checked) = layer(
        path,
        || {
            let start = Instant::now();
            let bytes = late::prove_prepared(
                &Shrink,
                key,
                public,
                execution,
                fixed,
                prepared.ok_or("proof cache disappeared")?,
            )?;
            println!("n26 prove only {:?}", start.elapsed());
            Ok(bytes)
        },
        |p| Ok(bridge(&Shrink, key, public, Some(p))?),
    )?;
    Ok(checked)
}

fn main() -> Result<()> {
    println!("prover workers {}", prover_threads());
    let mut args = std::env::args_os().skip(1);
    let out = args.next().ok_or("output directory")?;
    let shared = match args.next() {
        None => false,
        Some(arg) if arg == "--shared-fixed" && args.next().is_none() => true,
        _ => return Err("usage: sp1 OUTPUT [--shared-fixed]".into()),
    };
    let dir = Path::new(&out);
    fs::create_dir_all(dir)?;
    let path = dir.join("sp1.n26");
    let words = include_bytes!("../fixtures/shrink.words");
    let (execution, prepared) = if path.exists() {
        (Execution::new(PROGRAM, words)?, None)
    } else {
        let (exec, tables) = Execution::prepare_proof(PROGRAM, words)?;
        (exec, Some(tables))
    };
    println!("AIR rows {}", execution.rows());
    let (key, fixed) = register(shared)?;
    let public = PublicInputs {
        zkvm_id: ZkVmId::Sp1,
        program_vkey: key.vk(&Shrink)?,
        public_values_hash: execution.hash(),
    };
    let (statement, blank) = bridge(&Shrink, &key, public, None)?;
    let layout = blank.required_layout(Policy::BRIDGE_N22.row_log());
    println!(
        "bridge rows {} cells {}",
        layout.used_rows(),
        layout.memory * 16
    );
    let trusted = complete(Policy::BRIDGE_N22, blank)?;
    let bridge_key = Key {
        policy: Policy::BRIDGE_N22,
        layout: trusted.layout,
        program: trusted.program_digest(),
    };
    let shrink_key = rvm::recursion::shrink_key(Policy::SHRINK_N20, &bridge_key)?;
    assert_eq!(shrink_key.layout, Layout::SHRINK_N20);
    let chain = [
        key.program(&Shrink)?,
        bridge_key.program,
        shrink_key.program,
    ];
    let (bound, circuit) = prove_n26(&path, &execution, &key, public, fixed.as_ref(), prepared)?;
    drop(fixed);
    assert_eq!(statement, bound);
    let bridge_machine = complete(Policy::BRIDGE_N22, circuit)?;
    assert_eq!(bridge_machine.program_digest(), bridge_key.program);
    let (proof, ()) = layer(
        &dir.join("sp1.n22"),
        || Ok(rvm::prove(&bridge_key, statement, &bridge_machine.trace())?),
        |p| Ok(rvm::verify(&bridge_key, statement, p)?),
    )?;
    let (n20, circuit) = shrink(&bridge_key, statement, &mut ProofReader::new(&proof))?;
    let machine = complete(Policy::SHRINK_N20, circuit)?;
    assert_eq!(machine.program_digest(), shrink_key.program);
    let (_, (outer, table)) = layer(
        &dir.join("sp1.n20"),
        || Ok(rvm::prove(&shrink_key, n20, &machine.trace())?),
        |p| Ok(rvm::fixed::materialize(shrink_key.program, n20, p)?),
    )?;
    assert_eq!(outer.program_vkey, chain_vkey(&chain, &public.program_vkey));
    assert_eq!(outer.public_values_hash, public.public_values_hash);
    assert_eq!(outer.zkvm_id, ZkVmId::Sp1);
    let (_, checked) = layer(
        &dir.join("sp1.n19"),
        || Ok(vmless::prove_core(outer, &table)?),
        |p| Ok(vmless::CheckedCore::new(outer, p)?),
    )?;
    let (proof, ()) = layer(
        &dir.join("sp1.bin"),
        || Ok(checked.prove()?),
        |p| {
            vmless::verify(outer, p)?;
            Ok(())
        },
    )?;
    assert!(proof.len() <= 39_424);
    let [a, b, c] = chain.map(encode);
    let json = format!(
        "{{\n  \"programs\": [\"{}\", \"{}\", \"{}\"],\n  \"vk\": \"{}\",\n  \"pvh\": \"{}\",\n  \"v\": \"{}\",\n  \"wiring\": \"{}\",\n  \"first\": {}\n}}\n",
        hex(&a)?,
        hex(&b)?,
        hex(&c)?,
        hex(&public.program_vkey)?,
        hex(&public.public_values_hash)?,
        hex(&outer.program_vkey)?,
        hex(&encode(key.fixed.0))?,
        key.fixed.1.as_u64()
    );
    let path = dir.join("sp1.json");
    if path.exists() {
        assert_eq!(fs::read_to_string(path)?, json);
    } else {
        fs::write(path, json)?;
    }
    Ok(())
}
