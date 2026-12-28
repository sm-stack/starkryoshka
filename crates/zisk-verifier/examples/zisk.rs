//! Regenerate or replay the `ZisK` chain. Each cache hit is verified under
//! a key derived from the guest and a proof-independent fixed program.
use starkryoshka_adapter_common::{PublicInputs, ZkVmId};
use starkryoshka_rvm::{
    self as rvm, Key, Policy,
    layout::Layout,
    proof::late,
    recursion::{ProofReader, complete, late::bridge, shrink},
    registry::chain_vkey,
};
use starkryoshka_stage_b_core_pcs::vmless;
use starkryoshka_transcript::{poseidon2::encode, prover_threads};
use starkryoshka_zisk_verifier::{Execution, Vadcop};
use std::{fmt::Write, fs, path::Path, time::Instant};

type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
const ROM: [u64; 4] = [
    7_446_428_795_450_488_681,
    14_079_471_120_546_152_230,
    10_336_116_091_114_721_665,
    560_677_452_129_968_275,
];

fn hex(bytes: &[u8]) -> Result<String> {
    let mut out = String::from("0x");
    for b in bytes {
        write!(out, "{b:02x}")?;
    }
    Ok(out)
}

fn layer(
    path: &Path,
    make: impl FnOnce() -> Result<Vec<u8>>,
    verify: impl FnOnce(&[u8]) -> Result<()>,
) -> Result<Vec<u8>> {
    let start = Instant::now();
    let exists = path.exists();
    let proof = if exists { fs::read(path)? } else { make()? };
    verify(&proof)?;
    if !exists {
        fs::write(path, &proof)?;
    }
    println!(
        "{} verified {} bytes in {:?}",
        path.display(),
        proof.len(),
        start.elapsed()
    );
    Ok(proof)
}

fn main() -> Result<()> {
    println!("prover workers {}", prover_threads());
    let out = std::env::args_os().nth(1).ok_or("output directory")?;
    let dir = Path::new(&out);
    fs::create_dir_all(dir)?;
    let execution = Execution::new(ROM, include_bytes!("../fixtures/poseidon2_leaf.bin"))?;
    println!(
        "AIR rows {:?} total {}",
        execution.counts(),
        execution.counts().iter().sum::<usize>()
    );
    let key = Execution::registration(ROM)?;
    assert_eq!(key.fixed, execution.key()?.fixed);
    let public = PublicInputs {
        zkvm_id: ZkVmId::Zisk,
        program_vkey: key.vk(&Vadcop)?,
        public_values_hash: execution.hash(),
    };
    let (statement, blank) = bridge(&Vadcop, &key, public, None)?;
    let layout = blank.required_layout(18);
    println!(
        "bridge rows {} cells {}",
        layout.used_rows(),
        layout.memory * 16
    );
    let trusted = complete(Policy::ADAPTER_N24, blank)?;
    let bridge_key = Key {
        policy: Policy::ADAPTER_N24,
        layout: trusted.layout,
        program: trusted.program_digest(),
    };
    let shrink_key = rvm::recursion::shrink_key(Policy::SHRINK_N20, &bridge_key)?;
    assert_eq!(shrink_key.layout, Layout::SHRINK_N20);
    let chain = [
        key.program(&Vadcop)?,
        bridge_key.program,
        shrink_key.program,
    ];
    let proof = layer(
        &dir.join("zisk.n22"),
        || Ok(late::prove(&Vadcop, &key, public, &execution)?),
        |p| Ok(late::verify(&Vadcop, &key, public, p)?),
    )?;
    let (bound, circuit) = bridge(&Vadcop, &key, public, Some(&proof))?;
    assert_eq!(statement, bound);
    let bridge_machine = complete(Policy::ADAPTER_N24, circuit)?;
    assert_eq!(bridge_machine.program_digest(), bridge_key.program);
    let proof = layer(
        &dir.join("zisk.n24"),
        || Ok(rvm::prove(&bridge_key, statement, &bridge_machine.trace())?),
        |p| Ok(rvm::verify(&bridge_key, statement, p)?),
    )?;
    let (n20, circuit) = shrink(&bridge_key, statement, &mut ProofReader::new(&proof))?;
    let machine = complete(Policy::SHRINK_N20, circuit)?;
    assert_eq!(machine.program_digest(), shrink_key.program);
    let proof = layer(
        &dir.join("zisk.n20"),
        || Ok(rvm::prove(&shrink_key, n20, &machine.trace())?),
        |p| Ok(rvm::verify(&shrink_key, n20, p)?),
    )?;
    let (outer, table) = rvm::fixed::materialize(shrink_key.program, n20, &proof)?;
    assert_eq!(outer.program_vkey, chain_vkey(&chain, &public.program_vkey));
    assert_eq!(outer.public_values_hash, public.public_values_hash);
    assert_eq!(outer.zkvm_id, ZkVmId::Zisk);
    let core = layer(
        &dir.join("zisk.n19"),
        || Ok(vmless::prove_core(outer, &table)?),
        |p| {
            vmless::verify_core(outer, p)?;
            Ok(())
        },
    )?;
    let proof = layer(
        &dir.join("zisk.bin"),
        || Ok(vmless::prove(outer, &core)?),
        |p| {
            vmless::verify(outer, p)?;
            Ok(())
        },
    )?;
    assert!(proof.len() < 40_000);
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
    let path = dir.join("zisk.json");
    if path.exists() {
        assert_eq!(fs::read_to_string(path)?, json);
    } else {
        fs::write(path, json)?;
    }
    Ok(())
}
