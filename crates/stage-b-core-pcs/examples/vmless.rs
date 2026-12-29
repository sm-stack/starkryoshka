//! Regenerate and check the fixed circuit proofs, starting at shrink n20.
//! An optional output directory isolates both proofs from the usual cache and fixtures.
use starkryoshka_adapter_common::{PublicInputs, ZkVmId};
use starkryoshka_beep::recursive::PUBLIC;
use starkryoshka_rvm::{
    self as rvm, Key, Policy,
    example::{Counter, statement, trace},
    layout::Layout,
    recursion::{ProofReader, complete, shrink},
    registry::chain_vkey,
};
use starkryoshka_stage_b_core_pcs::{
    layout,
    vmless::{CheckedCore, prove_core, verify, verify_core},
};
use starkryoshka_transcript::poseidon2::{Digest, decode, encode};
use std::{fs, path::Path, time::Instant};

type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

fn read_public(raw: &[u8]) -> Result<PublicInputs> {
    if raw.len() != 65 || raw[0] != 3 {
        return Err("statement".into());
    }
    Ok(PublicInputs {
        zkvm_id: ZkVmId::LeanVm,
        program_vkey: raw[1..33].try_into()?,
        public_values_hash: raw[33..].try_into()?,
    })
}

fn counter(tmp: &Path) -> Result<()> {
    let now = Instant::now();
    let key = Key {
        policy: Policy::BRIDGE_N22,
        layout: Counter {
            row_log: Policy::BRIDGE_N22.row_log(),
        },
        program: Counter::PROGRAM,
    };
    let input = statement(5, 1 << Policy::BRIDGE_N22.row_log());
    let bytes = rvm::prove(&key, input, &trace(key.layout, 5))?;
    rvm::verify(&key, input, &bytes)?;
    let (public, circuit) = shrink(&key, input, &mut ProofReader::new(&bytes))?;
    let finished = complete(Policy::SHRINK_N20, circuit)?;
    let key = Key {
        policy: Policy::SHRINK_N20,
        layout: finished.layout,
        program: finished.program_digest(),
    };
    assert_eq!(key.layout, Layout::SHRINK_N20);
    let proof = rvm::prove(&key, public, &finished.trace())?;
    rvm::verify(&key, public, &proof)?;
    fs::write(tmp.join("counter.n20"), proof)?;
    fs::write(tmp.join("counter.program"), encode(key.program))?;
    fs::write(
        tmp.join("counter.input"),
        [&[3][..], &public.program_vkey, &public.public_values_hash].concat(),
    )?;
    println!("Counter n22 and n20 regenerated in {:?}", now.elapsed());
    Ok(())
}

fn inputs(name: &str, base: &Path, tmp: &Path) -> Result<(Vec<u8>, PublicInputs, Vec<u8>)> {
    let prod = Path::new("crates/rvm/fixtures");
    Ok(match name {
        "production" => (
            fs::read(prod.join("shrink_n20.program"))?,
            read_public(&fs::read(prod.join("shrink_n20.statement"))?)?,
            fs::read(prod.join("shrink_n20.bin"))?,
        ),
        "counter" => (
            fs::read(tmp.join("counter.program"))?,
            read_public(&fs::read(tmp.join("counter.input"))?)?,
            fs::read(tmp.join("counter.n20"))?,
        ),
        "leanvm" => {
            let data = fs::read(base.join("leanvm.key"))?;
            let chain = fs::read_to_string(base.join("leanvm.json"))?;
            let programs = chain
                .split('"')
                .filter_map(|x| x.strip_prefix("0x"))
                .take(3)
                .map(|x| -> Result<Digest> {
                    if x.len() != 64 || !x.is_ascii() {
                        return Err("program length".into());
                    }
                    let mut raw = [0u8; 32];
                    for (i, b) in raw.iter_mut().enumerate() {
                        *b = u8::from_str_radix(&x[2 * i..2 * i + 2], 16)?;
                    }
                    decode(&raw).ok_or_else(|| "program".into())
                })
                .collect::<Result<Vec<_>>>()?;
            if programs.len() != 3 || data.len() != 104 {
                return Err("leanVM key".into());
            }
            let public = PublicInputs {
                zkvm_id: ZkVmId::LeanVm,
                program_vkey: chain_vkey(&programs[..2], data[40..72].try_into()?),
                public_values_hash: data[72..].try_into()?,
            };
            (
                encode(programs[2]).to_vec(),
                public,
                fs::read(base.join("leanvm.n20"))?,
            )
        }
        _ => return Err("unknown case".into()),
    })
}

fn main() -> Result<()> {
    let output = std::env::args_os().nth(2).map(std::path::PathBuf::from);
    let tmp = output.as_deref().unwrap_or(Path::new(".context/tmp"));
    fs::create_dir_all(tmp)?;
    println!(
        "prover workers {}",
        starkryoshka_transcript::prover_threads()
    );
    let name = std::env::args()
        .nth(1)
        .ok_or("production, leanvm, counter or prepare-counter")?;
    if name == "prepare-counter" {
        return counter(tmp);
    }
    let base = Path::new("crates/stage-b-core-pcs/fixtures");
    let (program, public, proof) = inputs(&name, base, tmp)?;
    let program = decode(program.as_slice().try_into()?).ok_or("program")?;
    let (outer, table) = rvm::fixed::materialize(program, public, &proof)?;
    assert_eq!(
        outer,
        read_public(&fs::read(base.join(format!("{name}.statement")))?)?
    );
    let core_path = tmp.join(format!("{name}.vmless"));
    let start = Instant::now();
    if !core_path.exists() || std::env::var_os("VMLESS_REBUILD").is_some() {
        let now = Instant::now();
        let core = prove_core(outer, &table)?;
        println!("core {} bytes in {:?}", core.len(), now.elapsed());
        fs::write(&core_path, core)?;
    }
    let core = fs::read(&core_path)?;
    let checked = CheckedCore::new(outer, &core)?;
    println!(
        "{name}.n19 verified {} bytes in {:?}",
        core.len(),
        start.elapsed()
    );
    let mut bad = core.clone();
    bad[PUBLIC] ^= 1;
    assert!(verify_core(outer, &bad).is_err());
    let now = Instant::now();
    let wrapped = checked.prove()?;
    println!(
        "stage B {} rows {} bytes in {:?}",
        layout::USED,
        wrapped.len(),
        now.elapsed()
    );
    verify(outer, &wrapped)?;
    println!(
        "{name}.bin verified {} bytes in {:?}",
        wrapped.len(),
        now.elapsed()
    );
    let mut wrong = outer;
    wrong.program_vkey[0] ^= 1;
    assert!(verify(wrong, &wrapped).is_err());
    wrong = outer;
    wrong.public_values_hash[0] ^= 1;
    assert!(verify(wrong, &wrapped).is_err());
    for i in [0, 32 + PUBLIC - 1, 32 + PUBLIC, wrapped.len() - 1] {
        let mut bad = wrapped.clone();
        bad[i] ^= 1;
        assert!(verify(outer, &bad).is_err());
    }
    let path = output
        .as_deref()
        .unwrap_or(Path::new("crates/stage-b-core-pcs/fixtures/vmless"));
    fs::create_dir_all(path)?;
    fs::write(path.join(format!("{name}.bin")), wrapped)?;
    println!("{name} accepted, mutations rejected");
    Ok(())
}
