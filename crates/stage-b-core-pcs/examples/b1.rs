//! Regenerate and check B1 proofs, starting at shrink n20.
//! Pass `--vmless` after the route name for the fixed verifier and folded terminal.
use starkryoshka_adapter_common::{PublicInputs, ZkVmId};
use starkryoshka_beep::recursive::PUBLIC;
use starkryoshka_rvm::{
    self as rvm, Key, Policy,
    example::{Counter, statement, trace},
    layout::Layout,
    recursion::{ProofReader, complete, shrink},
    registry::chain_vkey,
};
use starkryoshka_stage_b_core_pcs::{layout, prove, verify, verify_core};
use starkryoshka_transcript::poseidon2::{Digest, decode, encode};
use std::{fs, path::Path, time::Instant};

type ProofResult = std::result::Result<Vec<u8>, starkryoshka_stage_b_core_pcs::Error>;
type Wrap = fn(PublicInputs, &[u8]) -> ProofResult;
type Check =
    fn(PublicInputs, &[u8]) -> std::result::Result<(), starkryoshka_stage_b_core_pcs::Error>;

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
        policy: Policy::ADAPTER_N24,
        layout: Counter { row_log: 18 },
        program: Counter::PROGRAM,
    };
    let input = statement(5, 1 << 18);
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
    println!("Counter n24 and n20 regenerated in {:?}", now.elapsed());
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
        "case_a" => {
            let data = fs::read(base.join("case_a.key"))?;
            let chain = fs::read_to_string(base.join("case_a.json"))?;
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
                return Err("case A key".into());
            }
            let public = PublicInputs {
                zkvm_id: ZkVmId::LeanVm,
                program_vkey: chain_vkey(&programs[..2], data[40..72].try_into()?),
                public_values_hash: data[72..].try_into()?,
            };
            (
                encode(programs[2]).to_vec(),
                public,
                fs::read(base.join("case_a.n20"))?,
            )
        }
        _ => return Err("unknown case".into()),
    })
}

fn main() -> Result<()> {
    let tmp = Path::new(".context/tmp");
    fs::create_dir_all(tmp)?;
    let fixed = std::env::args().any(|arg| arg == "--vmless");
    let name = std::env::args()
        .nth(1)
        .ok_or("production, case_a, counter or prepare-counter")?;
    if name == "prepare-counter" {
        return counter(tmp);
    }
    let base = Path::new("crates/stage-b-rvm/fixtures");
    let (program, public, proof) = inputs(&name, base, tmp)?;
    let key = Key {
        policy: Policy::SHRINK_N20,
        layout: Layout::SHRINK_N20,
        program: decode(program.as_slice().try_into()?).ok_or("program")?,
    };
    if fixed {
        let (outer, table) = rvm::fixed::materialize(key.program, public, &proof)?;
        return wrap(&name, outer, tmp, base, true, || {
            starkryoshka_stage_b_core_pcs::vmless::prove_core(outer, &table)
        });
    }
    rvm::verify(&key, public, &proof)?;
    let now = Instant::now();
    let (outer, circuit) = shrink(&key, public, &mut ProofReader::new(&proof))?;
    let finished = complete(Policy::CORE_SHRINK_N19, circuit)?;
    assert_eq!(finished.program_digest(), Key::CORE_SHRINK.program);
    assert_eq!(finished.layout, Key::CORE_SHRINK.layout);
    println!("verified n20 and compiled {} {:?}", name, now.elapsed());
    wrap(&name, outer, tmp, base, false, || {
        starkryoshka_stage_b_core_pcs::prove_core(outer, &finished.trace())
    })
}

fn wrap(
    name: &str,
    outer: PublicInputs,
    tmp: &Path,
    base: &Path,
    fixed: bool,
    make: impl FnOnce() -> ProofResult,
) -> Result<()> {
    use starkryoshka_stage_b_core_pcs::vmless;
    let (verify_core, prove, verify): (Check, Wrap, Check) = if fixed {
        (vmless::verify_core, vmless::prove, vmless::verify)
    } else {
        (verify_core, prove, verify)
    };
    assert_eq!(
        outer,
        read_public(&fs::read(base.join(format!("{name}.statement")))?)?
    );
    let ext = if fixed { "vmless" } else { "b1" };
    let core_path = tmp.join(format!("{name}.{ext}"));
    if !core_path.exists() || std::env::var_os("B1_REBUILD").is_some() {
        let now = Instant::now();
        let core = make()?;
        println!("core {} bytes in {:?}", core.len(), now.elapsed());
        fs::write(&core_path, core)?;
    }
    let core = fs::read(&core_path)?;
    verify_core(outer, &core)?;
    let mut bad = core.clone();
    bad[PUBLIC] ^= 1;
    assert!(verify_core(outer, &bad).is_err());
    let now = Instant::now();
    let wrapped = prove(outer, &core)?;
    println!(
        "stage B {} rows {} bytes in {:?}",
        layout::USED,
        wrapped.len(),
        now.elapsed()
    );
    verify(outer, &wrapped)?;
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
    let path = Path::new("crates/stage-b-core-pcs/fixtures");
    let path = if fixed {
        path.join("vmless")
    } else {
        path.to_owned()
    };
    fs::create_dir_all(&path)?;
    fs::write(path.join(format!("{name}.bin")), wrapped)?;
    println!("{name} accepted, mutations rejected");
    Ok(())
}
