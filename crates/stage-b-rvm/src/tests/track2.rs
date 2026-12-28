//! Case A pipeline. The inner proof and authoritative wiring commitment
//! are generated together by the ignored RVM production test.
use super::{
    Key, MAX_BYTES, PRODUCTION, Policy, PublicInputs, Result, ZkVmId, hex, prove, statement_bytes,
    verify,
};
use starkryoshka_field::Fp;
use starkryoshka_rvm::{
    self as rvm,
    circuit::Circuit,
    layout::{Layout, MAX_CELLS, PORTS},
    leanvm::CaseA,
    proof::late,
    recursion::{ProofReader, complete, late::bridge, shrink},
    registry,
};
use starkryoshka_transcript::poseidon2::{Digest, decode, encode};
use std::{
    path::{Path, PathBuf},
    time::Instant,
};

// Independent registration anchors. A proof and a matching replacement
// .key file must never change the statement this replay qualifies.
const CASE_A_VK: &str = "1959e63eca1e4db4d6eae324e25d0e1b36e69a98c8f0f53e2d21c857d93dd089";
const CASE_A_PVH: &str = "1f361583026c54ed31c33c355b5ad703fff5d50c6381a5bb0a2cd4b3cd807206";
const CASE_A_WIRING: &str = "c18d707aee581c8c84940914abd535b76a0695628f2880dfd68a0040480b982f";

fn fixture_dir() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("fixtures")
}

fn inputs(dir: &Path) -> Result<(late::Key, PublicInputs, Vec<u8>)> {
    let data = std::fs::read(dir.join("case_a.key"))?;
    let guest = include_bytes!("../../../leanvm-verifier/fixtures/guest.iv");
    let opening = include_bytes!("../../../leanvm-verifier/fixtures/case_a.opening");
    assert_eq!(data.len(), 104);
    let key = late::Key {
        iv: *guest,
        bytecode: decode(opening[..32].try_into()?).ok_or("bytecode")?,
        fixed: (
            decode(data[..32].try_into()?).ok_or("wiring")?,
            Fp::from_be_bytes(data[32..40].try_into()?).ok_or("first")?,
        ),
    };
    let public = PublicInputs {
        zkvm_id: ZkVmId::LeanVm,
        program_vkey: data[40..72].try_into()?,
        public_values_hash: data[72..].try_into()?,
    };
    assert_eq!(hex(&encode(key.fixed.0)), CASE_A_WIRING);
    assert_eq!(key.fixed.1, Fp::ONE);
    assert_eq!(hex(&public.program_vkey), CASE_A_VK);
    assert_eq!(hex(&public.public_values_hash), CASE_A_PVH);
    assert_eq!(key.vk(&CaseA)?, public.program_vkey);
    let bytes = std::fs::read(dir.join("case_a.n26"))?;
    late::verify(&CaseA, &key, public, &bytes)?;
    Ok((key, public, bytes))
}

fn machine(policy: Policy, circuit: Circuit) -> Result<(Key, rvm::circuit::Finished)> {
    let compiled = complete(policy, circuit)?;
    let key = Key {
        policy,
        layout: compiled.layout,
        program: compiled.program_digest(),
    };
    if policy == Policy::SHRINK_N20 {
        assert_eq!(key.layout, Layout::SHRINK_N20);
    }
    if policy == Policy::CORE_SHRINK_N19 {
        assert_eq!(key, Key::CORE_SHRINK);
    }
    Ok((key, compiled))
}

fn programs(chain: &[Digest; 3], public: PublicInputs, outer: PublicInputs) -> String {
    let [air, bridge, shrink] = chain.map(|d| hex(&encode(d)));
    let vk = hex(&public.program_vkey);
    let pvh = hex(&public.public_values_hash);
    let v = hex(&outer.program_vkey);
    format!(
        "{{\n  \"programs\": [\"0x{air}\", \"0x{bridge}\", \"0x{shrink}\"],\n  \"vk\": \"0x{vk}\",\n  \"pvh\": \"0x{pvh}\",\n  \"v\": \"0x{v}\"\n}}\n"
    )
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Mode {
    Replay,
    Qualify,
    Export,
    VmlessPrefix,
}

impl Mode {
    fn check_or_write(self, path: &Path, bytes: &[u8]) -> Result {
        if self == Self::Export {
            std::fs::write(path, bytes)?;
        } else {
            assert!(
                std::fs::read(path)? == bytes,
                "fixture drift at {}",
                path.display()
            );
        }
        Ok(())
    }
}

fn pipeline(dir: &Path, mode: Mode) -> Result {
    let (key, public, proof) = inputs(dir)?;
    let (mut statement, mut circuit) = bridge(&CaseA, &key, public, Some(&proof))?;
    let mut chain = [key.program(&CaseA)?; 3];
    let mut core = None;
    for (i, policy) in [
        Policy::ADAPTER_N24,
        Policy::SHRINK_N20,
        Policy::CORE_SHRINK_N19,
    ]
    .into_iter()
    .enumerate()
    {
        let start = Instant::now();
        if i == 0 {
            let layout = circuit.required_layout(policy.row_log());
            std::println!(
                "n24 bridge uses {} rows and {} memory cells",
                layout.used_rows(),
                PORTS * layout.memory
            );
            assert!(layout.is_valid() && layout.memory * PORTS <= MAX_CELLS);
        }
        let (layer, compiled) = machine(policy, circuit)?;
        let path = dir.join(format!("case_a.n{}", policy.row_log() + 6));
        let bytes = if mode == Mode::Replay {
            std::fs::read(&path)?
        } else {
            let proof = rvm::prove(&layer, statement, &compiled.trace())?;
            mode.check_or_write(&path, &proof)?;
            proof
        };
        rvm::verify(&layer, statement, &bytes)?;
        std::println!(
            "case_a.n{} verified {} bytes in {:?}",
            policy.row_log() + 6,
            bytes.len(),
            start.elapsed()
        );
        // VM-less proving branches here. Both regenerated proofs have
        // already been compared with the inputs of the next stage.
        if mode == Mode::VmlessPrefix && policy == Policy::SHRINK_N20 {
            return Ok(());
        }
        if i == 2 {
            core = Some(bytes);
            break;
        }
        chain[i + 1] = layer.program;
        (statement, circuit) = shrink(&layer, statement, &mut ProofReader::new(&bytes))?;
    }
    assert_eq!(
        registry::chain_vkey(&chain, &public.program_vkey),
        statement.program_vkey
    );
    assert_eq!(public.public_values_hash, statement.public_values_hash);
    let core = core.ok_or("missing core proof")?;
    let json = programs(&chain, public, statement);
    let proof_path = dir.join("case_a.bin");
    let params_path = dir.join("case_a.json");
    let statement_path = dir.join("case_a.statement");
    mode.check_or_write(&params_path, json.as_bytes())?;
    mode.check_or_write(&statement_path, &statement_bytes(statement))?;
    let stage = if mode == Mode::Replay {
        std::fs::read(&proof_path)?
    } else {
        let stage = prove(PRODUCTION, &Key::CORE_SHRINK, statement, &core)?;
        std::println!("Stage B n18 proof {} bytes", stage.bytes.len());
        assert!(stage.bytes.len() < MAX_BYTES);
        assert_eq!(verify(statement, &stage.bytes)?, stage.publics);
        mode.check_or_write(&proof_path, &stage.bytes)?;
        stage.bytes
    };
    assert!(stage.len() < 40_000);
    verify(statement, &stage)?;
    Ok(())
}

#[test]
#[ignore = "regenerate and compare only the Case A n24 and n20 proofs"]
fn vmless_case_a_recursion() -> Result {
    std::println!(
        "prover workers {}",
        starkryoshka_transcript::prover_threads()
    );
    pipeline(&fixture_dir(), Mode::VmlessPrefix)
}

#[test]
#[ignore = "generate the three recursion proofs and the final Stage B proof"]
fn production_case_a() -> Result {
    if let Some(dir) = std::env::var_os("TRACK2_OUTPUT") {
        pipeline(Path::new(&dir), Mode::Export)
    } else {
        pipeline(&fixture_dir(), Mode::Qualify)
    }
}

#[test]
#[cfg_attr(
    debug_assertions,
    ignore = "compile and replay all recursion circuits in release"
)]
fn case_a_chain_verifies() -> Result {
    pipeline(&fixture_dir(), Mode::Replay)
}
