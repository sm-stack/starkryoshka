//! leanVM pipeline. The inner proof and authoritative wiring commitment
//! are generated together by the ignored RVM production test.
use super::{PublicInputs, ZkVmId};
use starkryoshka_field::Fp;
use starkryoshka_rvm::{
    self as rvm, Key, Policy,
    circuit::Circuit,
    layout::{Layout, MAX_CELLS, PORTS},
    leanvm::LeanVm,
    proof::late,
    recursion::{ProofReader, complete, late::bridge, shrink, shrink_key},
    registry,
};
use starkryoshka_transcript::poseidon2::{decode, encode};
use std::{
    path::{Path, PathBuf},
    time::Instant,
    vec::Vec,
};

type Result<T = ()> = core::result::Result<T, Box<dyn std::error::Error>>;

// Independent registration anchors. A proof and a matching replacement
// .key file must never change the statement this replay qualifies.
const LEANVM_VK: &str = "82c1c2270d10ead689fe83d3537ac551e9a15b074882fd03b458ccba5cb2df96";
const LEANVM_PVH: &str = "1f361583026c54ed31c33c355b5ad703fff5d50c6381a5bb0a2cd4b3cd807206";
const LEANVM_WIRING: &str = "4ee995efce509b22d6e13d0d25ce90e3eed41457bc00bd392390c94933d24c2a";

pub(super) fn fixture_dir() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("fixtures")
}

pub(super) fn inputs(dir: &Path) -> Result<(late::Key, PublicInputs, Vec<u8>)> {
    let data = std::fs::read(dir.join("leanvm.key"))?;
    let guest = include_bytes!("../../../../adapters/leanvm-verifier/fixtures/guest.iv");
    let opening = include_bytes!("../../../../adapters/leanvm-verifier/fixtures/leanvm.opening");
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
    assert_eq!(hex::encode(encode(key.fixed.0)), LEANVM_WIRING);
    assert_eq!(key.fixed.1, Fp::ONE);
    assert_eq!(hex::encode(public.program_vkey), LEANVM_VK);
    assert_eq!(hex::encode(public.public_values_hash), LEANVM_PVH);
    assert_eq!(key.vk(&LeanVm)?, public.program_vkey);
    let bytes = std::fs::read(dir.join("leanvm.n25"))?;
    late::verify(&LeanVm, &key, public, &bytes)?;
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
    Ok((key, compiled))
}

fn pipeline(dir: &Path, regenerate: bool) -> Result {
    let (key, public, proof) = inputs(dir)?;
    let (mut statement, mut circuit) = bridge(&LeanVm, &key, public, Some(&proof))?;
    let mut chain = [key.program(&LeanVm)?; 3];

    for (i, policy) in [Policy::BRIDGE_N22, Policy::SHRINK_N20]
        .into_iter()
        .enumerate()
    {
        let start = Instant::now();
        if i == 0 {
            let layout = circuit.required_layout(policy.row_log());
            std::println!(
                "n22 bridge uses {} rows and {} memory cells",
                layout.used_rows(),
                PORTS * layout.memory
            );
            assert_eq!(
                (layout.used_rows(), layout.memory * PORTS),
                (36_132, 21_584)
            );
            assert!(layout.is_valid() && layout.memory * PORTS <= MAX_CELLS);
        }
        let (layer, compiled) = machine(policy, circuit)?;
        let path = dir.join(format!("leanvm.n{}", policy.row_log() + 6));
        let bytes = if regenerate {
            let proof = rvm::prove(&layer, statement, &compiled.trace())?;
            assert!(
                std::fs::read(&path)? == proof,
                "fixture drift at {}",
                path.display()
            );
            proof
        } else {
            std::fs::read(&path)?
        };
        rvm::verify(&layer, statement, &bytes)?;
        std::println!(
            "leanvm.n{} verified {} bytes in {:?}",
            policy.row_log() + 6,
            bytes.len(),
            start.elapsed()
        );
        chain[i + 1] = layer.program;
        if policy == Policy::SHRINK_N20 {
            assert_eq!(
                shrink_key(Policy::CORE_SHRINK_N19, &layer)?,
                Key::CORE_SHRINK
            );
            statement = rvm::recursion::outer_statement(&layer, statement);
            break;
        }
        (statement, circuit) = shrink(&layer, statement, &mut ProofReader::new(&bytes))?;
    }
    assert_eq!(
        registry::chain_vkey(&chain, &public.program_vkey),
        statement.program_vkey
    );
    assert_eq!(public.public_values_hash, statement.public_values_hash);
    let raw = std::fs::read(dir.join("leanvm.statement"))?;
    assert_eq!(raw.len(), 65);
    assert_eq!(raw[0], statement.zkvm_id as u8);
    assert_eq!(&raw[1..33], &statement.program_vkey);
    assert_eq!(&raw[33..], &statement.public_values_hash);
    Ok(())
}

#[test]
#[ignore = "regenerate and compare only the leanVM n22 and n20 proofs"]
fn vmless_leanvm_recursion() -> Result {
    std::println!(
        "prover workers {}",
        starkryoshka_transcript::prover_threads()
    );
    pipeline(&fixture_dir(), true)
}

#[test]
#[cfg_attr(
    debug_assertions,
    ignore = "compile and replay all recursion circuits in release"
)]
fn leanvm_chain_verifies() -> Result {
    pipeline(&fixture_dir(), false)
}
