//! Prove or replay all five links, starting at the real masked client proof.
use crate::vmless;
use starkryoshka_adapter_common::PublicInputs;
use starkryoshka_field::Fp;
use starkryoshka_rvm::{
    self as rvm, Key, Policy,
    layout::{MAX_CELLS, PORTS},
    leanpcs::fixture,
    proof::late::{self, Air, Prover},
    recursion::{ProofReader, complete, late::bridge, shrink, shrink_key},
    registry,
};
use starkryoshka_transcript::poseidon2::{Digest, decode, encode};
use std::{format, fs, path::PathBuf, time::Instant, vec::Vec};
type Result<T = ()> = core::result::Result<T, std::boxed::Box<dyn std::error::Error>>;

#[test]
#[ignore = "prove all five stages from the pinned client proof"]
fn generate_leanpcs_chain() -> Result {
    pipeline(true)
}

#[test]
#[cfg_attr(
    debug_assertions,
    ignore = "replay the production recursive circuits in release"
)]
fn leanpcs_chain_verifies() -> Result {
    pipeline(false)
}

fn pipeline(prove: bool) -> Result {
    let start = Instant::now();
    let dir = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("fixtures");
    let output = std::env::var_os("LEANPCS_OUTPUT")
        .filter(|_| prove)
        .map(PathBuf::from);
    let check = |name: &str, bytes: &[u8]| -> Result {
        if let Some(path) = &output {
            fs::write(path.join(name), bytes)?;
        } else {
            assert!(fs::read(dir.join(name))? == bytes, "fixture drift {name}");
        }
        std::println!("{name} {} bytes at {:?}", bytes.len(), start.elapsed());
        Ok(())
    };
    let exec = fixture::execution()?;
    let air = exec.air();
    let prepared = if prove {
        let base = exec.base()?;
        let fixed = late::FixedCommitment::new(&air, base.columns[0].clone())?;
        Some((base, fixed))
    } else {
        None
    };
    let commitment = if let Some((_, fixed)) = &prepared {
        fixed.commitment()
    } else {
        let raw = fs::read(dir.join("leanpcs.key"))?;
        (
            decode(raw[..32].try_into()?).ok_or("fixed")?,
            Fp::from_be_bytes(raw[32..40].try_into()?).ok_or("head")?,
        )
    };
    let key = exec.key(commitment);
    let public = PublicInputs {
        zkvm_id: air.zkvm_id(),
        program_vkey: key.vk(&air)?,
        public_values_hash: exec.pvh,
    };
    assert_eq!(public.zkvm_id as u8, 3);
    let mut raw = encode(key.fixed.0).to_vec();
    raw.extend(key.fixed.1.to_be_bytes());
    raw.extend(public.program_vkey);
    raw.extend(public.public_values_hash);
    check("leanpcs.key", &raw)?;
    let (statement, bridge_key) = registered_bridge(&air, &key, public)?;
    let n25 = if let Some((base, fixed)) = prepared {
        late::prove_prepared(&air, &key, public, &exec, Some(&fixed), (base, None))?
    } else {
        fs::read(dir.join("leanpcs.n25"))?
    };
    drop(exec);
    let (bound, circuit) = bridge(&air, &key, public, Some(&n25))?;
    assert_eq!(statement, bound);
    check("leanpcs.n25", &n25)?;
    let mut wrong = public;
    wrong.public_values_hash[0] ^= 1;
    assert!(late::verify(&air, &key, wrong, &n25).is_err());
    let layer = |key: &Key, statement, circuit, name: &str| -> Result<Vec<u8>> {
        let compiled = complete(key.policy, circuit)?;
        assert_eq!(compiled.program_digest(), key.program);
        assert_eq!(compiled.layout, key.layout);
        let bytes = if prove {
            rvm::prove(key, statement, &compiled.trace())?
        } else {
            fs::read(dir.join(name))?
        };
        rvm::verify(key, statement, &bytes)?;
        check(name, &bytes)?;
        Ok(bytes)
    };
    let n22 = layer(&bridge_key, statement, circuit, "leanpcs.n22")?;
    let key20 = shrink_key(Policy::SHRINK_N20, &bridge_key)?;
    let (inner, circuit) = shrink(&bridge_key, statement, &mut ProofReader::new(&n22))?;
    let n20 = layer(&key20, inner, circuit, "leanpcs.n20")?;
    assert_eq!(
        shrink_key(Policy::CORE_SHRINK_N19, &key20)?,
        Key::CORE_SHRINK
    );
    let (outer, table) = rvm::fixed::materialize_proved(&key20, inner, &n20)?;
    let chain = [key.program(&air)?, bridge_key.program, key20.program];
    assert_eq!(
        registry::chain_vkey(&chain, &public.program_vkey),
        outer.program_vkey
    );
    assert_eq!(outer.public_values_hash, public.public_values_hash);
    registration(chain, public, outer, check)?;
    let n17 = if prove {
        let (core, checked) = vmless::prove_checked_core(outer, &table)?;
        check("leanpcs.n19", &core)?;
        checked.prove()?
    } else {
        vmless::verify_core(outer, &fs::read(dir.join("leanpcs.n19"))?)?;
        fs::read(dir.join("vmless/leanpcs.bin"))?
    };
    assert!(n17.len() <= 39_424);
    vmless::verify(outer, &n17)?;
    check("vmless/leanpcs.bin", &n17)
}

fn registration(
    chain: [Digest; 3],
    public: PublicInputs,
    outer: PublicInputs,
    check: impl Fn(&str, &[u8]) -> Result,
) -> Result {
    let mut raw = std::vec![outer.zkvm_id as u8];
    raw.extend(outer.program_vkey);
    raw.extend(outer.public_values_hash);
    check("leanpcs.statement", &raw)?;
    let programs = chain
        .map(|d| format!("\"0x{}\"", hex::encode(encode(d))))
        .join(", ");
    let json = format!(
        "{{\n  \"programs\": [{programs}],\n  \"vk\": \"0x{}\",\n  \"pvh\": \"0x{}\",\n  \"v\": \"0x{}\"\n}}\n",
        hex::encode(public.program_vkey),
        hex::encode(public.public_values_hash),
        hex::encode(outer.program_vkey)
    );
    check("leanpcs.json", json.as_bytes())
}

fn registered_bridge(
    air: &impl Air,
    key: &late::Key,
    public: PublicInputs,
) -> Result<(PublicInputs, Key)> {
    let (statement, blank) = bridge(air, key, public, None)?;
    let policy = Policy::BRIDGE_N22;
    let layout = blank.required_layout(policy.row_log());
    let dimensions = (layout.used_rows(), layout.memory * PORTS);
    std::println!("bridge rows/cells {dimensions:?}");
    assert_eq!(dimensions, (36_132, 21_584));
    assert!(layout.is_valid() && dimensions.1 <= MAX_CELLS);
    let bridge_key = Key {
        policy,
        layout,
        program: complete(policy, blank)?.program_digest(),
    };
    Ok((statement, bridge_key))
}
