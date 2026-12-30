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
use std::{
    format, fs,
    path::{Path, PathBuf},
    time::Instant,
    vec::Vec,
};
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
    let exec = fixture::execution()?;
    chain(
        prove,
        "leanpcs",
        Artifacts::Full("LEANPCS_OUTPUT"),
        &exec.air(),
        exec.pvh,
        exec,
        rvm::leanpcs::Execution::key,
    )
}

#[test]
#[ignore = "prove all five stages from the pinned GKR-Keccak client"]
fn generate_gkr_keccak_chain() -> Result {
    gkr_keccak(true)
}

#[test]
#[cfg_attr(debug_assertions, ignore = "replay all stages in release")]
fn gkr_keccak_chain_verifies() -> Result {
    gkr_keccak(false)
}

fn gkr_keccak(prove: bool) -> Result {
    let exec = rvm::gkr_keccak::fixture::execution()?;
    chain(
        prove,
        "gkr_keccak",
        Artifacts::Full("GKR_KECCAK_OUTPUT"),
        &exec.air(),
        exec.pvh,
        exec,
        rvm::gkr_keccak::Execution::key,
    )
}

#[derive(Clone, Copy)]
enum Artifacts {
    // Compare every stage with its pin, or export to the requested directory.
    Full(&'static str),
    // Fresh client masks change every proof. Save only the verified outer fixture.
    Compact,
}

impl Artifacts {
    fn checker(&self, dir: &Path, prove: bool) -> impl Fn(&str, &[u8]) -> Result {
        let output = match self {
            Self::Full(name) => std::env::var_os(name).filter(|_| prove).map(PathBuf::from),
            Self::Compact => Some(dir.to_owned()),
        };
        move |name: &str, bytes: &[u8]| -> Result {
            if let Some(path) = &output {
                fs::write(path.join(name), bytes)?;
            } else {
                assert!(fs::read(dir.join(name))? == bytes, "fixture drift {name}");
            }
            std::println!("{name} {} bytes", bytes.len());
            Ok(())
        }
    }
}

fn read_commitment(path: &Path) -> Result<late::Commitment> {
    let raw = fs::read(path)?;
    let (digest, rest) = raw.split_first_chunk::<32>().ok_or("fixed")?;
    Ok((
        decode(digest).ok_or("fixed")?,
        Fp::from_be_bytes(rest.first_chunk().ok_or("head")?).ok_or("head")?,
    ))
}

fn chain<T: Prover + Sync>(
    prove: bool,
    route: &str,
    artifacts: Artifacts,
    air: &(impl Air + Sync),
    pvh: [u8; 32],
    exec: T,
    key_for: impl FnOnce(&T, late::Commitment) -> late::Key,
) -> Result {
    let start = Instant::now();
    let dir = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("fixtures");
    let check = artifacts.checker(&dir, prove);
    let last = core::cell::Cell::new(start);
    let stage = |name: &str, bytes: &[u8]| -> Result {
        let now = Instant::now();
        std::println!(
            "{name} phase {:?}, {} bytes",
            now - last.replace(now),
            bytes.len()
        );
        if matches!(artifacts, Artifacts::Full(_)) {
            check(name, bytes)?;
        }
        Ok(())
    };

    let prepared = if prove {
        let base = exec.base()?;
        let fixed = late::FixedCommitment::new(air, base.columns[0].clone())?;
        Some((base, fixed))
    } else {
        None
    };
    let commitment = if let Some((_, fixed)) = &prepared {
        fixed.commitment()
    } else {
        read_commitment(&dir.join(format!("{route}.key")))?
    };
    let key = key_for(&exec, commitment);
    let public = PublicInputs {
        zkvm_id: air.zkvm_id(),
        program_vkey: key.vk(air)?,
        public_values_hash: pvh,
    };
    assert_eq!(public.zkvm_id as u8, 3);
    let mut raw = encode(key.fixed.0).to_vec();
    raw.extend(key.fixed.1.to_be_bytes());
    raw.extend(public.program_vkey);
    raw.extend(public.public_values_hash);
    stage(&format!("{route}.key"), &raw)?;
    let (statement, bridge_key) = registered_bridge(air, &key, public)?;
    let n25 = if let Some((base, fixed)) = prepared {
        late::prove_prepared(air, &key, public, &exec, Some(&fixed), (base, None))?
    } else {
        fs::read(dir.join(format!("{route}.n25")))?
    };
    drop(exec);
    let (bound, circuit) = bridge(air, &key, public, Some(&n25))?;
    assert_eq!(statement, bound);
    stage(&format!("{route}.n25"), &n25)?;
    let mut wrong = public;
    wrong.public_values_hash[0] ^= 1;
    assert!(late::verify(air, &key, wrong, &n25).is_err());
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
        stage(name, &bytes)?;
        Ok(bytes)
    };
    let n22 = layer(&bridge_key, statement, circuit, &format!("{route}.n22"))?;
    let key20 = shrink_key(Policy::SHRINK_N20, &bridge_key)?;
    let (inner, circuit) = shrink(&bridge_key, statement, &mut ProofReader::new(&n22))?;
    let n20 = layer(&key20, inner, circuit, &format!("{route}.n20"))?;
    assert_eq!(
        shrink_key(Policy::CORE_SHRINK_N19, &key20)?,
        Key::CORE_SHRINK
    );
    let (outer, table) = rvm::fixed::materialize_proved(&key20, inner, &n20)?;
    let chain = [key.program(air)?, bridge_key.program, key20.program];
    assert_eq!(
        registry::chain_vkey(&chain, &public.program_vkey),
        outer.program_vkey
    );
    assert_eq!(outer.public_values_hash, public.public_values_hash);
    let n17 = if prove {
        let (core, checked) = vmless::prove_checked_core(outer, &table)?;
        stage(&format!("{route}.n19"), &core)?;
        checked.prove()?
    } else {
        vmless::verify_core(outer, &fs::read(dir.join(format!("{route}.n19")))?)?;
        fs::read(dir.join(format!("vmless/{route}.bin")))?
    };
    assert!(n17.len() <= 39_424);
    vmless::verify(outer, &n17)?;
    std::println!(
        "outer phase {:?}, chain {:?}",
        last.get().elapsed(),
        start.elapsed()
    );
    registration(route, chain, public, outer, &check)?;
    check(&format!("vmless/{route}.bin"), &n17)
}

fn registration(
    route: &str,
    chain: [Digest; 3],
    public: PublicInputs,
    outer: PublicInputs,
    check: impl Fn(&str, &[u8]) -> Result,
) -> Result {
    let mut raw = std::vec![outer.zkvm_id as u8];
    raw.extend(outer.program_vkey);
    raw.extend(outer.public_values_hash);
    check(&format!("{route}.statement"), &raw)?;
    let programs = chain
        .map(|d| format!("\"0x{}\"", hex::encode(encode(d))))
        .join(", ");
    let json = format!(
        "{{\n  \"programs\": [{programs}],\n  \"vk\": \"0x{}\",\n  \"pvh\": \"0x{}\",\n  \"v\": \"0x{}\"\n}}\n",
        hex::encode(public.program_vkey),
        hex::encode(public.public_values_hash),
        hex::encode(outer.program_vkey)
    );
    check(&format!("{route}.json"), json.as_bytes())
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

#[test]
#[ignore = "prove all five stages live from an SDK EDSL blueprint"]
fn generate_sdk_blueprint_chain() -> Result {
    use rvm::gkr_keccak::BlueprintExecution;
    use starkryoshka_sdk::{CircuitBuilder, Inputs, KeccakMode::Keccak256, Poseidon2Goldilocks};

    // Append a checked sum to a depth-two tree with one occupied leaf.
    let start = Instant::now();
    let mut c = CircuitBuilder::new();
    let a = c.private_word96();
    let b = c.private_word96();
    let sum = c.checked_add96(a, b);
    let limit = c.public_word96();
    c.assert_le96(sum, limit);
    let leaf = c.keccak256(&sum.words());
    let mut frontier = [c.private_digest(), c.const_digest([0; 32])];
    let count = c.public_word64();
    let old = c.merkle_frontier_root_bound(Keccak256, &frontier, count);
    let before = c.public_digest();
    c.assert_eq_digest(old, before);
    let next = c.merkle_frontier_append(Keccak256, &mut frontier, count, leaf);
    let new = c.merkle_frontier_root_bound(Keccak256, &frontier, next);
    let after = c.public_digest();
    c.assert_eq_digest(new, after);
    let bp = c.compile().map_err(|_| "blueprint layout")?;

    let hash = |words: &[u64]| {
        let input: Vec<_> = words.iter().flat_map(|w| w.to_le_bytes()).collect();
        let block = starkryoshka_leanpcs::sponge_block(&input, 1);
        core::array::from_fn::<_, 4, _>(|i| u64::from_le_bytes(block.as_chunks().0[i]))
    };
    let left = [7; 4];
    let empty = hash(&[0; 8]);
    let bound = |right, count| {
        let parent = hash(&[left, right].concat());
        let root = hash(&[parent, empty].concat());
        hash(&[
            u64::from_le_bytes(*b"front/v1"),
            root[0],
            root[1],
            root[2],
            root[3],
            count,
        ])
    };
    let inputs = Inputs {
        words: [[u64::MAX, 0, 3, 0], left].concat(),
        bits: std::vec![],
    };
    let mut public = std::vec![10, 1, 1];
    public.extend(bound([0; 4], 1));
    public.extend(bound(hash(&[2, 1]), 2));
    assert!(bp.eval_native(&inputs, &public));
    let key = bp.preprocess::<Poseidon2Goldilocks>()?;
    let proof = key
        .prove_succinct(&inputs, &public)
        .map_err(|_| "client proof")?;
    let exec = BlueprintExecution::<false>::new(key.vk(), &public, &proof)?;
    std::println!("SDK through verified execution {:?}", start.elapsed());
    chain(
        true,
        "sdk_blueprint",
        Artifacts::Compact,
        &exec.air(),
        exec.pvh,
        exec,
        BlueprintExecution::<false>::key,
    )
}
