//! Cross-language conformance fixtures for wrapper primitives and WHIR.

mod e2e;
mod gkr;
mod unified;
mod whir;
use starkryoshka_field::Fp;
use starkryoshka_merkle::{
    FRONTIER_DEPTH, ScratchNode, verify_frontier_root, verify_multi_proof,
    verify_multi_proof_to_frontier,
};
use starkryoshka_transcript::{Digest, Domain, Hasher, Keccak256Hasher as K, Transcript};
use starkryoshka_wrapper_core::WrapMode;
use std::{collections::BTreeMap, fs, path::Path};

type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
type Fixture = BTreeMap<String, String>;
const INDICES: [u64; 8] = [0, 1, 6, 7, 8, 513, 2049, 4095];

#[cfg(feature = "prover")]
fn encoded(bytes: &[u8]) -> String {
    format!("0x{}", hex::encode(bytes))
}

fn words(f: &Fixture, key: &str) -> Result<Vec<Digest>> {
    let value = f
        .get(key)
        .and_then(|s| s.strip_prefix("0x"))
        .ok_or("missing fixture")?;
    let bytes = hex::decode(value)?;
    let (words, tail) = bytes.as_chunks::<32>();
    if !tail.is_empty() {
        return Err("partial fixture word".into());
    }
    Ok(words.to_vec())
}

fn field_word(x: Fp) -> Digest {
    let mut word = [0; 32];
    word[8..].copy_from_slice(&x.to_be_bytes());
    word
}

fn fields() -> Result<Vec<Digest>> {
    let inputs = [
        Fp::ONE,
        Fp::TWO,
        Fp::MINUS_ONE,
        Fp::from_u128(u128::MAX),
        Fp::from_be_bytes_mod_order(&[0xab; 32]),
    ];
    let mut inverses = inputs;
    Fp::batch_inv_in_place(&mut inverses, &mut [Fp::ZERO; 5])?;
    let mut out = Vec::new();
    for (i, steps) in [0, 1, 32, 188, 189].into_iter().enumerate() {
        let a = inputs[i];
        let b = inputs[(i + 1) % inputs.len()];
        if a.inv() != Some(inverses[i]) {
            return Err("inverse mismatch".into());
        }
        out.extend(
            [
                a,
                b,
                a + b,
                a - b,
                a * b,
                -a,
                inverses[i],
                Fp::from_u64(u64::from(steps)),
                Fp::two_adic_root_of_unity(steps)?,
                Fp::coset_shift_after_squarings(steps),
            ]
            .map(field_word),
        );
    }
    Ok(out)
}

// ABI words in the same order as TranscriptVector in Phase1BParity.t.sol.
fn transcript(nonce: Option<u64>) -> Result<Vec<Digest>> {
    let base = [1; 32];
    let setup = [2; 32];
    let statement = [0; 65];
    let mut out = vec![Transcript::<K>::init(0, 0, base, setup, &statement)?.state()];
    for mode in [WrapMode::NonZk, WrapMode::Zk] {
        out.push(mode.param_digest::<K>(base)?);
        out.push(mode.init::<K>(0, 0, base, setup, &statement)?.state());
    }
    let mut t = WrapMode::Zk.init::<K>(0, 0, base, setup, &statement)?;
    t.absorb(b"msg", 0, b"phase1b")?;
    out.push(t.state());
    t.absorb_field(b"f", 1, Fp::MINUS_ONE)?;
    out.push(t.state());
    t.absorb_digest(b"root", 2, &setup)?;
    out.push(t.state());
    let mut round = 0_u32;
    loop {
        let first = K::hash(
            Domain::Challenge,
            &[&t.state(), b"field", &round.to_be_bytes(), &[0; 4], &[0; 4]],
        )?;
        if Fp::from_transcript_sample(&first).is_none() {
            out.push(field_word(Fp::from_u64(round.into())));
            out.push(first);
            break;
        }
        round = round.checked_add(1).ok_or("no retry vector")?;
    }
    let value = t.challenge_field(b"field", round)?;
    out.extend([t.state(), field_word(value)]);
    let nonce = match nonce {
        Some(n) => {
            t.verify_grinding(7, 8, n)?;
            n
        }
        #[cfg(feature = "prover")]
        None => t.grind(7, 8)?,
        #[cfg(not(feature = "prover"))]
        None => return Err("nonce required".into()),
    };
    out.extend([field_word(Fp::from_u64(nonce)), t.state()]);
    let mut indices = [0; 5];
    t.challenge_indices(b"idx", 7, 13, &mut indices)?;
    out.push(t.state());
    out.extend(indices.map(|i| field_word(Fp::from_u64(i))));
    Ok(out)
}

#[cfg(feature = "prover")]
fn generate() -> Result<Fixture> {
    use starkryoshka_merkle::MerkleTree;
    let data: Vec<_> = (0..4096_u64).map(u64::to_be_bytes).collect();
    let payloads: Vec<_> = data.iter().map(<[u8; 8]>::as_slice).collect();
    let tree = MerkleTree::<K>::from_leaf_payloads(7, &payloads)?;
    let t = transcript(None)?;
    let mut f = Fixture::new();
    f.insert("field".into(), encoded(fields()?.as_flattened()));
    f.insert("transcript".into(), encoded(t.as_flattened()));
    f.insert("root".into(), encoded(&tree.root()));
    f.insert(
        "full".into(),
        encoded(tree.open_multi(&INDICES)?.as_flattened()),
    );
    f.insert(
        "short".into(),
        encoded(
            tree.open_multi_to_frontier(&INDICES, FRONTIER_DEPTH)?
                .as_flattened(),
        ),
    );
    f.insert(
        "frontier".into(),
        encoded(&tree.frontier_bytes(FRONTIER_DEPTH)?),
    );
    Ok(f)
}

fn verify(f: &Fixture) -> Result<()> {
    let t = words(f, "transcript")?;
    let nonce = u64::from_be_bytes(t.get(12).ok_or("missing nonce")?[24..].try_into()?);
    if words(f, "field")? != fields()? || t != transcript(Some(nonce))? {
        return Err("field or transcript mismatch".into());
    }
    let [root]: [Digest; 1] = words(f, "root")?.try_into().map_err(|_| "invalid root")?;
    let nodes = words(f, "frontier")?;
    verify_frontier_root::<K>(7, FRONTIER_DEPTH, &nodes, &root)?;
    let data = INDICES.map(u64::to_be_bytes);
    let payloads = data.each_ref().map(<[u8; 8]>::as_slice);
    let mut scratch = [ScratchNode::default(); 8];
    verify_multi_proof::<K>(
        7,
        12,
        &root,
        &INDICES,
        &payloads,
        &words(f, "full")?,
        &mut scratch,
    )?;
    verify_multi_proof_to_frontier::<K, _>(
        7,
        12,
        FRONTIER_DEPTH,
        |i| nodes.get(usize::try_from(i).ok()?).copied(),
        &INDICES,
        &payloads,
        &words(f, "short")?,
        &mut scratch,
    )?;
    Ok(())
}

fn main() -> Result<()> {
    let path =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../../contracts/test/fixtures/phase1b.json");
    let args: Vec<_> = std::env::args().skip(1).collect();
    match args.first().map(String::as_str) {
        #[cfg(feature = "prover")]
        Some("bench-e2e") if args.len() == 2 => return e2e::bench(&args[1]),
        #[cfg(feature = "prover")]
        Some("emit-e2e") if args.len() == 3 => return e2e::emit(&args[1], &args[2]),
        Some("verify-e2e") if (2..=3).contains(&args.len()) => {
            return e2e::verify(&args[1], args.get(2).map(String::as_str));
        }
        #[cfg(feature = "prover")]
        Some("emit-unified") => return unified::emit(args.get(1).map(String::as_str)),
        Some("verify-unified") => return unified::verify_all(),
        #[cfg(feature = "prover")]
        Some("emit-gkr") => return gkr::emit(),
        Some("verify-gkr") => return gkr::verify_all(),
        #[cfg(feature = "prover")]
        Some("emit-whir") => return whir::emit(args.get(1).ok_or("missing profile")?),
        Some("verify-whir") => return whir::verify_all(),
        #[cfg(feature = "prover")]
        Some("emit-phase1b-vectors") => {
            let fixture = generate()?;
            verify(&fixture)?;
            let json = serde_json::to_string_pretty(&fixture)? + "\n";
            if args.get(1).is_some_and(|s| s == "--check") {
                if fs::read_to_string(path)? != json {
                    return Err("stale Phase 1B vectors".into());
                }
            } else if args.len() == 1 {
                fs::write(path, json)?;
            } else {
                return Err("expected --check".into());
            }
        }
        Some("verify-phase1b-vectors") => verify(&serde_json::from_slice(&fs::read(path)?)?)?,
        _ => return Err("use bench-e2e PROFILE, emit-e2e PROFILE CASE, verify-e2e PROFILE [CASE], emit-phase1b-vectors [--check], verify-phase1b-vectors, emit-whir PROFILE, verify-whir, emit-gkr, verify-gkr, emit-unified [PROFILE] or verify-unified".into()),
    }
    println!("Phase 1B vectors verified");
    Ok(())
}
