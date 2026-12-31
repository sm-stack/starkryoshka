extern crate alloc;
extern crate std;
use super::*;
use crate::proof::{Result, RvmError, late::Prover};
use starkryoshka_gkr_keccak::{self as gkr, KeccakMode, Secret};
use starkryoshka_leanpcs::{Poseidon2, element_bytes};
use starkryoshka_transcript::poseidon2::encode;
fn measure<const LIGHT: bool>() -> Result<()> {
    let secret = Secret {
        secret: [42; 32],
        siblings: (0u8..32).map(|i| [i; 32]).collect(),
        path_bits: (0..32).map(|i| i % 3 == 0).collect(),
    };
    let s = gkr::GkrKeccakMembership::statement(KeccakMode::Keccak256, &secret)
        .ok_or(RvmError::Statement)?;
    let proof =
        gkr::prover::prove::<Poseidon2<LIGHT>>(&s, &secret).map_err(|_| RvmError::Relation)?;
    let mut bytes = s.root.to_vec();
    bytes.extend(s.nullifier);
    bytes.extend(encode(proof.root));
    bytes.extend(
        u32::try_from(proof.stream.len())
            .map_err(|_| RvmError::Encoding)?
            .to_le_bytes(),
    );
    bytes.extend(proof.stream.iter().flat_map(|&x| element_bytes(x)));
    bytes.extend(&proof.opening);
    if !LIGHT
        && std::env::var("RVM_WRITE_STATEMENT").as_deref() == Ok("1")
        && let Some(path) = std::env::var_os("GKR_KECCAK_CLIENT")
    {
        std::fs::write(path, &bytes).map_err(|_| RvmError::Encoding)?;
    }
    let exec = Execution::new(&s, &proof)?;
    std::println!(
        "{:?} checks {} cells {} wires {} bytes {}",
        exec.air(),
        exec.w.checks.len(),
        exec.w.cells.len(),
        exec.w.wires.len(),
        bytes.len()
    );
    let base = exec.base()?;
    std::println!("rows {}", base.rows);
    let expected = if LIGHT { (334_014, 112) } else { (306_810, 91) };
    assert_eq!((base.rows, exec.w.checks.len()), expected);
    assert!((262_145..=524_288).contains(&base.rows));
    #[cfg(feature = "test-vectors")]
    if !LIGHT {
        let pinned = fixture::execution()?.base()?;
        let registered = include_bytes!("../../../l1-verifier/fixtures/gkr_keccak.key");
        let (root, first) = crate::proof::late::fixed_commitment(&exec.air(), &pinned.columns[0])?;
        assert_eq!(encode(root), registered[..32]);
        assert_eq!(first.to_be_bytes(), registered[32..40]);
        assert_eq!(pinned.rows, base.rows);
        assert_eq!(
            pinned.columns[0], base.columns[0],
            "fixed table depends on fresh client randomness"
        );
    }
    Ok(())
}
#[test]
fn gkr_keccak_depth32() -> Result<()> {
    measure::<false>()?;
    measure::<true>()
}

#[test]
#[cfg(feature = "test-vectors")]
fn statement_and_framing() -> Result<()> {
    use crate::proof::late;
    use starkryoshka_adapter_common::PublicInputs;
    use starkryoshka_field::Fp;
    use starkryoshka_transcript::poseidon2::decode;
    let (s, proof) = fixture::client()?;
    let raw = include_bytes!("../../../l1-verifier/fixtures/gkr_keccak.key");
    let n25 = include_bytes!("../../../l1-verifier/fixtures/gkr_keccak.n25");
    let exec = Execution::new(&s, &proof)?;
    let key = exec.key((
        decode(raw[..32].try_into().map_err(|_| RvmError::Encoding)?).ok_or(RvmError::Encoding)?,
        Fp::from_be_bytes(raw[32..40].try_into().map_err(|_| RvmError::Encoding)?)
            .ok_or(RvmError::Encoding)?,
    ));
    let air = exec.air();
    let mut public = PublicInputs {
        zkvm_id: air.zkvm_id(),
        program_vkey: key.vk(&air)?,
        public_values_hash: public_hash(&s),
    };
    late::verify(&air, &key, public, n25)?;

    for (i, mut wrong) in [s; 4].into_iter().enumerate() {
        match i {
            0 => wrong.root[0] ^= 1,
            1 => wrong.nullifier[31] ^= 1,
            2 => wrong.depth -= 1,
            _ => wrong.mode = KeccakMode::Shake256_320,
        }
        public.public_values_hash = public_hash(&wrong);
        assert_ne!(public_hash(&s), public.public_values_hash);
        assert!(late::verify(&air, &key, public, n25).is_err());
        assert!(Execution::new(&wrong, &proof).is_err());
    }
    let mut bad = proof.clone();
    bad.stream.push(starkryoshka_leanpcs::E::ZERO);
    assert!(Execution::new(&s, &bad).is_err());
    let mut bad = proof;
    bad.opening.push(0);
    assert!(Execution::new(&s, &bad).is_err());
    Ok(())
}

#[test]
#[cfg(feature = "test-vectors")]
fn malformed_trace() -> Result<()> {
    reject_malformed(fixture::execution()?)
}

fn reject_malformed<T: crate::leanvm::build::Program>(
    mut exec: crate::leanvm::build::Binary<T>,
) -> Result<()> {
    use starkryoshka_leanpcs::witness::Input;
    assert!(exec.base()?.rows < crate::leanvm::build::HEIGHT);
    exec.w.paths[0].zeros = 1;
    assert!(matches!(exec.base(), Err(RvmError::Statement)));
    exec.w.paths[0].zeros = 0;
    let id = exec
        .w
        .cells
        .iter()
        .position(|c| c.input == Some(Input::Public))
        .ok_or(RvmError::Statement)?;
    exec.w.cells[id].input = Some(Input::Deferred);
    assert!(matches!(exec.base(), Err(RvmError::Statement)));
    exec.w.cells[id].input = Some(Input::Public);
    let extra = exec
        .w
        .cells
        .iter()
        .position(|c| c.input == Some(Input::Leaf))
        .ok_or(RvmError::Statement)?;
    exec.w.cells[extra].input = Some(Input::Public);
    assert!(matches!(exec.base(), Err(RvmError::Statement)));
    exec.w.cells[extra].input = Some(Input::Leaf);
    exec.w.queries.pop();
    assert!(matches!(exec.base(), Err(RvmError::Statement)));
    Ok(())
}

#[test]
#[cfg(feature = "test-vectors")]
#[cfg_attr(
    debug_assertions,
    ignore = "build both production late tables in release"
)]
fn committed_columns() -> Result<()> {
    use crate::{
        air::Native,
        leanvm::{CANON, NODE, PUBLIC, WIRE, WORK, build::prover::row, tests::relation},
    };
    use starkryoshka_field::{Ef, Fp};
    use starkryoshka_leanpcs::witness::Input;
    let exec = fixture::execution()?;
    let air = exec.air();
    let mut rel = relation(&exec)?;
    let base = exec.base()?;
    let one = exec.first(&base, &rel.point)?;
    let two = exec.second(&base, &rel.point, &one, &rel.bus)?;
    let read = |r| {
        [
            base.columns[0].as_ref(),
            base.columns[1].as_ref(),
            &one,
            &two,
        ]
        .map(|t| row(t, r))
    };
    let height = one.len() / 64;
    let find = |op: usize| {
        base.columns[0][op * height..][..base.rows]
            .iter()
            .position(|&v| v == Fp::ONE)
            .ok_or(RvmError::Statement)
    };
    // Mutate the transcript words, individual wiring bits and reduced
    // claims while holding both lookup commitments constant.
    let mut r = 0;
    for cell in exec.w.cells.iter().take_while(|c| c.carries.is_none()) {
        if matches!(
            cell.input,
            Some(Input::Public | Input::Scalar | Input::Claim | Input::Inverse)
        ) {
            let mut open = read(r);
            assert_eq!(air.evaluate(&mut Native, &open, &rel), Ef::ZERO);
            open[1][0] = Ef::ONE - open[1][0];
            assert_ne!(air.evaluate(&mut Native, &open, &rel), Ef::ZERO);
        }
        r += cell.width;
    }
    for (op, table, col) in [
        (CANON, 1, 0),
        (WORK, 1, 2),
        (NODE, 1, 24),
        (PUBLIC, 1, 2),
        (WIRE, 2, 15),
        (WIRE, 3, 3),
    ] {
        let mut open = read(find(op)?);
        assert_eq!(air.evaluate(&mut Native, &open, &rel), Ef::ZERO);
        open[table][col] += Ef::ONE;
        assert_ne!(air.evaluate(&mut Native, &open, &rel), Ef::ZERO);
    }
    for i in 0..4 {
        let open = read(find(PUBLIC)? + i);
        rel.public[5 + i] += Ef::ONE;
        assert_ne!(air.evaluate(&mut Native, &open, &rel), Ef::ZERO);
        rel.public[5 + i] -= Ef::ONE;
    }
    Ok(())
}

fn large_circuit(
    leaf_byte: u8,
) -> Result<(
    gkr::blueprint::Blueprint,
    gkr::blueprint::Inputs,
    std::vec::Vec<u64>,
)> {
    use gkr::{
        blueprint::Inputs,
        edsl::{CircuitBuilder, LeanSphincsParams, verify_lean_sphincs},
    };
    use starkryoshka_leanpcs::sponge_block;
    use std::vec;
    // The standard leanSPHINCS known-answer vector.
    let mut vector = include_str!("../../../gkr-keccak/src/edsl/lean_sphincs_160.hex")
        .lines()
        .map(|line| {
            line.as_bytes()
                .as_chunks::<2>()
                .0
                .iter()
                .map(|b| u8::from_str_radix(core::str::from_utf8(b).ok()?, 16).ok())
                .collect::<Option<std::vec::Vec<_>>>()
        });
    let mut public_bytes = vector.next().flatten().ok_or(RvmError::Statement)?;
    public_bytes.extend((0..40u8).map(|i| i.wrapping_mul(7).wrapping_add(3)));
    let mut sig = vector.next().flatten().ok_or(RvmError::Statement)?;
    sig.resize(sig.len().next_multiple_of(8), 0);
    let words = |b: &[u8]| {
        b.as_chunks::<8>()
            .0
            .iter()
            .copied()
            .map(u64::from_le_bytes)
            .collect::<std::vec::Vec<_>>()
    };
    let mut inputs = Inputs {
        words: words(&sig),
        bits: vec![],
    };
    let mut c = CircuitBuilder::new();
    let key = core::array::from_fn(|_| c.public_word64());
    let message = core::array::from_fn(|_| c.public_word64());
    let signature = inputs
        .words
        .iter()
        .map(|_| c.private_word64())
        .collect::<std::vec::Vec<_>>();
    verify_lean_sphincs(
        &mut c,
        LeanSphincsParams::STANDARD,
        key,
        message,
        &signature,
    );
    let mode = KeccakMode::Keccak256;
    let expected = c.public_digest();
    for _ in 0..7 {
        let leaf = c.private_digest();
        let siblings = core::array::from_fn::<_, 64, _>(|_| c.private_digest());
        let bits = core::array::from_fn::<_, 64, _>(|_| c.private_bit());
        inputs.words.extend([u64::from_le_bytes([leaf_byte; 8]); 4]);
        inputs.words.extend([0; 64 * 4]);
        inputs.bits.extend([false; 64]);
        let root = c.merkle_root(mode, leaf, &siblings, &bits);
        c.assert_eq_digest(root, expected);
    }
    let count = c.public_word64();
    let frontier = core::array::from_fn::<_, 64, _>(|_| c.private_digest());
    inputs.words.extend([0; 64 * 4]);
    let root = c.merkle_frontier_root(mode, &frontier, count);
    let claimed = c.public_digest();
    c.assert_eq_digest(root, claimed);
    let mut path = [0; 64];
    let mut empty = path;
    path[..32].fill(leaf_byte);
    for _ in 0..64 {
        let next = sponge_block(&path, 1);
        path[..32].copy_from_slice(&next[..32]);
        let next = sponge_block(&empty, 1);
        empty[..32].copy_from_slice(&next[..32]);
        empty[32..].copy_from_slice(&next[..32]);
    }
    public_bytes.extend(&path[..32]);
    public_bytes.extend(0u64.to_le_bytes());
    public_bytes.extend(&empty[..32]);
    let public = words(&public_bytes);
    let bp = c.compile().map_err(|_| RvmError::Statement)?;
    Ok((bp, inputs, public))
}

#[test]
#[cfg_attr(
    debug_assertions,
    ignore = "materialize two complete N25 programs in release"
)]
fn indexed_blueprint_n25() -> Result<()> {
    check_indexed::<false>()
}

#[test]
#[cfg_attr(
    debug_assertions,
    ignore = "materialize two complete N25 programs in release"
)]
fn indexed_blueprint_n25_rate4() -> Result<()> {
    check_indexed::<true>()
}

fn check_indexed<const LIGHT: bool>() -> Result<()> {
    let (bp, inputs, public) = large_circuit(0)?;
    let (_, other_inputs, other_public) = large_circuit(1)?;
    assert_ne!(inputs.words, other_inputs.words);
    assert_ne!(public, other_public);
    assert_eq!(
        (bp.permutations(), bp.batch_size(), bp.committed_n()),
        (2557, 4096, 20)
    );
    let key = bp
        .preprocess::<Poseidon2<LIGHT>>()
        .map_err(|_| RvmError::Statement)?;
    let mut proof = key
        .prove_succinct(&inputs, &public)
        .map_err(|_| RvmError::Relation)?;
    let exec = BlueprintExecution::<LIGHT>::new(key.vk(), &public, &proof)?;
    assert_eq!(exec.air().0, Poseidon2::<LIGHT>::PROFILE.into());
    assert_eq!(exec.pvh, blueprint_hash(&public));
    let mut wrong = public.clone();
    wrong[0] ^= 1;
    let wrong_hash = blueprint_hash(&wrong);
    assert_ne!(exec.pvh, wrong_hash);
    assert!(matches!(
        BlueprintExecution::<LIGHT>::new(key.vk(), &wrong, &proof),
        Err(RvmError::Relation)
    ));
    proof.proof.opening[0] ^= 1;
    assert!(matches!(
        BlueprintExecution::<LIGHT>::new(key.vk(), &public, &proof),
        Err(RvmError::Relation)
    ));
    let base = exec.base()?;
    std::println!(
        "index n={} rows={} equalities={}",
        key.vk().index_n(),
        base.rows,
        exec.equalities()
    );
    assert!(base.rows < crate::leanvm::build::HEIGHT);
    assert_eq!(key.vk().index_n(), 18);
    let expected = if LIGHT {
        (458_106, 110)
    } else {
        (410_331, 103)
    };
    assert_eq!((base.rows, exec.equalities()), expected);
    let other_proof = key
        .prove_succinct(&other_inputs, &other_public)
        .map_err(|_| RvmError::Relation)?;
    let other = BlueprintExecution::<LIGHT>::new(key.vk(), &other_public, &other_proof)?;
    assert_ne!(exec.pvh, other.pvh);
    let fresh = other.base()?;
    assert_eq!(base.rows, fresh.rows);
    assert_eq!(
        base.columns[0], fresh.columns[0],
        "fixed table depends on witness, public inputs or masks"
    );
    drop(fresh);
    #[cfg(feature = "test-vectors")]
    {
        use crate::{
            air::Native,
            leanvm::{build::prover::row, tests::relation},
        };
        let mut rel = relation(&exec)?;
        let one = exec.first(&base, &rel.point)?;
        let two = exec.second(&base, &rel.point, &one, &rel.bus)?;
        let height = crate::leanvm::build::HEIGHT;
        let mut rejected_hash = false;
        for r in 0..height {
            let open = [
                base.columns[0].as_ref(),
                base.columns[1].as_ref(),
                &one,
                &two,
            ]
            .map(|t| row(t, r));
            assert_eq!(
                exec.air().evaluate(&mut Native, &open, &rel),
                starkryoshka_field::Ef::ZERO,
                "row {r}"
            );
            if open[0][crate::leanvm::PUBLIC] == starkryoshka_field::Ef::ONE {
                let expected = rel.public;
                rel.public[5..].copy_from_slice(
                    &crate::proof::lanes(&wrong_hash).map(starkryoshka_field::Ef::from_base),
                );
                rejected_hash |=
                    exec.air().evaluate(&mut Native, &open, &rel) != starkryoshka_field::Ef::ZERO;
                rel.public = expected;
            }
        }
        assert!(rejected_hash);
    }
    Ok(())
}

#[test]
#[cfg_attr(debug_assertions, ignore = "materialize large N25 programs in release")]
fn large_indexed_blueprints_n25() -> Result<()> {
    check_index_sizes(&[13, 14])
}

// The B = 8192 factored layout alone, fast enough for CI.
#[test]
#[cfg_attr(
    debug_assertions,
    ignore = "materialize a large N25 program in release"
)]
fn large_indexed_blueprint_n25_log13() -> Result<()> {
    check_index_sizes(&[13])
}

#[test]
#[ignore = "materialize the two largest N25 programs in release"]
fn large_indexed_blueprints_n25_max() -> Result<()> {
    check_index_sizes(&[15, 16])
}

fn check_index_sizes(logs: &[usize]) -> Result<()> {
    for &log in logs {
        let mut c = gkr::edsl::CircuitBuilder::new();
        let seed = c.private_word64();
        // A full block exercises the extra output address. Chain enough
        // permutations to cross the previous physical slot boundary.
        let rounds = (1 << (log - 1)) - 1;
        let mut digest = c.keccak256(&[seed; 17]);
        for _ in 0..rounds {
            digest = c.keccak256(&digest);
        }
        let expected = c.public_digest();
        c.assert_eq_digest(digest, expected);
        let bp = c.compile().map_err(|_| RvmError::Statement)?;
        assert_eq!((bp.batch_size(), bp.committed_n()), (1 << log, log + 8));
        check_large_index::<false>(&bp, rounds)?;
        check_large_index::<true>(&bp, rounds)?;
    }
    Ok(())
}

fn check_large_index<const LIGHT: bool>(
    bp: &gkr::blueprint::Blueprint,
    rounds: usize,
) -> Result<()> {
    let key = bp
        .preprocess::<Poseidon2<LIGHT>>()
        .map_err(|_| RvmError::Statement)?;
    assert_eq!(key.vk().committed_n(), bp.committed_n());
    let materialize = |seed: u8| -> Result<_> {
        let inputs = gkr::blueprint::Inputs {
            words: std::vec![u64::from_le_bytes([seed; 8])],
            bits: std::vec![],
        };
        let mut digest = starkryoshka_leanpcs::sponge_block(&[seed; 136], 1);
        for _ in 0..rounds {
            digest = starkryoshka_leanpcs::sponge_block(&digest[..32], 1);
        }
        let public =
            core::array::from_fn::<_, 4, _>(|i| u64::from_le_bytes(digest.as_chunks().0[i]));
        assert!(bp.eval_native(&inputs, &public));
        let proof = key
            .prove_succinct(&inputs, &public)
            .map_err(|_| RvmError::Relation)?;
        let exec = BlueprintExecution::<LIGHT>::new(key.vk(), &public, &proof)?;
        let base = exec.base()?;
        std::println!(
            "batch={} light={LIGHT} index={} rows={} checks={}",
            bp.batch_size(),
            key.vk().index_n(),
            base.rows,
            exec.equalities()
        );
        assert!(base.rows < crate::leanvm::build::HEIGHT);
        // Keep the recorded equality checks within the documented budget.
        assert!(exec.equalities() <= 160, "{} checks", exec.equalities());
        let [fixed, _] = base.columns;
        Ok((base.rows, exec.equalities(), fixed))
    };
    let (rows, checks, fixed) = materialize(7)?;
    let (other_rows, other_checks, other_fixed) = materialize(42)?;
    assert_eq!((rows, checks), (other_rows, other_checks));
    assert!(fixed == other_fixed, "fixed columns changed across proofs");
    Ok(())
}

#[test]
fn blueprint_execution_adversarial() -> Result<()> {
    reject_blueprint_replay::<false>()?;
    reject_blueprint_replay::<true>()
}

fn reject_blueprint_replay<const LIGHT: bool>() -> Result<()> {
    use gkr::{BlueprintVk, blueprint::Inputs, edsl::CircuitBuilder};
    use starkryoshka_leanpcs::E;
    use starkryoshka_transcript::poseidon2::decode;

    // Equal operands give both programs the same valid witness and public digest,
    // while the two orders produce distinct wiring with no extra output lanes.
    let build = |reverse| {
        let mut c = CircuitBuilder::new();
        let x = c.private_word64();
        let y = c.const_word64(7);
        let words = if reverse { [y, x] } else { [x, y] };
        let digest = c.keccak256(&words);
        let expected = c.public_digest();
        c.assert_eq_digest(digest, expected);
        c.compile().map_err(|_| RvmError::Statement)
    };
    let a = build(false)?;
    let b = build(true)?;
    let inputs = Inputs {
        words: std::vec![7],
        bits: std::vec![],
    };
    let block = starkryoshka_leanpcs::sponge_block(&7u64.to_le_bytes().repeat(2), 1);
    let public = core::array::from_fn::<_, 4, _>(|i| u64::from_le_bytes(block.as_chunks().0[i]));
    assert!(a.eval_native(&inputs, &public) && b.eval_native(&inputs, &public));
    let key = a
        .preprocess::<Poseidon2<LIGHT>>()
        .map_err(|_| RvmError::Statement)?;
    let other = b
        .preprocess::<Poseidon2<LIGHT>>()
        .map_err(|_| RvmError::Statement)?
        .vk();
    let vk = key.vk();
    assert_eq!(a.batch_size(), b.batch_size());
    assert_eq!(vk.header(), other.header());
    assert_ne!(vk.commitment(), other.commitment());
    let proof = key
        .prove_succinct(&inputs, &public)
        .map_err(|_| RvmError::Relation)?;
    let reject = |key, words: &[u64], candidate: &gkr::SuccinctProof<Poseidon2<LIGHT>>| {
        assert!(matches!(
            BlueprintExecution::<LIGHT>::new(key, words, candidate),
            Err(RvmError::Relation)
        ));
    };
    let mut changed = public;
    changed[0] ^= 1;
    reject(vk, &changed, &proof);
    reject(other, &public, &proof);
    let rebuild = |program, root, count| {
        BlueprintVk::<Poseidon2<LIGHT>>::from_parts(
            program,
            root,
            a.batch_size(),
            0,
            count,
            vk.index_n(),
        )
        .map_err(|_| RvmError::Statement)
    };
    let program = a.verifying_key();
    let root = vk.index_root();
    let count = public.len();
    assert_eq!(rebuild(program, root, count)?.commitment(), vk.commitment());
    // Reconstruct both commitments with A's dimensions, including zero extra rows.
    assert_eq!(
        rebuild(b.verifying_key(), other.index_root(), count)?.commitment(),
        other.commitment()
    );
    let mut flipped = encode(root);
    flipped[7] ^= 1;
    reject(
        rebuild(program, decode(&flipped).ok_or(RvmError::Encoding)?, count)?,
        &public,
        &proof,
    );
    let mut altered = program;
    altered[0] ^= 1;
    reject(rebuild(altered, root, count)?, &public, &proof);
    reject(rebuild(program, root, count + 1)?, &public, &proof);

    for mutation in 0..6 {
        let mut bad = proof.clone();
        let body = &mut bad.proof;
        match mutation {
            0 => {
                body.stream.pop();
            }
            1 => body.stream.push(E::ZERO),
            2 => body.stream[0] += E::ONE,
            3 => {
                body.opening.pop();
            }
            4 => body.opening.push(0),
            _ => body.opening[0] ^= 1,
        }
        reject(vk, &public, &bad);
    }
    reject_malformed(BlueprintExecution::<LIGHT>::new(vk, &public, &proof)?)
}

#[cfg(feature = "test-vectors")]
mod binding;

#[test]
#[cfg(feature = "test-vectors")]
fn blueprint_execution_binding_completeness() -> Result<()> {
    binding::check::<false>(PublicHash::Poseidon2)?;
    binding::check::<true>(PublicHash::Poseidon2)
}

#[test]
#[cfg(feature = "test-vectors")]
fn blueprint_keccak_binding_completeness() -> Result<()> {
    binding::check::<false>(PublicHash::Keccak256)?;
    binding::check::<true>(PublicHash::Keccak256)
}

// Public words never leave a single padding byte, so cover it on the sponge.
#[test]
fn keccak_rows_exact() {
    use crate::leanvm::build::{Builder, hashes::keccak_rows};
    use starkryoshka_field::Fp;
    for len in [0, 1, 32, 134, 135, 136, 137, 270, 271, 272] {
        let mut b = Builder::new(1 << 16);
        b.zero = b.constant(0);
        let hash = b.keccak(std::vec![b.zero; len]);
        let expected = starkryoshka_leanvm_verifier::keccak_hash(&std::vec![0; len]).0;
        assert_eq!(
            hash.map(|p| p.value),
            expected.map(|x| Fp::from_u64(x.into()))
        );
        assert_eq!(b.finish().rows, 1 + keccak_rows(len), "{len} bytes");
    }
}

// Pin each public word to a private one, next to one unrelated permutation.
fn public_words(count: usize) -> Result<gkr::blueprint::Blueprint> {
    let mut c = gkr::edsl::CircuitBuilder::new();
    let secret = c.private_word64();
    let digest = c.keccak256(&[secret]);
    let expected = c.private_digest();
    c.assert_eq_digest(digest, expected);
    for _ in 0..count {
        let word = c.private_word64();
        let public = c.public_word64();
        c.assert_eq_word64(word, public);
    }
    c.compile().map_err(|_| RvmError::Statement)
}

#[test]
#[cfg_attr(debug_assertions, ignore = "materialize many N25 programs in release")]
fn blueprint_keccak_public_lengths() -> Result<()> {
    // 12 words leave the shortest padding, 13 fill a block, 30 span three.
    for count in [0, 1, 4, 12, 13, 14, 30] {
        check_public_length::<false>(count)?;
    }
    check_public_length::<true>(14)
}

fn check_public_length<const LIGHT: bool>(count: usize) -> Result<()> {
    let bp = public_words(count)?;
    let key = bp
        .preprocess::<Poseidon2<LIGHT>>()
        .map_err(|_| RvmError::Statement)?;
    let vk = key.vk();
    let prove = |seed: u64| -> Result<_> {
        let public: std::vec::Vec<u64> = (0..count as u64)
            .map(|i| seed.wrapping_mul(2 * i + 1).rotate_left(17))
            .collect();
        let block = starkryoshka_leanpcs::sponge_block(&seed.to_le_bytes(), 1);
        let mut words = std::vec![seed];
        words.extend(
            block[..32]
                .as_chunks()
                .0
                .iter()
                .map(|x| u64::from_le_bytes(*x)),
        );
        words.extend(&public);
        let inputs = gkr::blueprint::Inputs {
            words,
            bits: std::vec![],
        };
        let proof = key
            .prove_succinct(&inputs, &public)
            .map_err(|_| RvmError::Relation)?;
        Ok((public, proof))
    };
    let (public, mut proof) = prove(0x0123_4567_89ab_cdef)?;
    let exec = BlueprintExecution::<LIGHT>::new_keccak(vk, &public, &proof)?;
    assert_eq!(exec.pvh, blueprint_keccak_hash(&public));
    let mut input = BLUEPRINT_KECCAK_DOMAIN.to_vec();
    input.extend(public.iter().flat_map(|word| word.to_le_bytes()));
    assert_eq!(
        exec.pvh,
        starkryoshka_leanvm_verifier::keccak_hash(&input).0
    );
    // Compiling also checks the preflight against the materialized rows.
    let base = exec.base()?;
    assert_eq!(base.rows, exec.rows()?);

    let poseidon = BlueprintExecution::<LIGHT>::new(vk, &public, &proof)?;
    assert_eq!(poseidon.pvh, blueprint_hash(&public));
    assert_ne!(poseidon.pvh, exec.pvh);
    let blocks = (32 + 8 * count) / 136 + 1;
    let words = count + 1;
    let expected = 10 + 10_656 * blocks + 136 * (blocks - 1);
    let replaced = 12 + 3 * words.div_ceil(9) + (8 * words).div_ceil(12);
    let other = poseidon.base()?;
    assert_eq!(base.rows - other.rows, expected - replaced);
    std::println!(
        "{count} public words: {blocks} blocks, Keccak {expected} rows, Poseidon2 {replaced}, total {}",
        base.rows
    );
    assert_ne!(base.columns[0], other.columns[0]);
    if count == 14 && !LIGHT {
        // The fixed table alone separates the two program keys.
        let commit = |fixed| crate::proof::late::fixed_commitment(&exec.air(), fixed);
        let ours = exec.key(commit(&base.columns[0])?);
        let theirs = poseidon.key(commit(&other.columns[0])?);
        assert_eq!((ours.bytecode, ours.iv), (theirs.bytecode, theirs.iv));
        assert_ne!(ours.vk(&exec.air())?, theirs.vk(&poseidon.air())?);
    }
    drop(other);
    let (second, fresh) = prove(42)?;
    let fresh = BlueprintExecution::<LIGHT>::new_keccak(vk, &second, &fresh)?.base()?;
    assert!(
        base.columns[0] == fresh.columns[0],
        "fixed table depends on public words"
    );

    for i in 0..count {
        let mut changed = public.clone();
        changed[i] ^= 1 << (i % 64);
        assert_ne!(blueprint_keccak_hash(&changed), exec.pvh);
        assert!(matches!(
            BlueprintExecution::<LIGHT>::new_keccak(vk, &changed, &proof),
            Err(RvmError::Relation)
        ));
    }
    let mut longer = public.clone();
    longer.push(0);
    assert!(BlueprintExecution::<LIGHT>::new_keccak(vk, &longer, &proof).is_err());
    proof.proof.opening[0] ^= 1;
    assert!(BlueprintExecution::<LIGHT>::new_keccak(vk, &public, &proof).is_err());
    reject_malformed_public(exec, count)
}

fn reject_malformed_public<const LIGHT: bool>(
    mut exec: BlueprintExecution<LIGHT>,
    count: usize,
) -> Result<()> {
    use starkryoshka_leanpcs::witness::Input;
    let (from, to) = if count == 0 {
        (Input::Leaf, Input::Public)
    } else {
        (Input::Public, Input::Deferred)
    };
    let id = exec
        .w
        .cells
        .iter()
        .position(|c| c.input == Some(from))
        .ok_or(RvmError::Statement)?;
    exec.w.cells[id].input = Some(to);
    assert!(matches!(exec.base(), Err(RvmError::Statement)));
    Ok(())
}

#[test]
fn first_proof_sizes_are_distinct_programs() -> Result<()> {
    use super::{BlueprintSchedule as Size, RateProfile};
    use crate::proof::late::{Air, Key, N25, N26};
    use starkryoshka_field::Fp;
    assert_eq!(Size::default(), Size::N25);
    assert_eq!(GkrKeccakMembership::default().schedule(), N25);
    for (rows, size) in [
        (1, Some(Size::N25)),
        (524_288, Some(Size::N25)),
        (524_289, Some(Size::N26)),
        (1_048_576, Some(Size::N26)),
        (1_048_577, None),
    ] {
        assert_eq!(Size::for_rows(rows), size);
    }
    assert_eq!(Size::ALL.map(Size::name), ["n25", "n26"]);
    assert_eq!(Size::ALL.map(Size::schedule), [N25, N26]);
    let key = Key {
        bytecode: [Fp::ONE; 4],
        iv: [7; 32],
        fixed: ([Fp::TWO; 4], Fp::ZERO),
    };
    let mut seen = std::vec::Vec::new();
    for rate in [RateProfile::Rate16, RateProfile::Rate4] {
        for size in Size::ALL {
            let air = GkrKeccakMembership(rate, size);
            assert_eq!(air.zkvm_id(), GkrKeccakMembership::default().zkvm_id());
            seen.push((air.shape(), key.vk(&air)?));
        }
    }
    for (i, (shape, vk)) in seen.iter().enumerate() {
        assert!(seen[..i].iter().all(|(s, v)| s != shape && v != vk));
    }
    Ok(())
}

// N26 keeps the instruction stream of N25 and only adds padding. A warm
// compilation shares the registered table and still emits the same main.
#[test]
fn n26_and_registered_tables_match_n25() -> Result<()> {
    use super::BlueprintSchedule as Size;
    use starkryoshka_field::Fp;
    type Light = Poseidon2<true>;
    let bp = public_words(1)?;
    let key = bp.preprocess::<Light>().map_err(|_| RvmError::Statement)?;
    let vk = key.vk();
    let prove = |seed: u64| -> Result<_> {
        let block = starkryoshka_leanpcs::sponge_block(&seed.to_le_bytes(), 1);
        let mut words = std::vec![seed];
        let digest = block[..32].as_chunks().0.iter();
        words.extend(digest.map(|x| u64::from_le_bytes(*x)));
        words.push(seed ^ 1);
        let inputs = gkr::blueprint::Inputs {
            words,
            bits: std::vec![],
        };
        let public = [seed ^ 1];
        let proof = key
            .prove_succinct(&inputs, &public)
            .map_err(|_| RvmError::Relation)?;
        Ok((public, proof))
    };
    let (public, proof) = prove(5)?;
    let exec =
        |size, hash| BlueprintExecution::<true>::with_schedule(vk, &public, &proof, hash, size);
    let keccak = PublicHash::Keccak256;
    let auto = exec(None, keccak)?;
    assert_eq!(auto.schedule(), Size::N25);
    let (small, registered) = auto.base_with(None)?;
    let large = exec(Some(Size::N26), keccak)?;
    assert_eq!((large.schedule(), large.air().1), (Size::N26, Size::N26));
    assert_eq!(large.pvh, auto.pvh);
    let (big, big_registered) = large.base_with(None)?;
    assert_eq!(small.rows, big.rows);
    for (small, big) in small.columns.iter().zip(&big.columns) {
        assert_eq!(small.len(), 64 * Size::N25.height());
        assert_eq!(big.len(), 64 * Size::N26.height());
        let columns = small.chunks(Size::N25.height());
        for (a, b) in columns.zip(big.chunks(Size::N26.height())) {
            assert_eq!(a, &b[..a.len()]);
            assert!(b[a.len()..].iter().all(|&x| x == Fp::ZERO));
        }
    }
    drop(big);

    // Another proof of the same program takes over the registered table.
    let wiring = registered.wiring();
    assert!(wiring.is_some());
    assert_ne!(big_registered.wiring(), wiring);
    drop(big_registered);
    let (public, proof) = prove(9)?;
    let other = BlueprintExecution::<true>::with_schedule(vk, &public, &proof, keccak, None)?;
    let (warm, again) = other.base_with(Some(&registered))?;
    assert_eq!(again.wiring(), wiring);
    assert!(alloc::sync::Arc::ptr_eq(
        &warm.columns[0],
        &small.columns[0]
    ));
    let cold = other.base()?;
    assert!(cold.columns == warm.columns && cold.rows == warm.rows);
    drop((cold, warm));

    // A different program gets its own table, which the caller then rejects.
    let foreign = exec(None, PublicHash::Poseidon2)?;
    let (fresh, own) = foreign.base_with(Some(&registered))?;
    assert_ne!(own.wiring(), wiring);
    assert_ne!(fresh.columns[0], small.columns[0]);
    Ok(())
}
