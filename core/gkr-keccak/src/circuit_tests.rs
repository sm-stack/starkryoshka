use crate::{
    KeccakMode,
    blueprint::{Blueprint, Inputs},
    edsl::{self, CircuitBuilder},
    prover::{KeccakBatch, build_blueprint},
};
use alloc::{vec, vec::Vec};
use starkryoshka_leanpcs::{Duplex, HashSuite, Poseidon2Goldilocks, Poseidon2Rate4, Shake256_320};
use starkryoshka_leanvm_verifier::count::{self, Op};
use std::{println, time::Instant};

type Test = Result<(), &'static str>;
type Case = (Blueprint, Inputs, Vec<u64>);
fn hash(mode: KeccakMode, words: &[u64]) -> [u64; 4] {
    let mut state = [0; 25];
    state[..words.len()].copy_from_slice(words);
    state[words.len()] = u64::from(mode.suffix());
    state[16] ^= 1 << 63;
    tiny_keccak::keccakf(&mut state);
    core::array::from_fn(|i| state[i])
}
pub(super) fn example(
    spend: bool,
    depth: usize,
    mode: KeccakMode,
    amounts: [u64; 3],
) -> Result<Case, &'static str> {
    let [a, b, fee] = amounts;
    let mut inputs = Inputs::default();
    let mut public = Vec::new();
    let owner = [42; 4];

    let note = |key: u64, amount: u64, nonce: u64| {
        [
            &[u64::from_le_bytes(*b"note/v1_")][..],
            &[key; 4],
            &[amount],
            &[nonce; 4],
        ]
        .concat()
    };
    let (mut root, nf) = if spend {
        let mut leaf = note(42, 100, 32);
        inputs.words.extend(&leaf[1..]);
        let key = hash(
            mode,
            &[&[u64::from_le_bytes(*b"owner/v1")][..], &owner].concat(),
        );
        leaf[1..5].copy_from_slice(&key);
        (
            hash(mode, &leaf),
            hash(
                mode,
                &[
                    &[u64::from_le_bytes(*b"null/v1_")][..],
                    &owner,
                    &hash(mode, &leaf),
                ]
                .concat(),
            ),
        )
    } else {
        inputs.words.extend(owner);
        let tagged = |which| hash(mode, &[crate::words(crate::domain(which)), owner].concat());
        (tagged(false), tagged(true))
    };
    for i in 0..depth {
        let sibling = [i as u64 + 1; 4];
        let bit = i % 3 == 0;
        inputs.words.extend(sibling);
        inputs.bits.push(bit);
        root = hash(
            mode,
            &if bit {
                [sibling, root]
            } else {
                [root, sibling]
            }
            .concat(),
        );
    }
    public.extend(root);
    public.extend(nf);
    let bp = if spend {
        for output in [note(7, a, 8), note(9, b, 10)] {
            inputs.words.extend(&output[1..]);
            public.extend(hash(mode, &output));
        }
        public.push(fee);
        edsl::shielded_spend(depth, mode)
    } else {
        edsl::merkle_membership(depth, mode)
    }
    .map_err(|_| "compile")?;
    Ok((bp, inputs, public))
}
const MODE: KeccakMode = KeccakMode::Keccak256;
#[test]
fn applications() -> Test {
    for spend in [false, true] {
        for (depth, mode) in [(32, MODE), (0, KeccakMode::Shake256_320)] {
            let (bp, w, p) = example(spend, depth, mode, [60, 37, 3])?;
            assert!(bp.eval_native(&w, &p));
            let proof = bp.prove::<Poseidon2Rate4>(&w, &p).map_err(|_| "prove")?;
            bp.verify(&p, &proof).map_err(|_| "verify")?;
            let other = example(
                spend,
                depth,
                if mode == MODE {
                    KeccakMode::Shake256_320
                } else {
                    MODE
                },
                [60, 37, 3],
            )?
            .0;
            assert!(other.verify(&p, &proof).is_err());
            let mut wrong = w.clone();
            wrong.words[0] ^= 1;
            assert!(bp.prove::<Poseidon2Rate4>(&wrong, &p).is_err());
            if depth > 0 {
                wrong = w.clone();
                wrong.bits[3] ^= true;
                assert!(bp.prove::<Poseidon2Rate4>(&wrong, &p).is_err());
            }
            for i in (0..p.len()).step_by(4) {
                let mut bad = p.clone();
                bad[i] ^= 1;
                assert!(!bp.eval_native(&w, &bad));
                assert!(bp.verify(&bad, &proof).is_err());
            }
        }
    }
    // Recompute both commitments, so only the balance relation fails.
    for amounts in [[u64::MAX, 98, 3], [u64::MAX, 0, 101], [60, 36, 3]] {
        let (bp, w, p) = example(true, 32, MODE, amounts)?;
        assert!(!bp.eval_native(&w, &p));
        assert!(bp.prove::<Shake256_320>(&w, &p).is_err());
    }
    Ok(())
}
#[test]
fn carry_constraints_without_native_precheck() -> Test {
    let mut c = CircuitBuilder::new();
    let x = c.private_word64();
    let y = c.private_word64();
    let sum = c.checked_add64(x, y);
    let expected = c.public_word64();
    c.assert_eq_word64(sum, expected);
    let bp = c.compile().map_err(|_| "compile")?;
    for values in [
        [u64::MAX, 1, 0, u64::MAX - 1, u64::MAX],
        [1, 1, 0, 0, 1],
        [0, 0, 1, 1, 0],
    ] {
        let mut rows = vec![[0; 25]; 64];
        rows[0][..5].copy_from_slice(&values);
        rows[0][5] = values[2];
        let batch = KeccakBatch::trace(rows).ok_or("trace")?;
        assert!(build_blueprint::<Poseidon2Rate4>(&bp, &[values[2]], &batch, [3; 32]).is_err());
    }
    Ok(())
}
#[test]
fn construction_and_comparison() -> Test {
    assert!(Blueprint::compile(vec![edsl::Op::Hash(MODE, vec![0; 17])], 1).is_err());
    let mut c = CircuitBuilder::new();
    let x = c.private_word64();
    let y = c.public_word64();
    c.assert_le64(x, y);
    let bp = c.compile().map_err(|_| "compile")?;
    let w = Inputs {
        words: vec![1],
        bits: vec![],
    };
    assert!(!bp.eval_native(&w, &[0]));
    let proof = bp
        .prove::<Shake256_320>(&w, &[u64::MAX])
        .map_err(|_| "prove")?;
    bp.verify(&[u64::MAX], &proof).map_err(|_| "verify")?;
    let mut c = CircuitBuilder::new();
    c.keccak256(&[x]);
    assert!(c.compile().is_err());
    let mut c = CircuitBuilder::new();
    let x = c.private_word64();
    c.keccak256(&[x; 17]);
    assert!(c.compile().is_ok());
    let mut c = CircuitBuilder::new();
    for _ in 0..65537 {
        c.keccak256(&[]);
    }
    assert!(c.compile().is_err());
    Ok(())
}
fn measure<H: HashSuite>(spend: bool) -> Test {
    let (bp, w, p) = example(spend, 32, MODE, [60, 37, 3])?;
    let start = Instant::now();
    let batch = bp.batch(&w, &p).ok_or("native")?;
    let proof = build_blueprint::<H>(&bp, &p, &batch, [7; 32]).map_err(|_| "prove")?;
    let done = Instant::now();
    bp.verify(&p, &proof).map_err(|_| "verify")?;
    let elapsed = done.elapsed();
    count::enable();
    count::take();
    bp.verify(&p, &proof).map_err(|_| "count")?;
    let ops = count::take();
    let perms = ops[Op::Poseidon2Sponge as usize]
        + ops[Op::Poseidon2Leaf as usize]
        + ops[Op::Poseidon2Node as usize];
    println!(
        "BENCH spend={spend} rate={} threads={} prove={:?} verify={elapsed:?} bytes={} E={} perms={perms}",
        H::LOG_INV_RATE,
        rayon::current_num_threads(),
        done - start,
        H::Sponge::ROOT_BYTES + 24 * proof.stream.len() + proof.opening.len(),
        ops[Op::EMul as usize]
    );
    Ok(())
}
#[test]
#[ignore = "one process per case for global counters"]
fn circuit_benchmark() -> Test {
    let spend = std::env::var("APP").as_deref() == Ok("spend");
    match std::env::var("BENCH_SUITE").as_deref() {
        Ok("rate4") => measure::<Poseidon2Rate4>(spend),
        Ok("rate16") => measure::<Poseidon2Goldilocks>(spend),
        Ok("shake") => measure::<Shake256_320>(spend),
        _ => Err("suite"),
    }
}

#[test]
fn key_binding_and_full_block_padding() -> Test {
    // Swapping equality operands leaves the transposed constraints identical.
    // Only the transcript key distinguishes these descriptions.
    let build = |reverse: bool| {
        let mut c = CircuitBuilder::new();
        let input = c.private_word64();
        let full = c.shake256_320_trunc32(&[input; 16]);
        let digest = c.keccak256(&full);
        let public = c.public_digest();
        if reverse {
            c.assert_eq_digest(public, digest);
        } else {
            c.assert_eq_digest(digest, public);
        }
        c.compile().map_err(|_| "compile")
    };
    let a = build(false)?;
    let b = build(true)?;
    assert_eq!(a.verifying_key(), build(false)?.verifying_key());
    assert_ne!(a.verifying_key(), b.verifying_key());
    let w = Inputs {
        words: vec![99],
        bits: vec![],
    };
    let p = hash(MODE, &hash(KeccakMode::Shake256_320, &[99; 16]));
    assert!(b.eval_native(&w, &p));
    let proof = a
        .prove::<Poseidon2Goldilocks>(&w, &p)
        .map_err(|_| "prove")?;
    a.verify(&p, &proof).map_err(|_| "verify")?;
    assert!(b.verify(&p, &proof).is_err());
    Ok(())
}

#[test]
fn dynamic_layouts() -> Test {
    for log in 6..=crate::MAX_LOG_BATCH {
        let mut c = CircuitBuilder::new();
        for _ in 0..1 << log {
            c.keccak256(&[]);
        }
        let bp = c.compile().map_err(|_| "layout")?;
        assert_eq!(bp.batch_size(), 1 << log);
        assert_eq!(
            bp.committed_n(),
            [16, 17, 17, 18, 18, 19, 20, 21, 22, 23, 24][log - 6]
        );
        // Check every layout in debug. Run the largest proofs in release.
        if cfg!(debug_assertions) && log > crate::STANDARD_LOG_BATCH {
            continue;
        }
        let proof = bp
            .prove::<Poseidon2Rate4>(&Inputs::default(), &[])
            .map_err(|_| "prove")?;
        bp.verify(&[], &proof).map_err(|_| "verify")?;
        if log == crate::MAX_LOG_BATCH {
            // Exercise the high slot and exponent bits on the complete table.
            let key = bp.preprocess::<Poseidon2Rate4>().map_err(|_| "index")?;
            assert_eq!(key.vk().committed_n(), 24);
            let proof = key
                .prove_succinct(&Inputs::default(), &[])
                .map_err(|_| "indexed proof")?;
            key.vk()
                .verify_succinct(&[], &proof)
                .map_err(|_| "indexed verification")?;
        }
    }
    Ok(())
}
#[test]
fn extended_arithmetic_and_sponge() -> Test {
    let mut c = CircuitBuilder::new();
    let a = c.private_word96();
    let b = c.private_word96();
    let sum = c.checked_add96(a, b);
    let expected = c.public_word96();
    c.assert_eq_word96(sum, expected);
    c.assert_le96(a, sum);
    let h = c.shake256_320(&[a.words()[0]; 34]);
    for x in h {
        let y = c.public_word64();
        c.assert_eq_word64(x, y);
    }
    let bp = c.compile().map_err(|_| "compile")?;
    let mut w = Inputs {
        words: vec![u64::MAX, 2, 1, 0],
        bits: vec![],
    };
    let mut p = vec![0, 3];
    p.extend(
        starkryoshka_leanpcs::shake320(&[255; 272])
            .as_chunks()
            .0
            .iter()
            .copied()
            .map(u64::from_le_bytes),
    );
    assert!(bp.eval_native(&w, &p));
    let proof = bp.prove::<Poseidon2Rate4>(&w, &p).map_err(|_| "extended")?;
    bp.verify(&p, &proof).map_err(|_| "verify")?;
    w.words[1] = u64::from(u32::MAX);
    p[1] = 0;
    assert!(!bp.eval_native(&w, &p));
    w.words[1] = 1 << 32;
    assert!(!bp.eval_native(&w, &p));
    Ok(())
}

#[test]
fn frontier_binary_carry_and_close() -> Test {
    let mut c = CircuitBuilder::new();
    let mut f = core::array::from_fn::<_, 3, _>(|_| c.private_digest());
    let leaf = c.private_digest();
    let count = c.public_word64();
    let before = c.merkle_frontier_root(MODE, &f, count);
    let old = c.public_digest();
    c.assert_eq_digest(before, old);
    let next = c.merkle_frontier_append(MODE, &mut f, count, leaf);
    let after = c.merkle_frontier_root(MODE, &f, next);
    let expected = c.public_digest();
    c.assert_eq_digest(after, expected);
    let bp = c.compile().map_err(|_| "compile")?;
    let mut f = [[0; 4]; 3];
    let mut leaves = [[0; 4]; 8];
    let root = |leaves: [[u64; 4]; 8]| {
        let mut row = leaves.to_vec();
        while row.len() > 1 {
            row = row
                .as_chunks::<2>()
                .0
                .iter()
                .map(|pair| hash(MODE, pair.as_flattened()))
                .collect();
        }
        row[0]
    };
    for j in 0..8usize {
        let old = root(leaves);
        let mut node = [j as u64 + 1; 4];
        let inputs = Inputs {
            words: [f.as_flattened(), &node].concat(),
            bits: vec![],
        };
        leaves[j] = node;
        let public = [&[j as u64][..], &old, &root(leaves)].concat();
        assert_eq!(bp.eval_native(&inputs, &public), j < 7);
        if j == 7 {
            let mut c = CircuitBuilder::new();
            let frontier = core::array::from_fn::<_, 3, _>(|_| c.private_digest());
            let leaf = c.private_digest();
            let count = c.public_word64();
            let end = c.merkle_frontier_close(MODE, &frontier, count, leaf);
            let want = c.public_digest();
            c.assert_eq_digest(end, want);
            let bp = c.compile().map_err(|_| "close")?;
            assert!(bp.eval_native(&inputs, &[&[7][..], &root(leaves)].concat()));
            break;
        }
        let depth = j.trailing_ones() as usize;
        for &d in &f[..depth] {
            node = hash(MODE, &[d, node].concat());
        }
        f[depth] = node;
    }
    Ok(())
}
#[test]
fn unsigned_comparison_and_select() -> Test {
    let mut c = CircuitBuilder::new();
    let a = c.private_word96();
    let b = c.private_word96();
    let flag = c.private_bit();
    let selected = c.select_word96(flag, a, b);
    let expected = c.public_word96();
    c.assert_eq_word96(selected, expected);
    c.assert_le96(a, b);
    let bp = c.compile().map_err(|_| "compile")?;
    let cases = [
        [0, 0],
        [1, 0],
        [u64::MAX, 0],
        [0, 1],
        [u64::MAX, u64::from(u32::MAX)],
    ];
    for a in cases {
        for b in cases {
            for flag in [false, true] {
                let w = Inputs {
                    words: [a, b].concat(),
                    bits: vec![flag],
                };
                assert_eq!(
                    bp.eval_native(&w, if flag { &b } else { &a }),
                    (a[1], a[0]) <= (b[1], b[0])
                );
            }
        }
    }
    Ok(())
}

#[test]
fn selections_share_addition_row() -> Test {
    let mut c = CircuitBuilder::new();
    for _ in 0..63 {
        c.keccak256(&[]);
    }
    let a = c.private_word64();
    let b = c.private_word64();
    let sum = c.checked_add64(a, b);
    let t = c.private_bit();
    let u = c.private_bit();
    for _ in 0..4 {
        let x = c.select_word64(t, a, sum);
        let y = c.select_word64(u, b, sum);
        c.assert_eq_word64(x, sum);
        c.assert_eq_word64(y, b);
    }
    let bp = c.compile().map_err(|_| "compile")?;
    assert_eq!(bp.batch_size(), 64);
    let inputs = Inputs {
        words: vec![5, 8],
        bits: vec![true, false],
    };
    let batch = bp.batch(&inputs, &[]).ok_or("batch")?;
    let proof =
        build_blueprint::<Poseidon2Rate4>(&bp, &[], &batch, [41; 32]).map_err(|_| "prove")?;
    bp.verify(&[], &proof).map_err(|_| "verify")?;

    // Recompute the full trace after corrupting a delta under a false
    // selector. Only the placement equation can detect this change.
    let mut rows: Vec<_> = batch
        .table
        .iter()
        .map(|row| core::array::from_fn(|i| row[i]))
        .collect();
    rows[63][14] ^= 1;
    let mut bad = KeccakBatch::trace(rows).ok_or("trace")?;
    for (dst, src) in bad.table.iter_mut().zip(&batch.table) {
        dst[25] = src[25];
        dst[30..].copy_from_slice(&src[30..]);
    }
    assert!(build_blueprint::<Poseidon2Rate4>(&bp, &[], &bad, [41; 32]).is_err());
    Ok(())
}

#[test]
fn indexed_openings_are_bound_and_framed() -> Test {
    use starkryoshka_leanpcs::E;
    let (bp, w, public) = example(true, 8, KeccakMode::Keccak256, [60, 37, 3])?;
    let key = bp
        .preprocess::<Poseidon2Goldilocks>()
        .map_err(|_| "index")?;
    let vk = key.vk();
    let proof = key.prove_succinct(&w, &public).map_err(|_| "prove")?;
    vk.verify_succinct(&public, &proof).map_err(|_| "verify")?;
    let mut bad = public.clone();
    bad[0] ^= 1;
    assert!(vk.verify_succinct(&bad, &proof).is_err());
    assert_eq!(
        vk.verify_succinct(&public[1..], &proof),
        Err(starkryoshka_leanpcs::PcsError::PublicInputCount)
    );
    let other = crate::BlueprintVk::<Poseidon2Goldilocks>::from_parts(
        bp.verifying_key(),
        proof.proof.root,
        bp.batch_size(),
        0,
        public.len(),
        vk.index_n(),
    )
    .map_err(|_| "vk")?;
    assert_ne!(vk.commitment(), other.commitment());
    assert!(other.verify_succinct(&public, &proof).is_err());
    let mut malformed = proof.clone();
    for offset in [0, 24] {
        malformed.proof.opening[offset] ^= 1;
        assert!(vk.verify_succinct(&public, &malformed).is_err());
        malformed.proof.opening[offset] ^= 1;
    }
    malformed.proof.opening.push(0);
    assert!(vk.verify_succinct(&public, &malformed).is_err());
    let n = bp.variables();
    // Masked output, round transcripts, input transpose, then literal.
    let literal = 1 + 24 * (3 * (n + 3) + 5) + 2 * 6 + 25;
    let endpoint = literal + 1 + 3 * n + 32;
    let incidence = endpoint + 79;
    let address = incidence + 11 * vk.index_n() + 23;
    let slices = address + 8 * vk.index_n();
    for i in [
        literal,
        endpoint,
        endpoint + 78,
        incidence,
        address,
        slices,
        slices + 64,
        proof.proof.stream.len() - 1,
    ] {
        let mut bad = proof.clone();
        bad.proof.stream[i] += E::ONE;
        assert!(vk.verify_succinct(&public, &bad).is_err());
    }
    let mut bad = proof;
    bad.proof.stream.push(E::ZERO);
    assert_eq!(
        vk.verify_succinct(&public, &bad),
        Err(starkryoshka_leanpcs::PcsError::ProofNotConsumed)
    );
    Ok(())
}

// SHAKE320 digest of the proof under a fixed seed. A change here means
// that the prover sends different bytes.
fn seeded<H: HashSuite>(
    bp: &Blueprint,
    w: &Inputs,
    public: &[u64],
) -> Result<[u8; 40], &'static str> {
    let key = bp.preprocess::<H>().map_err(|_| "index")?;
    let proof = key.prove_seeded(w, public, [7; 32]).map_err(|_| "prove")?;
    key.vk()
        .verify_succinct(public, &proof)
        .map_err(|_| "verify")?;
    Ok(starkryoshka_leanpcs::shake320(&proof.to_bytes()))
}

#[test]
fn indexed_proofs_match_pinned_bytes() -> Test {
    let (bp, w, public) = example(true, 8, KeccakMode::Keccak256, [60, 37, 3])?;
    let spend = [
        seeded::<Poseidon2Rate4>(&bp, &w, &public)?,
        seeded::<Poseidon2Goldilocks>(&bp, &w, &public)?,
        seeded::<Shake256_320>(&bp, &w, &public)?,
    ];
    // A full output activates the partial instance prefix of the last round.
    let mut c = CircuitBuilder::new();
    let input = c.private_word64();
    let output = c.keccak_f1600([input; 25]);
    let public = c.public_word64();
    c.assert_eq_word64(output[24], public);
    let bp = c.compile().map_err(|_| "compile")?;
    let mut state = [3; 25];
    tiny_keccak::keccakf(&mut state);
    let w = Inputs {
        words: vec![3],
        bits: vec![],
    };
    let raw = seeded::<Poseidon2Rate4>(&bp, &w, &[state[24]])?;
    let pins = [
        [
            78, 2, 184, 82, 46, 163, 240, 0, 196, 146, 9, 92, 196, 17, 32, 82, 89, 189, 247, 199,
            150, 119, 245, 189, 56, 132, 93, 22, 233, 39, 159, 128, 220, 116, 140, 191, 49, 174,
            87, 60,
        ],
        [
            181, 102, 112, 171, 17, 182, 1, 82, 241, 20, 76, 8, 49, 144, 34, 53, 127, 42, 187, 139,
            89, 101, 224, 90, 211, 244, 223, 0, 33, 139, 17, 234, 126, 235, 138, 196, 152, 228, 25,
            104,
        ],
        [
            151, 211, 35, 216, 17, 215, 31, 228, 136, 101, 14, 169, 197, 83, 249, 15, 71, 212, 20,
            21, 250, 69, 57, 108, 32, 65, 85, 128, 149, 3, 138, 121, 250, 158, 59, 185, 67, 134,
            47, 207,
        ],
        [
            160, 206, 134, 4, 24, 120, 72, 135, 237, 122, 52, 149, 75, 65, 92, 85, 218, 172, 23,
            147, 4, 13, 178, 76, 141, 153, 195, 199, 94, 67, 164, 88, 29, 119, 248, 237, 63, 69,
            172, 242,
        ],
    ];
    assert_eq!([spend[0], spend[1], spend[2], raw], pins);
    Ok(())
}

#[test]
fn indexed_raw_output_reuses_only_public_table() -> Test {
    let mut c = CircuitBuilder::new();
    let input = c.private_word64();
    let output = c.keccak_f1600([input; 25]);
    let public = c.public_word64();
    c.assert_eq_word64(output[24], public);
    let bp = c.compile().map_err(|_| "compile")?;
    let key = bp
        .preprocess::<Poseidon2Goldilocks>()
        .map_err(|_| "index")?;
    let vk = key.vk();
    let trusted = crate::BlueprintVk::<Poseidon2Goldilocks>::from_parts(
        bp.verifying_key(),
        vk.index_root(),
        bp.batch_size(),
        1,
        1,
        vk.index_n(),
    )
    .map_err(|_| "key")?;
    assert_eq!(trusted.commitment(), vk.commitment());
    let run = |word| {
        let mut state = [word; 25];
        tiny_keccak::keccakf(&mut state);
        let public = [state[24]];
        let w = Inputs {
            words: vec![word],
            bits: vec![],
        };
        let proof = key.prove_succinct(&w, &public).map_err(|_| "prove")?;
        trusted
            .verify_succinct(&public, &proof)
            .map_err(|_| "verify")?;
        Ok::<_, &'static str>((public, proof))
    };
    let (public, mut first) = run(3)?;
    let (_, second) = run(9)?;
    assert_ne!(first.proof.root, second.proof.root);
    first.proof.opening[0] ^= 1;
    assert!(trusted.verify_succinct(&public, &first).is_err());
    first.proof.opening[0] ^= 1;
    first.proof.opening = second.proof.opening;
    assert!(trusted.verify_succinct(&public, &first).is_err());
    Ok(())
}

#[test]
fn frontier_commitment_authenticates_occupancy() -> Test {
    // Inserting a zero leaf leaves the raw root unchanged.
    let build = |bind| {
        let mut c = CircuitBuilder::new();
        let slots = [c.const_digest([0; 32]); 2];
        let count = c.public_word64();
        let root = if bind {
            c.merkle_frontier_root_bound(MODE, &slots, count)
        } else {
            c.merkle_frontier_root(MODE, &slots, count)
        };
        let expected = c.public_digest();
        c.assert_eq_digest(root, expected);
        c.compile().map_err(|_| "compile")
    };
    let w = Inputs::default();
    let empty = hash(MODE, &[0; 8]);
    let root = hash(MODE, &[empty, empty].concat());
    let raw = build(false)?;
    for count in [0, 1] {
        let public = [&[count][..], &root].concat();
        let proof = raw
            .prove::<Poseidon2Rate4>(&w, &public)
            .map_err(|_| "raw")?;
        raw.verify(&public, &proof).map_err(|_| "verify raw")?;
    }
    let bound = build(true)?;
    let tag = u64::from_le_bytes(*b"front/v1");
    let commit = |count| hash(MODE, &[&[tag][..], &root, &[count]].concat());
    let mut public = [&[0][..], &commit(0)].concat();
    let proof = bound
        .prove::<Poseidon2Rate4>(&w, &public)
        .map_err(|_| "bound")?;
    bound.verify(&public, &proof).map_err(|_| "verify bound")?;
    public[0] = 1;
    assert!(bound.verify(&public, &proof).is_err());
    assert!(bound.prove::<Poseidon2Rate4>(&w, &public).is_err());
    let forged = bound
        .batch(&w, &[&[1][..], &commit(1)].concat())
        .ok_or("trace")?;
    assert!(build_blueprint::<Poseidon2Rate4>(&bound, &public, &forged, [7; 32]).is_err());
    Ok(())
}

#[test]
#[cfg_attr(
    debug_assertions,
    ignore = "prove a factored B = 8192 indexed table in release"
)]
fn factored_mixed_kinds_at_8192() -> Test {
    let mut c = CircuitBuilder::new();
    // More than 4096 permutations force the factored B = 8192 layout.
    for _ in 0..4096 {
        c.keccak256(&[]);
    }
    let x = c.private_word64();
    let raw = c.keccak_f1600([x; 25]);
    let a = c.private_word64();
    let b = c.private_word64();
    let t = c.private_bit();
    let sum = c.checked_add64(a, b);
    let chosen = c.select_word64(t, a, sum);
    let bit = c.bit(sum, 5);
    let picked = c.select_word64(bit, b, chosen);
    let w = c.private_word96();
    let doubled = c.checked_add96(w, w);
    // An aligned and a swapped byte pair over a nonzero literal.
    let swapped = c.pack(
        &[(a, 0, 0, 8), (a, 8, 8, 8), (b, 8, 16, 8), (b, 0, 24, 8)],
        0xa5 << 32,
    );
    let digest = c.keccak256(&[a, b]);
    for word in [raw[24], picked, swapped] {
        let public = c.public_word64();
        c.assert_eq_word64(word, public);
    }
    let wide = c.public_word96();
    c.assert_eq_word96(doubled, wide);
    let expected = c.public_digest();
    c.assert_eq_digest(digest, expected);
    let bp = c.compile().map_err(|_| "compile")?;
    assert_eq!((bp.batch_size(), bp.committed_n()), (8192, 21));

    let inputs = Inputs {
        words: vec![3, 40, 8, u64::MAX, 5],
        bits: vec![true],
    };
    let mut state = [3; 25];
    tiny_keccak::keccakf(&mut state);
    let mut public = vec![state[24], 48, (0xa5 << 32) | 0x0800_0028, u64::MAX - 1, 11];
    public.extend(hash(MODE, &[40, 8]));
    assert!(bp.eval_native(&inputs, &public));
    let key = bp.preprocess::<Poseidon2Rate4>().map_err(|_| "index")?;
    // Word, Zero, Last, Shift, Public, Extract, Single, Byte, Literal,
    // Output, Pair and Swapped all occur in the factored index.
    let counts = key.kind_counts();
    assert!(counts.iter().all(|&n| n > 0), "missing kind {counts:?}");
    let vk = key.vk();
    assert_eq!(vk.committed_n(), bp.committed_n());
    let start = Instant::now();
    let proof = key
        .prove_seeded(&inputs, &public, [7; 32])
        .map_err(|_| "prove")?;
    println!("B=8192 indexed proof {:?}", start.elapsed());
    let digest = starkryoshka_leanpcs::shake320(&proof.to_bytes());
    assert_eq!(
        digest,
        [
            58, 166, 179, 156, 192, 33, 47, 126, 230, 35, 40, 209, 105, 220, 252, 29, 71, 87, 74,
            77, 4, 83, 200, 235, 212, 184, 173, 60, 45, 191, 63, 90, 51, 221, 241, 134, 49, 60,
            216, 136
        ]
    );
    vk.verify_succinct(&public, &proof).map_err(|_| "verify")?;
    let mut tampered = public;
    tampered[2] ^= 1 << 24;
    assert!(!bp.eval_native(&inputs, &tampered));
    assert!(vk.verify_succinct(&tampered, &proof).is_err());
    Ok(())
}
