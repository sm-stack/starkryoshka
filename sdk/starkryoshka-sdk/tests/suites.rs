//! The application hash and public words stay fixed across proof suites.
#![cfg(feature = "prover")]

use starkryoshka_sdk::{
    Blueprint, BlueprintKey, CircuitBuilder, HashSuite, Inputs, Poseidon2Goldilocks,
    Poseidon2Rate4, Shake256_320,
};

fn round_trip<'a, H: HashSuite>(
    circuit: &'a Blueprint,
    witness: &Inputs,
    public: &[u64],
) -> Result<BlueprintKey<'a, H>, &'static str> {
    let direct = circuit.prove::<H>(witness, public).map_err(|_| "direct")?;
    circuit
        .verify(public, &direct)
        .map_err(|_| "direct verify")?;
    let key = circuit.preprocess::<H>().map_err(|_| "preprocess")?;
    let vk = key.vk();
    let indexed = key.prove_succinct(witness, public).map_err(|_| "indexed")?;
    vk.verify_succinct(public, &indexed)
        .map_err(|_| "indexed verify")?;
    let mut changed = public.to_vec();
    for i in 0..public.len() {
        changed[i] ^= 1;
        assert!(
            circuit.verify(&changed, &direct).is_err(),
            "direct word {i}"
        );
        assert!(
            vk.verify_succinct(&changed, &indexed).is_err(),
            "indexed word {i}"
        );
        changed[i] ^= 1;
    }
    Ok(key)
}

#[test]
fn same_keccak_circuit_across_suites() -> Result<(), &'static str> {
    let mut builder = CircuitBuilder::new();
    let word = builder.private_word64();
    let digest = builder.keccak256(&[word]);
    let expected = builder.public_digest();
    builder.assert_eq_digest(digest, expected);
    let circuit = builder.compile().map_err(|_| "compile")?;
    let witness = Inputs {
        words: vec![42],
        bits: vec![],
    };
    let block = starkryoshka_leanpcs::sponge_block(&42u64.to_le_bytes(), 1);
    let public: [u64; 4] = std::array::from_fn(|i| u64::from_le_bytes(block.as_chunks().0[i]));
    round_trip::<Poseidon2Goldilocks>(&circuit, &witness, &public)?;
    round_trip::<Poseidon2Rate4>(&circuit, &witness, &public)?;
    round_trip::<Shake256_320>(&circuit, &witness, &public)?;
    Ok(())
}

#[path = "../examples/common/mod.rs"]
mod common;
#[path = "../examples/common/signature.rs"]
mod signature;

#[test]
fn signed_frontier_transition() -> Result<(), &'static str> {
    use common::keccak;
    use starkryoshka_sdk::{KeccakMode::Keccak256, LeanSphincsParams, verify_lean_sphincs};
    use std::array::from_fn;

    let (mut public, mut words) = signature::sample()?;
    let mut c = CircuitBuilder::new();
    let key = from_fn(|_| c.public_word64());
    let msg = from_fn(|_| c.public_word64());
    let sig: Vec<_> = words.iter().map(|_| c.private_word64()).collect();
    verify_lean_sphincs(
        &mut c,
        LeanSphincsParams::STANDARD,
        key,
        msg,
        &sig,
        &signature::DIGITS,
    );

    let start = words.len();
    let a = c.private_word96();
    let b = c.private_word96();
    let choose = c.private_bit();
    let selected = c.select_word96(choose, b, a);
    let sum = c.checked_add96(selected, b);
    let count = c.public_word64();
    let limit = c.public_word96();
    c.assert_le96(sum, limit);
    let mut frontier = [c.private_digest(), c.const_digest([0; 32])];
    let before = c.merkle_frontier_root_bound(Keccak256, &frontier, count);
    let old = c.public_digest();
    c.assert_eq_digest(before, old);
    // Eighteen words cross the Keccak rate boundary. Commit the verified
    // key and message, selected amount, total and previous leaf together.
    let leaf = c.keccak256(
        &[
            &key[..],
            &msg,
            &selected.words(),
            &sum.words(),
            &frontier[0],
        ]
        .concat(),
    );
    let next = c.merkle_frontier_append(Keccak256, &mut frontier, count, leaf);
    let after = c.merkle_frontier_root_bound(Keccak256, &frontier, next);
    let new = c.public_digest();
    c.assert_eq_digest(after, new);
    let bp = c.compile().map_err(|_| "compile transition")?;

    let left = [9; 4];
    let a = [u64::MAX, 0];
    let b = [3, 0];
    let total = [2, 1];
    let leaf = keccak(&[&public[..], &a, &total, &left].concat());
    // Compute both tree commitments independently, without the frontier algorithm.
    let root = |right, count| {
        let parent = keccak(&[left, right].concat());
        let raw = keccak(&[parent, keccak(&[0; 8])].concat());
        keccak(&[
            u64::from_le_bytes(*b"front/v1"),
            raw[0],
            raw[1],
            raw[2],
            raw[3],
            count,
        ])
    };
    words.extend(a);
    words.extend(b);
    words.extend(left);
    public.push(1);
    public.extend(total);
    public.extend(root([0; 4], 1));
    public.extend(root(leaf, 2));
    let mut witness = Inputs {
        words,
        bits: vec![true],
    };
    check_transition::<Poseidon2Goldilocks>(&bp, &mut witness, &mut public, start)?;
    check_transition::<Poseidon2Rate4>(&bp, &mut witness, &mut public, start)
}

fn check_transition<H: HashSuite>(
    bp: &Blueprint,
    witness: &mut Inputs,
    public: &mut [u64],
    start: usize,
) -> Result<(), &'static str> {
    let index = round_trip::<H>(bp, witness, public)?;
    let reject = |w: &Inputs, p: &[u64]| {
        assert!(!bp.eval_native(w, p));
        assert!(bp.prove::<H>(w, p).is_err());
        assert!(index.prove_succinct(w, p).is_err());
    };
    // Signature, overflow of the high limb after carry, prior frontier.
    for (i, mask) in [(0, 1), (start + 1, u64::from(u32::MAX)), (start + 4, 1)] {
        witness.words[i] ^= mask;
        reject(witness, public);
        witness.words[i] ^= mask;
    }
    witness.bits[0] = false;
    reject(witness, public);
    witness.bits[0] = true;
    // Message, count, bound below the total, old root and new root.
    for i in [5, 10, 12, 13, 17] {
        public[i] ^= 1;
        reject(witness, public);
        public[i] ^= 1;
    }
    Ok(())
}
