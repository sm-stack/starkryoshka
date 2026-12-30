//! Verify a standard leanSPHINCS signature and membership of the signing key.
//! The key, message, tree root and WOTS+C schedule are public.
mod common;
use common::keccak;
use starkryoshka_sdk::{
    BlueprintVk, CircuitBuilder, Inputs, KeccakMode, LeanSphincsParams, Poseidon2Goldilocks,
    verify_lean_sphincs,
};
use std::array::from_fn;

type Suite = Poseidon2Goldilocks;

#[path = "common/signature.rs"]
mod signature;

fn main() -> Result<(), &'static str> {
    let (mut public, signature) = signature::sample()?;
    let mut root = keccak(&public[..5]);
    let mut private = Inputs {
        words: signature,
        bits: vec![false; 32],
    };

    let mut c = CircuitBuilder::new();
    let key = from_fn(|_| c.public_word64());
    let msg = from_fn(|_| c.public_word64());
    let sig: Vec<_> = private.words.iter().map(|_| c.private_word64()).collect();
    verify_lean_sphincs(
        &mut c,
        LeanSphincsParams::STANDARD,
        key,
        msg,
        &sig,
        &signature::DIGITS,
    );

    let leaf = c.keccak256(&key);
    let siblings: [_; 32] = from_fn(|i| {
        let sibling = [i as u64 + 1; 4];
        private.words.extend(sibling);
        root = keccak(&[root, sibling].concat());
        c.private_digest()
    });
    let path: [_; 32] = from_fn(|_| c.private_bit());
    let computed = c.merkle_root(KeccakMode::Keccak256, leaf, &siblings, &path);
    let expected = c.public_digest();
    c.assert_eq_digest(computed, expected);
    public.extend(root);
    let circuit = c.compile().map_err(|_| "compile")?;

    // Direct verification has the full circuit.
    let proof = circuit
        .prove::<Suite>(&private, &public)
        .map_err(|_| "prove")?;
    circuit.verify(&public, &proof).map_err(|_| "verify")?;

    // Preprocess once per circuit. A verifier retains the independently pinned VK.
    let proving_key = circuit.preprocess::<Suite>().map_err(|_| "index")?;
    let vk: BlueprintVk<Suite> = proving_key.vk();
    let indexed = proving_key
        .prove_succinct(&private, &public)
        .map_err(|_| "indexed proof")?;
    vk.verify_succinct(&public, &indexed)
        .map_err(|_| "indexed verification")?;
    println!("Verified signature and signing-key inclusion in direct and indexed modes");
    Ok(())
}
