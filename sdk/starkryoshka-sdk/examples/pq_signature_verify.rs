//! Verify a standard leanSPHINCS signature and membership of the signing key.
//! The key, message, tree root and WOTS+C schedule are public.
mod common;
use common::{keccak, words};
use starkryoshka_sdk::{
    BlueprintVk, CircuitBuilder, Inputs, KeccakMode, LeanSphincsParams, Poseidon2Goldilocks,
    verify_lean_sphincs,
};
use std::array::from_fn;

type Suite = Poseidon2Goldilocks;

// leanVM 6a633f64 test vector (MIT OR Apache-2.0). The public schedule
// specializes this circuit. Never derive circuit constants from secrets.
const VECTOR: &str = include_str!("../../../core/gkr-keccak/src/edsl/lean_sphincs_160.hex");
const DIGITS: [u8; 120] = [
    5, 0, 6, 14, 6, 12, 14, 9, 10, 13, 8, 8, 10, 14, 15, 14, 6, 11, 6, 15, 2, 13, 9, 14, 5, 5, 9,
    13, 9, 13, 11, 15, 5, 11, 2, 14, 2, 10, 9, 8, 12, 11, 8, 13, 3, 14, 14, 1, 12, 13, 3, 11, 12,
    3, 12, 11, 14, 7, 10, 8, 7, 14, 15, 0, 5, 13, 8, 13, 13, 13, 15, 7, 10, 8, 6, 11, 2, 4, 4, 15,
    15, 15, 14, 14, 7, 4, 15, 10, 14, 1, 10, 13, 5, 13, 13, 3, 9, 13, 14, 7, 8, 3, 8, 12, 13, 8,
    12, 8, 10, 4, 5, 8, 8, 12, 7, 6, 7, 14, 7, 6,
];

fn decode(hex: &str) -> Result<Vec<u64>, &'static str> {
    let bytes = hex
        .as_bytes()
        .as_chunks::<2>()
        .0
        .iter()
        .map(|pair| {
            let text = std::str::from_utf8(pair).map_err(|_| "text")?;
            u8::from_str_radix(text, 16).map_err(|_| "hex")
        })
        .collect::<Result<Vec<_>, _>>()?;
    Ok(words(&bytes))
}

fn main() -> Result<(), &'static str> {
    let (pk, signature) = VECTOR.trim().split_once('\n').ok_or("vector")?;
    let mut public = decode(pk)?;
    let mut root = keccak(&public);
    let message: Vec<_> = (0..40u8)
        .map(|i| i.wrapping_mul(7).wrapping_add(3))
        .collect();
    public.extend(words(&message));
    let mut private = Inputs {
        words: decode(signature)?,
        bits: vec![false; 32],
    };

    let mut c = CircuitBuilder::new();
    let key = from_fn(|_| c.public_word64());
    let msg = from_fn(|_| c.public_word64());
    let sig: Vec<_> = private.words.iter().map(|_| c.private_word64()).collect();
    verify_lean_sphincs(&mut c, LeanSphincsParams::STANDARD, key, msg, &sig, &DIGITS);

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
