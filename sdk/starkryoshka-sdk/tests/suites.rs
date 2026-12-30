//! The application hash and public words stay fixed across proof suites.
#![cfg(feature = "prover")]

use starkryoshka_sdk::{
    Blueprint, CircuitBuilder, HashSuite, Inputs, Poseidon2Goldilocks, Poseidon2Rate4, Shake256_320,
};

fn round_trip<H: HashSuite>(
    circuit: &Blueprint,
    witness: &Inputs,
    public: &[u64],
) -> Result<(), &'static str> {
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
    changed[0] ^= 1;
    assert!(circuit.verify(&changed, &direct).is_err());
    assert!(vk.verify_succinct(&changed, &indexed).is_err());
    Ok(())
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
    round_trip::<Shake256_320>(&circuit, &witness, &public)
}
