//! Depth-32 membership with a nullifier derived from the same secret.
use starkryoshka_sdk::{
    GkrKeccakMembership, Inputs, KeccakMode, Poseidon2Rate4, Secret, merkle_membership,
};

fn main() -> Result<(), &'static str> {
    let mode = KeccakMode::Keccak256;
    let witness = Secret {
        secret: [42; 32],
        siblings: (1..=32).map(|i| [i; 32]).collect(),
        path_bits: (0..32).map(|i| i % 3 == 0).collect(),
    };
    let statement = GkrKeccakMembership::statement(mode, &witness).ok_or("path")?;
    let circuit = merkle_membership(32, mode).map_err(|_| "compile")?;
    let words = |digest: [u8; 32]| {
        digest
            .as_chunks::<8>()
            .0
            .iter()
            .copied()
            .map(u64::from_le_bytes)
            .collect::<Vec<_>>()
    };
    let private = Inputs {
        words: std::iter::once(witness.secret)
            .chain(witness.siblings)
            .flat_map(words)
            .collect(),
        bits: witness.path_bits,
    };
    // Applications pin the expected root and reject previously used nullifiers.
    let public = [words(statement.root), words(statement.nullifier)].concat();
    // Preprocess once and pin this RVM-compatible key before accepting proofs.
    let key = circuit
        .preprocess::<Poseidon2Rate4>()
        .map_err(|_| "index")?;
    let vk = key.vk();
    let proof = key.prove_succinct(&private, &public).map_err(|_| "prove")?;
    vk.verify_succinct(&public, &proof).map_err(|_| "verify")?;
    println!("Verified depth-32 membership and nullifier");
    Ok(())
}
