//! Spend one synthetic 100-unit note into two commitments and a public fee.
mod common;
use common::{keccak, words};
use starkryoshka_sdk::{Inputs, KeccakMode, Poseidon2Rate4, shielded_spend};

fn note(owner: &[u64; 4], amount: u64, salt: &[u64; 4]) -> [u64; 4] {
    keccak(&[&words(b"note/v1_")[..], owner, &[amount], salt].concat())
}

fn main() -> Result<(), &'static str> {
    let circuit = shielded_spend(32, KeccakMode::Keccak256).map_err(|_| "compile")?;
    let secret = [42; 4];
    let owner = keccak(&[words(b"owner/v1"), secret.to_vec()].concat());
    let salt = [17; 4];
    let mut root = note(&owner, 100, &salt);
    let nullifier = keccak(&[&words(b"null/v1_")[..], &secret, &root].concat());
    let mut private = Inputs {
        words: [&secret[..], &[100], &salt].concat(),
        bits: vec![false; 32],
    };
    for level in 1..=32 {
        let sibling = [level; 4];
        private.words.extend(sibling);
        root = keccak(&[root, sibling].concat());
    }

    let mut public = [root, nullifier].concat();
    for (recipient, amount, nonce) in [([7; 4], 60, [8; 4]), ([9; 4], 37, [10; 4])] {
        private.words.extend(recipient);
        private.words.push(amount);
        private.words.extend(nonce);
        public.extend(note(&recipient, amount, &nonce));
    }
    public.push(3); // fee
    let proof = circuit
        .prove::<Poseidon2Rate4>(&private, &public)
        .map_err(|_| "prove")?;
    circuit.verify(&public, &proof).map_err(|_| "verify")?;
    // A ledger must also check the root and atomically mark the nullifier spent.
    println!("Verified 100 = 60 + 37 + 3");
    Ok(())
}
