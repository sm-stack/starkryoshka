//! Pinned upstream verifier input and committed values.
use starkryoshka_sp1_verifier::{PROGRAM, verify};
const PROOF: &[u8] = include_bytes!("../fixtures/shrink.words");
const DIGEST: [u8; 32] = [
    29, 118, 106, 43, 107, 230, 88, 165, 252, 65, 41, 199, 69, 251, 73, 133, 234, 18, 80, 239, 118,
    81, 210, 226, 100, 77, 149, 191, 175, 156, 122, 46,
];

#[test]
fn shrink() -> Result<(), starkryoshka_rvm::RvmError> {
    assert_eq!(verify(PROGRAM, PROOF)?, DIGEST);
    Ok(())
}

#[test]
fn rejects_wrong_guest_key() {
    let mut wrong = PROGRAM;
    wrong[0] ^= 1;
    assert_eq!(
        verify(wrong, PROOF),
        Err(starkryoshka_rvm::RvmError::Relation)
    );
}

#[test]
fn rejects_canonical_mutations_in_each_shard_region() {
    // Word offsets are independently derived from SP1's typed Witnessable
    // serialization in scripts/sp1-export/src/plan.rs (witness_offsets).
    for (region, word) in [
        ("committed public values", 32),
        ("main commitment", 187),
        ("opened values", 9_076),
        ("Basefold query", 60_364),
        ("Basefold work", 229_712),
        ("batch work", 229_713),
    ] {
        let mut proof = PROOF.to_vec();
        proof[4 * word] ^= 1;
        assert_eq!(
            verify(PROGRAM, &proof),
            Err(starkryoshka_rvm::RvmError::Relation),
            "{region}"
        );
    }
}

#[test]
fn tampering() {
    let mut proof = PROOF.to_vec();
    for i in [
        0,
        128,
        1024,
        4096,
        proof.len() / 3,
        proof.len() / 2,
        proof.len() - 4,
    ] {
        proof[i] ^= 1;
        assert!(verify(PROGRAM, &proof).is_err(), "byte {i}");
        proof[i] ^= 1;
    }
    proof[..4].fill(255);
    assert!(verify(PROGRAM, &proof).is_err());
    assert!(verify(PROGRAM, &PROOF[..PROOF.len() - 1]).is_err());
    assert!(verify(PROGRAM, &[PROOF, &[0]].concat()).is_err());
}
