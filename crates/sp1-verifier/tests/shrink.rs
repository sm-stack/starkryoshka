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
fn tampering() {
    let mut wrong = PROGRAM;
    wrong[0] ^= 1;
    assert!(verify(wrong, PROOF).is_err());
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
