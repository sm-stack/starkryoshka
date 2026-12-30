//! Release `fib_mod` proof and statement.
use starkryoshka_zisk_verifier::{SIZE, verify};
const PROOF: &[u8; SIZE] = include_bytes!("../fixtures/poseidon2_leaf.bin");
const ROM: [u64; 4] = [
    7_446_428_795_450_488_681,
    14_079_471_120_546_152_230,
    10_336_116_091_114_721_665,
    560_677_452_129_968_275,
];

#[test]
fn release_leaf() {
    let mut outputs = [0; 64];
    outputs[0] = u32::from_le_bytes([100, 233, 2, 0]);
    assert_eq!(verify(&ROM, PROOF), Ok(outputs));
}

#[test]
fn binds_proof_and_program() {
    let mut rom = ROM;
    rom[3] ^= 1;
    assert!(verify(&rom, PROOF).is_err());
    let mut bad = PROOF.to_vec();
    for i in (0..75 * 8)
        .step_by(8)
        .chain((75 * 8..SIZE).step_by(1997))
        .chain((SIZE - 48..SIZE).step_by(8))
    {
        bad[i] ^= 1;
        assert!(verify(&ROM, &bad).is_err(), "byte {i}");
        bad[i] ^= 1;
    }
    assert!(verify(&ROM, &bad[..SIZE - 1]).is_err());
    bad.push(0);
    assert!(verify(&ROM, &bad).is_err());
}

#[cfg(feature = "prover")]
#[test]
fn trace() -> Result<(), Box<dyn std::error::Error>> {
    use starkryoshka_zisk_verifier::Execution;
    let witness = Execution::new(ROM, PROOF)?;
    assert_eq!(
        witness.counts(),
        [64, 4595, 18530, 6156, 1, 3882, 3882, 3882, 3882]
    );
    assert_eq!(
        witness.hash(),
        starkryoshka_zisk_verifier::outputs_hash(&verify(&ROM, PROOF)?)
    );
    Ok(())
}
