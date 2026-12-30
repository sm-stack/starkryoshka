//! Keys and proofs cross a process boundary as bytes and still verify.
#![cfg(feature = "prover")]

use starkryoshka_sdk::{
    BlueprintVk, CircuitBuilder, HashSuite, Inputs, PcsError, Poseidon2Goldilocks, Poseidon2Rate4,
    SuccinctProof,
};

type Encoded = (Vec<u8>, Vec<u8>);

fn round_trip<H: HashSuite>() -> Result<Encoded, &'static str> {
    let mut c = CircuitBuilder::new();
    let value = c.private_word64();
    let limit = c.public_word64();
    c.assert_le64(value, limit);
    let circuit = c.compile().map_err(|_| "compile")?;
    let witness = Inputs {
        words: vec![7],
        bits: vec![],
    };
    let key = circuit.preprocess::<H>().map_err(|_| "preprocess")?;
    let proof = key.prove_succinct(&witness, &[10]).map_err(|_| "prove")?;

    let encoded = (key.vk().to_bytes(), proof.to_bytes());
    let vk = BlueprintVk::<H>::from_bytes(&encoded.0).map_err(|_| "key")?;
    let proof = SuccinctProof::<H>::from_bytes(&encoded.1).map_err(|_| "proof")?;
    assert_eq!(vk.commitment(), key.vk().commitment());
    assert_eq!(vk.to_bytes(), encoded.0);
    assert_eq!(proof.to_bytes(), encoded.1);
    vk.verify_succinct(&[10], &proof).map_err(|_| "verify")?;
    assert!(vk.verify_succinct(&[11], &proof).is_err());
    Ok(encoded)
}

fn rejects<T>(decode: fn(&[u8]) -> Result<T, PcsError>, bytes: &[u8], other_rate: &[u8]) {
    let error = |bytes: &[u8]| decode(bytes).err();
    assert_eq!(error(bytes), None);
    assert_eq!(error(other_rate), Some(PcsError::PcsInverseRate));
    for len in [0, 7, 15, 16, bytes.len() / 2, bytes.len() - 1] {
        assert_eq!(error(&bytes[..len]), Some(PcsError::LengthMismatch));
    }
    let mut bad = bytes.to_vec();
    bad.push(0);
    assert_eq!(error(&bad), Some(PcsError::LengthMismatch));
    bad.pop();
    // The last byte of the tag is its version.
    bad[7] += 1;
    assert_eq!(error(&bad), Some(PcsError::EncodingVersion));
}

#[test]
fn encoded_keys_and_proofs_verify_after_decoding() -> Result<(), &'static str> {
    let (vk, proof) = round_trip::<Poseidon2Goldilocks>()?;
    let (light_vk, light_proof) = round_trip::<Poseidon2Rate4>()?;
    rejects(
        BlueprintVk::<Poseidon2Goldilocks>::from_bytes,
        &vk,
        &light_vk,
    );
    rejects(BlueprintVk::<Poseidon2Rate4>::from_bytes, &light_vk, &vk);
    rejects(
        SuccinctProof::<Poseidon2Goldilocks>::from_bytes,
        &proof,
        &light_proof,
    );
    rejects(
        SuccinctProof::<Poseidon2Rate4>::from_bytes,
        &light_proof,
        &proof,
    );
    // A key is not a proof.
    let swapped = SuccinctProof::<Poseidon2Goldilocks>::from_bytes(&vk);
    assert_eq!(swapped.err(), Some(PcsError::EncodingVersion));

    // The index dimension is the last word. Keep it out of range.
    let mut bad = vk;
    let at = bad.len() - 8;
    bad[at] = 27;
    let decoded = BlueprintVk::<Poseidon2Goldilocks>::from_bytes(&bad);
    assert_eq!(decoded.err(), Some(PcsError::InvalidCircuitShape));
    Ok(())
}
