//! Export one real leanVM aggregate for `starkryoshka`: the proof, its claims, its public input and the guest's
//! stacked bytecode, each a file of the directory given as the first argument.

use lean_vm::*;

fn main() {
    let dir = std::path::PathBuf::from(std::env::args().nth(1).expect("an output directory"));
    setup(0);
    set_low_memory(true);
    let msg = [0x42u8; lean_xmss::MESSAGE_LEN];
    let xmss: Vec<_> = (0..4u8)
        .map(|k| {
            let sk = lean_xmss::LeanXmssExpandedSecretKey::pruned(&[k; lean_xmss::SECRET_KEY_LEN], 4).unwrap();
            (sk.public_key(), msg, lean_xmss::sign(&sk, &msg, u32::from(k) + 1))
        })
        .collect();
    let sk = [1u8; lean_sphincs::SECRET_KEY_LEN];
    let sp_msg = [7u8; lean_sphincs::MESSAGE_LEN];
    let sphincs = vec![(lean_sphincs::key_gen(&sk), sp_msg, lean_sphincs::sign(&sk, &sp_msg))];
    let blobs: Vec<lean_da::Blob> = vec![std::array::from_fn(|i| i as u128)];
    let matrix = lean_da::BlobMatrix::build(&blobs).unwrap();
    let (claims, proof) = aggregate(&[], xmss, sphincs, Some(&matrix), OutputClaims::All, 4).expect("a proof");
    assert!(proof.verify(&claims), "the proof verifies");
    let guest = aggregation::unified_guest();
    let write = |name: &str, bytes: &[u8]| {
        std::fs::write(dir.join(name), bytes).unwrap();
        println!("{name}: {} B", bytes.len());
    };
    write("proof.bin", &proof.to_bytes());
    write("claims.bin", &claims.to_bytes());
    write("iv.bin", &guest.bytecode().fiat_shamir_iv());
    let words: Vec<u8> = guest.stacked_bytecode().iter().flat_map(|w| w.to_le_bytes()).collect();
    write("bytecode.bin", &words);
}
