//! Vectors from an independent Keccak-256, shared with `contracts/test/StarkryoshkaApp.t.sol`.
use starkryoshka_sdk::{BLUEPRINT_KECCAK_DOMAIN, blueprint_keccak_hash};
use std::fmt::Write;

#[test]
fn keccak_public_hash_vectors() -> std::fmt::Result {
    assert_eq!(BLUEPRINT_KECCAK_DOMAIN, b"starkryoshka/blueprint/keccak/v1");
    let sequence: Vec<u64> = (1..15).collect();
    let vectors: [(&[u64], &str); 4] = [
        (
            &[],
            "1005981599a0279bcdd202182baa69199056e2d7a11e6e76d8373b6b08fed98d",
        ),
        (
            &[1],
            "281c70149b4143ab7c9a4c2d02bc00fc3bcda65239abfac97a420ef2a9fab9e6",
        ),
        (
            &[0x0102_0304_0506_0708, u64::MAX, 0, 10],
            "10224957d1bf360af2290479e947b401f74ff0b8bbf53fb2abd6b9f5d705dff5",
        ),
        // 144 bytes with the domain, so this spans two blocks.
        (
            &sequence,
            "3ae322fdd9565a23d80d76a5c3a41f4445dd5afd763e17b0f526b78cf94e367d",
        ),
    ];
    for (words, expected) in vectors {
        let mut hash = String::new();
        for byte in blueprint_keccak_hash(words) {
            write!(hash, "{byte:02x}")?;
        }
        assert_eq!(hash, expected);
    }
    Ok(())
}
