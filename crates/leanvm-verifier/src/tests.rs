use crate::VerifierError;
use crate::field::K;
use crate::hash::Digest;
use crate::sponge::{OuterDigest, hash_leaf, hash_pair};
use crate::transcript::Transcript;
use std::collections::BTreeSet;
use std::vec::Vec;

fn transcript(proof: &[u8]) -> Transcript<'_> {
    Transcript::new(proof, Digest([0; 32]), Digest([0; 32]))
}

fn bytes(digest: OuterDigest) -> [u8; 32] {
    starkryoshka_transcript::poseidon2::encode(digest)
}

/// Every query set of trees of up to 8 leaves: the opening reads back, and a changed, short or long one fails.
#[test]
fn merkle_reads_the_opening_the_doc_gives() {
    let (row_words, leaf_words) = (2, 3);
    let leaf = |q: u64| [K(0), K(q + 1), K(7 * q + 3)];
    for height in 0..=3 {
        let n = 1u64 << height;
        let mut levels = Vec::from([(0..n).map(|q| hash_leaf(&leaf(q))).collect::<Vec<_>>()]);
        for level in 0..height {
            let up = levels[level]
                .chunks(2)
                .map(|pair| hash_pair(pair[0], pair[1]))
                .collect();
            levels.push(up);
        }
        for mask in 1u64..1 << n {
            let set: Vec<u64> = (0..n).filter(|q| mask >> q & 1 == 1).collect();
            let queries: Vec<u64> = set.iter().rev().chain(&set[..1]).copied().collect();
            // The tokens in the order they are read, then the proof that carries them last first.
            let mut tokens: Vec<Vec<u8>> = set
                .iter()
                .map(|&q| leaf(q)[1..].iter().flat_map(|word| word.to_bytes()).collect())
                .collect();
            let mut known: BTreeSet<u64> = set.iter().copied().collect();
            for level in &levels[..height] {
                let missing: BTreeSet<u64> = known.iter().map(|i| i ^ 1).filter(|i| !known.contains(i)).collect();
                tokens.extend(missing.iter().map(|&i| bytes(level[i as usize]).to_vec()));
                known = known.iter().map(|i| i >> 1).collect();
            }
            let proof: Vec<u8> = tokens.into_iter().rev().flatten().collect();
            let open = |proof: &[u8]| {
                let mut transcript = transcript(proof);
                let rows = transcript.merkle(levels[height][0], height, &queries, row_words, leaf_words)?;
                transcript.finish()?;
                Ok::<_, VerifierError>(rows)
            };
            let rows = open(&proof).expect("an honest opening");
            assert_eq!(rows, queries.iter().map(|&q| leaf(q).to_vec()).collect::<Vec<_>>());
            for at in 0..proof.len() {
                let mut bad = proof.clone();
                bad[at] ^= 1;
                assert!(matches!(
                    open(&bad),
                    Err(VerifierError::MerkleRootMismatch | VerifierError::DigestEncoding)
                ));
            }
            assert_eq!(open(&proof[1..]), Err(VerifierError::ProofExhausted));
            assert_eq!(open(&[&[0], &proof[..]].concat()), Err(VerifierError::ProofNotConsumed));
        }
    }
}

/// A leaf with a nonzero word where the opening puts a zero does not open.
#[test]
fn merkle_rejects_a_leaf_with_a_nonzero_left_out_word() {
    let leaf = |q: u64, head: u64| [K(head), K(q + 1), K(7 * q + 3)];
    let leaves = [0, 1].map(|q| hash_leaf(&leaf(q, u64::from(q == 1))));
    let root = hash_pair(leaves[0], leaves[1]);
    let open = |q: u64| {
        let mut proof = bytes(leaves[(q ^ 1) as usize]).to_vec();
        proof.extend(leaf(q, 0)[1..].iter().flat_map(|word| word.to_bytes()));
        transcript(&proof).merkle(root, 1, &[q], 2, 3).map(drop)
    };
    assert_eq!(open(0), Ok(()));
    assert_eq!(open(1), Err(VerifierError::MerkleRootMismatch));
}

/// The first version of the Case A patch hashed any pair with a noncanonical digest to `[0xff; 32]`, which is
/// noncanonical as well. With that root, one such sibling opened any row. Neither digest is accepted here.
#[test]
fn noncanonical_digests_are_rejected() {
    let bad = [0xff; 32];
    assert_eq!(transcript(&bad).next_digest(), Err(VerifierError::DigestEncoding));
    let mut proof = bad.to_vec();
    proof.extend(K(5).to_bytes());
    let root = hash_leaf(&[K(5)]);
    assert_eq!(
        transcript(&proof).merkle(root, 1, &[0], 1, 1),
        Err(VerifierError::DigestEncoding)
    );
}
