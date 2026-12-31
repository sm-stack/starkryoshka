//! Host layout helpers of the device driver: the multiproof order shared by
//! binary and quaternary resident trees, and zero runs of an upload.
use crate::Result;
use starkryoshka_merkle::quaternary::node;
use starkryoshka_transcript::poseidon2::Digest;
use std::ops::Range;

/// Whether every word is zero. Scans in blocks the compiler can vectorize.
pub fn is_zero(words: &[u64]) -> bool {
    words
        .chunks(64)
        .all(|block| block.iter().fold(0, |any, &w| any | w) == 0)
}

/// Merge neighbouring pieces of equal kind into word ranges below `len`.
pub fn runs(zero: &[bool], piece: usize, len: usize) -> impl Iterator<Item = (Range<usize>, bool)> {
    let mut next = 0;
    zero.chunk_by(|a, b| a == b).map(move |run| {
        let start = next * piece;
        next += run.len();
        (start..len.min(next * piece), run[0])
    })
}

#[test]
fn zero_runs_cover_the_upload_once() {
    assert!(is_zero(&[]) && is_zero(&[0; 130]));
    for i in [0, 63, 64, 129] {
        let mut words = [0; 130];
        words[i] = 1 << 63;
        assert!(!is_zero(&words));
    }
    let all = |zero: &[bool], len| runs(zero, 4, len).collect::<Vec<_>>();
    assert_eq!(all(&[], 0), []);
    assert_eq!(all(&[true], 3), [(0..3, true)]);
    assert_eq!(
        all(&[false, false, true, false], 14),
        [(0..8, false), (8..12, true), (12..14, false)]
    );
}

pub fn offsets(mut leaves: u64, arity: u64, ids: &[u64]) -> Result<Vec<u64>> {
    if ids.is_empty() || ids[ids.len() - 1] >= leaves || ids.windows(2).any(|w| w[0] >= w[1]) {
        return Err("invalid opening indices".into());
    }
    let mut active = ids.to_vec();
    let mut base = 0;
    let mut out = Vec::new();
    while leaves > 1 {
        let mut parents = Vec::new();
        for group in active.chunk_by(|a, b| a / arity == b / arity) {
            let parent = group[0] / arity;
            parents.push(parent);
            for i in parent * arity..(parent + 1) * arity {
                if !group.contains(&i) {
                    out.push(base + i);
                }
            }
        }
        active = parents;
        base += leaves;
        leaves /= arity;
    }
    Ok(out)
}

#[test]
fn ordered_siblings_skip_known_children() {
    assert_eq!(
        offsets(16, 4, &[1, 2, 12]).unwrap(),
        [0, 3, 13, 14, 15, 17, 18]
    );
    assert_eq!(offsets(8, 2, &[0, 1, 5]).unwrap(), [4, 9, 11]);
    for ids in [&[1, 1][..], &[3, 2], &[0, 8], &[]] {
        assert!(offsets(8, 2, ids).is_err());
    }
}

/// Quaternary node `levels` above leaves that all are zero digests.
pub fn zero_node(levels: u32) -> Digest {
    (0..levels).fold(Digest::default(), |pad, _| node([pad; 4]))
}

#[test]
fn zero_nodes_pad_the_upper_half_of_a_tree() -> Result<()> {
    use starkryoshka_field::Fp;
    use starkryoshka_merkle::quaternary::Poseidon2Merkle4;
    let leaves = vec![[Fp::TWO; 4]; 1 << 9];
    let path = Poseidon2Merkle4::build_padded(leaves, 1 << 10)?.open(&[0])?;
    assert_eq!(path.len(), 15);
    assert_eq!(path[13..], [zero_node(4); 2]);
    assert_ne!(path[12], zero_node(4));
    // The padded half of every lower level is on no path of an active leaf.
    assert_eq!(offsets(1 << 10, 4, &[511])?.len(), 15);
    Ok(())
}
