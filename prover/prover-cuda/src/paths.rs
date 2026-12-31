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

/// Node offsets of the multiproof for `ids`, which are strictly increasing and
/// below `active`. The leaves from there on are padding. A padded tree leaves
/// most nodes above them unwritten, so their paths cannot be read.
pub fn offsets(mut leaves: u64, active: u64, arity: u64, ids: &[u64]) -> Result<Vec<u64>> {
    if ids.is_empty() || ids.windows(2).any(|w| w[0] >= w[1]) {
        return Err("invalid opening indices".into());
    }
    let last = ids[ids.len() - 1];
    if last >= active || active > leaves {
        return Err(format!("opening index {last} is not one of {active} active leaves").into());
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
        offsets(16, 16, 4, &[1, 2, 12]).unwrap(),
        [0, 3, 13, 14, 15, 17, 18]
    );
    assert_eq!(offsets(8, 8, 2, &[0, 1, 5]).unwrap(), [4, 9, 11]);
    for ids in [&[1, 1][..], &[3, 2], &[0, 8], &[]] {
        assert!(offsets(8, 8, 2, ids).is_err());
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
    Ok(())
}

/// Lay out a half padded tree as the device does, with poison in every node
/// it leaves unwritten, and open it on both sides of the boundary.
#[test]
fn padded_trees_open_active_leaves_only() -> Result<()> {
    use starkryoshka_field::Fp;
    use starkryoshka_merkle::quaternary::Poseidon2Merkle4;
    const LEAVES: usize = 1 << 10;
    const ACTIVE: usize = LEAVES / 2;
    const POISON: Digest = [Fp::from_u64(0xdead); 4];
    let hashes: Vec<Digest> = (1..=ACTIVE as u64).map(|i| [Fp::from_u64(i); 4]).collect();
    let host = Poseidon2Merkle4::build_padded(hashes.clone(), LEAVES)?;

    let mut nodes = Vec::new();
    let (mut level, mut width, mut height) = (hashes, LEAVES, 0);
    loop {
        // The device fills in padding from the level of 64 nodes on.
        let pad = if width > 64 {
            POISON
        } else {
            zero_node(height)
        };
        nodes.extend_from_slice(&level);
        nodes.resize(nodes.len() + width - level.len(), pad);
        if width == 1 {
            break;
        }
        if width <= 64 {
            level.resize(width, pad);
        }
        level = level.as_chunks().0.iter().map(|c| node(*c)).collect();
        (width, height) = (width / 4, height + 1);
    }
    assert_eq!(nodes[nodes.len() - 1], host.root());
    assert!(nodes.contains(&POISON));

    let [leaves, active] = [LEAVES as u64, ACTIVE as u64];
    for ids in [&[active - 1][..], &[0], &[0, 255, 256, active - 1]] {
        let path: Vec<_> = offsets(leaves, active, 4, ids)?
            .into_iter()
            .map(|at| nodes[usize::try_from(at).unwrap()])
            .collect();
        assert_eq!(path, host.open(ids)?);
    }
    for ids in [&[active][..], &[active - 1, active], &[0, leaves - 1]] {
        let error = offsets(leaves, active, 4, ids).unwrap_err().to_string();
        assert!(
            error.ends_with("is not one of 512 active leaves"),
            "{error}"
        );
        // The full tree has these leaves.
        assert!(offsets(leaves, leaves, 4, ids).is_ok());
    }
    assert!(offsets(leaves, leaves + 1, 4, &[0]).is_err());
    Ok(())
}
