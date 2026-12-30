use super::{
    Digest, MerkleError as Error, ScratchNode, hash_leaf, hash_node, verify_frontier_root,
    verify_multi_proof, verify_multi_proof_to_frontier,
};
use hex_literal::hex;
use starkryoshka_transcript::Keccak256Hasher as K;

// Foundry cast keccak over independently packed frames, tree 7 with payload [i].
const ROOT: Digest = hex!("444b4612cbe93e09dd359cf0b6ff263851e4bf0787e228fe808173dccbcb35cf");
const INDICES: [u64; 3] = [0, 1, 6];
const PAYLOADS: [&[u8]; 3] = [&[0], &[1], &[6]];
// Depth 3 position 7, then depth 2 positions 1 and 2.
const PATH: [Digest; 3] = [
    hex!("9b0a56d8c70a61e0ea02a39fb548c849e5a77f928794527dc465b0306d4026af"),
    hex!("d2f79dd78ea630e6b876c99f247da0b083bc584f58c230a3205be786212e0443"),
    hex!("95b2f2c9ecb3db7d6435cb35e61e3c72d5189c7e12e96fa8e3f9188970d53147"),
];

fn verify(
    id: u8,
    root: &Digest,
    indices: &[u64],
    payloads: &[&[u8]],
    path: &[Digest],
) -> Result<(), Error> {
    verify_multi_proof::<K>(
        id,
        3,
        root,
        indices,
        payloads,
        path,
        &mut [ScratchNode::default(); 3],
    )
}

#[test]
fn evm_proof_and_absolute_depths() -> Result<(), Error> {
    verify(7, &ROOT, &INDICES, &PAYLOADS, &PATH)?;
    let left = hex!("9e7e8ba28973ea0b17ccc5944b8311973287b1528b8c932557c727ad88ccb21f");
    let right = hex!("578a43d5aa191338f1250191af07d58a8ed2ba26bbdef8e13f19b8ac16c83dd4");
    assert_eq!(hash_node::<K>(7, 0, &left, &right)?, ROOT);
    assert_ne!(hash_node::<K>(7, 1, &left, &right)?, ROOT);
    assert_ne!(hash_node::<K>(7, 0, &right, &left)?, ROOT);
    verify_frontier_root::<K>(7, 1, &[left, right], &ROOT)?;
    verify_frontier_root::<K>(7, 0, &[ROOT], &ROOT)?;
    let mut scratch = [ScratchNode::default(); 4];
    verify_multi_proof_to_frontier::<K, _>(
        7,
        3,
        1,
        |p| match p {
            0 => Some(left),
            1 => Some(right),
            _ => None,
        },
        &INDICES,
        &PAYLOADS,
        &PATH,
        &mut scratch,
    )?;
    assert_eq!(
        verify_multi_proof_to_frontier::<K, _>(
            7,
            3,
            1,
            |_| None,
            &INDICES,
            &PAYLOADS,
            &PATH,
            &mut scratch
        ),
        Err(Error::DigestMismatch)
    );
    Ok(())
}

#[test]
fn mutations_and_extra_or_missing_hashes() -> Result<(), Error> {
    let bad = Err(Error::DigestMismatch);
    let mut root = ROOT;
    root[31] ^= 1;
    assert_eq!(verify(7, &root, &INDICES, &PAYLOADS, &PATH), bad);
    assert_eq!(verify(6, &ROOT, &INDICES, &PAYLOADS, &PATH), bad);
    assert_eq!(verify(7, &ROOT, &INDICES, &[&[1], &[1], &[6]], &PATH), bad);
    let mut path = PATH;
    path[0][0] ^= 1;
    assert_eq!(verify(7, &ROOT, &INDICES, &PAYLOADS, &path), bad);
    path = PATH;
    path.swap(1, 2);
    assert_eq!(verify(7, &ROOT, &INDICES, &PAYLOADS, &path), bad);
    let wrong_depth = hash_node::<K>(
        7,
        1,
        &hash_leaf::<K>(7, 2, &[2])?,
        &hash_leaf::<K>(7, 3, &[3])?,
    )?;
    assert_eq!(
        verify(
            7,
            &ROOT,
            &INDICES,
            &PAYLOADS,
            &[PATH[0], wrong_depth, PATH[2]]
        ),
        bad
    );
    assert_eq!(
        verify(7, &ROOT, &INDICES, &PAYLOADS, &PATH[..2]),
        Err(Error::MissingSibling)
    );
    assert_eq!(
        verify(
            7,
            &ROOT,
            &INDICES,
            &PAYLOADS,
            &[PATH[0], PATH[1], PATH[2], ROOT]
        ),
        Err(Error::TrailingSibling)
    );
    Ok(())
}

#[test]
fn reject_invalid_dimensions_and_indices() {
    for (indices, error) in [
        ([0, 0, 6], Error::InvalidOrder),
        ([1, 0, 6], Error::InvalidOrder),
        ([0, 1, 8], Error::IndexOutOfBounds),
    ] {
        assert_eq!(verify(7, &ROOT, &indices, &PAYLOADS, &PATH), Err(error));
    }
    assert_eq!(verify(7, &ROOT, &[], &[], &[]), Err(Error::EmptyOpening));
    assert_eq!(
        verify(7, &ROOT, &INDICES, &PAYLOADS[..2], &PATH),
        Err(Error::PayloadCount)
    );
    assert_eq!(
        verify_multi_proof::<K>(7, 3, &ROOT, &INDICES, &PAYLOADS, &PATH, &mut []),
        Err(Error::InsufficientScratch)
    );
    assert_eq!(
        verify_multi_proof::<K>(7, 33, &ROOT, &INDICES, &PAYLOADS, &PATH, &mut []),
        Err(Error::InvalidTreeSize)
    );
    assert_eq!(
        verify_multi_proof_to_frontier::<K, _>(
            7,
            3,
            4,
            |_| None,
            &INDICES,
            &PAYLOADS,
            &PATH,
            &mut []
        ),
        Err(Error::InvalidFrontier)
    );
    assert_eq!(
        verify_frontier_root::<K>(7, 1, &[ROOT], &ROOT),
        Err(Error::InvalidFrontier)
    );
    assert_eq!(
        verify_frontier_root::<K>(7, 33, &[], &ROOT),
        Err(Error::InvalidFrontier)
    );
    assert_eq!(
        hash_leaf::<K>(7, 1 << 32, &[]),
        Err(Error::IndexOutOfBounds)
    );
}

#[test]
fn rightmost_leaf_at_height_32() -> Result<(), Error> {
    let index = u64::from(u32::MAX);
    let mut root = hash_leaf::<K>(7, index, b"x")?;
    for depth in (0..32).rev() {
        root = hash_node::<K>(7, depth, &[0; 32], &root)?;
    }
    verify_multi_proof::<K>(
        7,
        32,
        &root,
        &[index],
        &[b"x"],
        &[[0; 32]; 32],
        &mut [ScratchNode::default()],
    )
}

#[cfg(feature = "alloc")]
mod trees {
    use super::{Digest, Error, INDICES, K, PATH, ROOT, hash_leaf, verify_frontier_root};
    use crate::{
        FRONTIER_DEPTH, FRONTIER_NODES, FRONTIER_PAYLOAD_BYTES, MerkleMultiProof, MerkleTree,
    };
    use alloc::{collections::BTreeSet, vec, vec::Vec};
    use starkryoshka_transcript::{Hasher, Transcript};

    // Independent path count from the union of all sibling sets at each level.
    fn count(indices: &[u64], height: u32, stop: u32) -> usize {
        (0..height - stop)
            .map(|shift| {
                let active: BTreeSet<_> = indices.iter().map(|i| i >> shift).collect();
                active
                    .iter()
                    .filter(|&&i| !active.contains(&(i ^ 1)))
                    .count()
            })
            .sum()
    }

    fn check_frontier<H: Hasher>(
        tree: &MerkleTree<H>,
        indices: &[u64],
        payloads: &[&[u8]],
        full: &[Digest],
    ) -> Result<(), Error> {
        let height = tree.height();
        let nodes = tree.frontier(FRONTIER_DEPTH)?;
        let bytes = tree.frontier_bytes(FRONTIER_DEPTH)?;
        assert_eq!(nodes.len(), FRONTIER_NODES);
        assert_eq!(bytes.len(), 16_384);
        assert_eq!(bytes.len(), FRONTIER_PAYLOAD_BYTES);
        assert_eq!(bytes, nodes.as_flattened());
        verify_frontier_root::<H>(7, FRONTIER_DEPTH, &nodes, &tree.root())?;
        let short = tree.open_multi_to_frontier(indices, FRONTIER_DEPTH)?;
        let positions: BTreeSet<_> = indices
            .iter()
            .map(|i| i >> (height - FRONTIER_DEPTH))
            .collect();
        let positions: Vec<_> = positions.into_iter().collect();
        let saved = count(&positions, FRONTIER_DEPTH, 0);
        assert_eq!(full.len() - short.len(), saved);
        assert_eq!(short, full[..short.len()]);
        if indices.len() == 1 {
            assert_eq!(saved, 9);
        }
        let mut accesses = Vec::new();
        MerkleMultiProof::<H>::new(indices, payloads, &short).verify_to_frontier(
            7,
            height,
            FRONTIER_DEPTH,
            |pos| {
                accesses.push(pos);
                nodes.get(usize::try_from(pos).ok()?).copied()
            },
        )?;
        assert_eq!(accesses, positions);
        Ok(())
    }

    fn patterns<H: Hasher>(height: u32) -> Result<(), Error> {
        let n = 1_u64 << height;
        let values: Vec<_> = (0..n).map(u64::to_be_bytes).collect();
        let payloads: Vec<_> = values.iter().map(<[u8; 8]>::as_slice).collect();
        let tree = MerkleTree::<H>::from_leaf_payloads(7, &payloads)?;
        assert_eq!(tree.height(), height);
        for mut indices in [
            vec![n - 1],
            vec![0, 1 % n],
            vec![0, n / 7, n / 3, n / 2, n - 1],
            (0..n).collect(),
        ] {
            indices.dedup();
            let opened: Vec<_> = indices
                .iter()
                .filter_map(|&i| payloads.get(usize::try_from(i).ok()?).copied())
                .collect();
            let full = tree.open_multi(&indices)?;
            assert_eq!(full.len(), count(&indices, height, 0));
            MerkleMultiProof::<H>::new(&indices, &opened, &full).verify(7, height, &tree.root())?;
            if height >= FRONTIER_DEPTH {
                check_frontier(&tree, &indices, &opened, &full)?;
            }
        }
        Ok(())
    }

    #[test]
    fn canonical_openings_and_frontier_savings() -> Result<(), Error> {
        for height in [0, 1, 4, 9, 12, 14] {
            patterns::<K>(height)?;
        }
        Ok(())
    }

    #[test]
    fn prehashed_tree_and_invalid_prover_inputs() -> Result<(), Error> {
        let leaves: Result<Vec<_>, _> = (0_u8..8)
            .map(|i| hash_leaf::<K>(7, u64::from(i), &[i]))
            .collect();
        let tree = MerkleTree::<K>::from_leaf_digests(7, &leaves?)?;
        assert_eq!(tree.root(), ROOT);
        assert_eq!(tree.open_multi(&INDICES)?, PATH);
        assert_eq!(tree.open_multi(&[]), Err(Error::EmptyOpening));
        assert_eq!(tree.open_multi(&[2, 2]), Err(Error::InvalidOrder));
        assert_eq!(tree.open_multi(&[2, 1]), Err(Error::InvalidOrder));
        assert_eq!(tree.open_multi(&[8]), Err(Error::IndexOutOfBounds));
        assert_eq!(tree.frontier(4), Err(Error::InvalidFrontier));
        assert_eq!(
            tree.open_multi_to_frontier(&[1], 4),
            Err(Error::InvalidFrontier)
        );
        assert!(MerkleTree::<K>::from_leaf_digests(7, &[]).is_err());
        assert!(MerkleTree::<K>::from_leaf_payloads(7, &[b"a", b"b", b"c"]).is_err());
        Ok(())
    }

    #[test]
    fn corrupted_frontier_and_unused_top_path() -> Result<(), Error> {
        let tree = MerkleTree::<K>::from_leaf_payloads(7, &[b"x".as_slice(); 1024])?;
        let mut nodes = tree.frontier(9)?;
        let short = tree.open_multi_to_frontier(&[5], 9)?;
        let full = tree.open_multi(&[5])?;
        nodes[2][31] ^= 1;
        assert_eq!(
            verify_frontier_root::<K>(7, 9, &nodes, &tree.root()),
            Err(Error::DigestMismatch)
        );
        let node_at = |i| nodes.get(usize::try_from(i).ok()?).copied();
        let check = |siblings: &[Digest]| {
            MerkleMultiProof::<K>::new(&[5], &[b"x"], siblings)
                .verify_to_frontier(7, 10, 9, node_at)
        };
        assert_eq!(check(&short), Err(Error::DigestMismatch));
        assert_eq!(check(&full), Err(Error::TrailingSibling));
        Ok(())
    }

    // Deliberately incompatible suite to catch accidental Keccak calls.
    #[derive(Default)]
    struct Alternate(K);
    impl Hasher for Alternate {
        fn update(&mut self, bytes: &[u8]) {
            self.0.update(bytes);
        }
        fn finalize(self) -> Digest {
            let mut digest = self.0.finalize();
            digest.reverse();
            digest
        }
    }

    #[test]
    fn alternate_suite_from_draws_to_openings()
    -> Result<(), alloc::boxed::Box<dyn core::error::Error>> {
        patterns::<Alternate>(12)?;
        let payloads: [&[u8]; 4] = [b"a", b"b", b"c", b"d"];
        let tree = MerkleTree::<Alternate>::from_leaf_payloads(7, &payloads)?;
        let mut t = Transcript::<Alternate>::init(1, 1, [0; 32], tree.root(), b"s")?;
        let mut queries = [0; 8];
        t.challenge_indices(b"q", 1, 2, &mut queries)?;
        let mut indices = queries.to_vec();
        indices.sort_unstable();
        indices.dedup();
        assert!(indices.len() < queries.len());
        let opened: Vec<_> = indices
            .iter()
            .filter_map(|&i| payloads.get(usize::try_from(i).ok()?).copied())
            .collect();
        let siblings = tree.open_multi(&indices)?;
        MerkleMultiProof::<Alternate>::new(&indices, &opened, &siblings).verify(
            7,
            2,
            &tree.root(),
        )?;
        assert_eq!(
            MerkleMultiProof::<K>::new(&indices, &opened, &siblings).verify(7, 2, &tree.root()),
            Err(Error::DigestMismatch)
        );
        Ok(())
    }
}

#[test]
fn typed_leaves() -> Result<(), super::MerkleError> {
    use starkryoshka_field::{Ef, Fp};
    let x = Ef([Fp::ONE, Fp::TWO, Fp::MINUS_ONE]);
    assert_eq!(
        super::hash_field_leaf::<K, _>(1, 0, &[x])?,
        super::hash_leaf::<K>(1, 0, &x.to_be_bytes())?
    );
    assert_eq!(
        super::hash_field_leaf::<K, _>(1, 0, &[Fp::ONE])?,
        super::hash_leaf::<K>(1, 0, &Fp::ONE.to_be_bytes())?
    );
    // Leaves are fixed-shape field payloads, so no type tag is hashed.
    assert_eq!(
        super::quaternary::leaf(1, &[x])?,
        super::quaternary::leaf(1, &x.0)?
    );
    Ok(())
}
