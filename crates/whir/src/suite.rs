//! The commitment backend is selected at compile time.
#[cfg(feature = "prover")]
use super::Proof;
use super::{
    Digest, Error, Fp, Hasher, Result, SETUP, Statement, WhirParams,
    verifier::{Reader, Tree, sibling_count},
};
#[cfg(feature = "prover")]
use starkryoshka_merkle::MerkleTree;
use starkryoshka_merkle::{
    ScratchNode, quaternary, verify_multi_proof, verify_multi_proof_to_frontier,
};
use starkryoshka_transcript::{
    Domain, Transcript,
    poseidon2::{self, Poseidon2, StageATranscript},
    protocol::{Coins, Suite},
};

pub trait Backend: Suite<Digest: Send + Sync> {
    const ALGEBRAIC: bool;
    fn channel(p: WhirParams, s: Statement<Self::Digest>) -> Result<Self::Channel>;
    fn read_root(input: &mut Reader) -> Result<Self::Digest>;
    fn frontier(nodes: &[Self::Digest], root: &Self::Digest) -> Result<()>;
    fn authenticate(
        input: &mut Reader,
        tree: Tree<Self::Digest>,
        indices: &[u64],
        opened: &[&[u8]],
        frontier: Option<&[Self::Digest]>,
    ) -> Result<()>;
    #[cfg(feature = "prover")]
    type Tree;
    #[cfg(feature = "prover")]
    fn leaf(id: u8, index: u64, values: &[Fp]) -> Result<Self::Digest>;
    #[cfg(feature = "prover")]
    fn parent(_id: u8, _depth: u32, _l: Self::Digest, _r: Self::Digest) -> Result<Self::Digest> {
        Err(Error::Params)
    }
    #[cfg(feature = "prover")]
    fn build(id: u8, leaves: Vec<Self::Digest>) -> Result<Self::Tree>;
    #[cfg(feature = "prover")]
    fn root(tree: &Self::Tree) -> Self::Digest;
    #[cfg(feature = "prover")]
    fn open(tree: &Self::Tree, indices: &[u64], stop: u32, out: &mut Proof) -> Result<()>;
    #[cfg(feature = "prover")]
    fn get_frontier(tree: &Self::Tree) -> Result<Vec<Self::Digest>>;
    #[cfg(feature = "prover")]
    fn write_root(out: &mut Proof, root: Self::Digest);
}

impl<H: Hasher> Backend for H {
    const ALGEBRAIC: bool = false;
    fn channel(p: WhirParams, s: Statement) -> Result<Transcript<H>> {
        let base = H::hash(
            Domain::Init,
            &[
                b"whir/v1",
                &s.context,
                &p.log_degree.to_be_bytes(),
                &p.log_inv_rate.to_be_bytes(),
                &[p.batch_size, p.constraint_degree, p.frontier_depth],
                &p.min_zk_blinding_dof.to_be_bytes(),
                p.folding_factors,
                p.domain_shrink,
                p.num_queries,
                p.grinding_bits_queries,
                p.num_ood_samples,
            ],
        )?;
        let t = p
            .wrap_mode
            .init::<H>(0, 0, base, s.setup_root, &s.witness_root)?;

        Ok(t)
    }
    fn read_root(input: &mut Reader) -> Result<Digest> {
        input.word()
    }
    fn frontier(nodes: &[Digest], root: &Digest) -> Result<()> {
        Ok(starkryoshka_merkle::verify_frontier_root::<H>(
            SETUP, 9, nodes, root,
        )?)
    }
    fn authenticate(
        input: &mut Reader,
        tree: Tree<Digest>,
        indices: &[u64],
        opened: &[&[u8]],
        frontier: Option<&[Digest]>,
    ) -> Result<()> {
        let count = sibling_count(indices, tree.height, tree.stop);
        let siblings = input.take(count * 32)?.as_chunks::<32>().0;
        let mut scratch = [ScratchNode::default(); super::MAX_Q];
        if let Some(nodes) = frontier {
            verify_multi_proof_to_frontier::<H, _>(
                tree.id,
                tree.height,
                tree.stop,
                |i| nodes.get(usize::try_from(i).ok()?).copied(),
                indices,
                opened,
                siblings,
                &mut scratch,
            )?;
        } else {
            verify_multi_proof::<H>(
                tree.id,
                tree.height,
                &tree.root,
                indices,
                opened,
                siblings,
                &mut scratch,
            )?;
        }

        Ok(())
    }
    #[cfg(feature = "prover")]
    type Tree = MerkleTree<H>;
    #[cfg(feature = "prover")]
    fn leaf(id: u8, index: u64, values: &[Fp]) -> Result<Digest> {
        let mut buf = [0; 24 * super::MAX_BLOCK];
        for (x, v) in buf.as_chunks_mut::<24>().0.iter_mut().zip(values) {
            *x = v.to_be_bytes();
        }
        Ok(starkryoshka_merkle::hash_leaf::<H>(
            id,
            index,
            &buf[..values.len() * 24],
        )?)
    }
    #[cfg(feature = "prover")]
    fn parent(id: u8, depth: u32, l: Digest, r: Digest) -> Result<Digest> {
        Ok(starkryoshka_merkle::hash_node::<H>(id, depth, &l, &r)?)
    }
    #[cfg(feature = "prover")]
    fn build(id: u8, leaves: Vec<Digest>) -> Result<Self::Tree> {
        Ok(MerkleTree::from_leaf_digests(id, &leaves)?)
    }
    #[cfg(feature = "prover")]
    fn root(tree: &Self::Tree) -> Digest {
        tree.root()
    }
    #[cfg(feature = "prover")]
    fn open(tree: &Self::Tree, indices: &[u64], stop: u32, out: &mut Proof) -> Result<()> {
        out.0
            .extend_from_slice(tree.open_multi_to_frontier(indices, stop)?.as_flattened());
        Ok(())
    }
    #[cfg(feature = "prover")]
    fn get_frontier(tree: &Self::Tree) -> Result<Vec<Digest>> {
        Ok(tree.frontier(9)?)
    }
    #[cfg(feature = "prover")]
    fn write_root(out: &mut Proof, root: Digest) {
        out.0.extend(root);
    }
}

/// Algebraic WHIR for the Stage A mini-circuit only.
///
/// The enclosing transcript must already bind all points, answers, sparse
/// coefficients, offsets and their order before deriving the batching coins.
/// Do not use this backend for externally supplied claims.
pub struct StageA;
impl Suite for StageA {
    const COMPACT: bool = true;
    type Digest = poseidon2::Digest;
    type Channel = StageATranscript;
    fn session(
        mode: u8,
        base: Self::Digest,
        kind: &[u8],
    ) -> core::result::Result<Self::Channel, starkryoshka_transcript::TranscriptError> {
        Poseidon2::session(mode, base, kind)
    }
}
impl Backend for StageA {
    const ALGEBRAIC: bool = true;
    fn channel(p: WhirParams, s: Statement<Self::Digest>) -> Result<StageATranscript> {
        // Stage A only. The enclosing GKR context must already bind every
        // point, answer and linear functional before this reduction.
        let mut t = Self::session(p.wrap_mode as u8, s.context, b"whir/stage-a")?;
        t.absorb_digest(b"witness", 0, &s.witness_root)?;
        t.absorb(b"degree", p.log_degree, &p.log_inv_rate.to_be_bytes())?;
        for (i, k) in p.folding_factors.iter().enumerate() {
            t.absorb(
                b"schedule",
                super::round(i),
                &[
                    *k,
                    p.domain_shrink[i],
                    p.num_queries[i],
                    p.grinding_bits_queries[i],
                ],
            )?;
        }
        Ok(t)
    }
    fn read_root(input: &mut Reader) -> Result<Self::Digest> {
        poseidon2::decode(&input.word()?).ok_or(Error::Encoding)
    }
    fn frontier(_: &[Self::Digest], _: &Self::Digest) -> Result<()> {
        Err(Error::Params)
    }
    fn authenticate(
        input: &mut Reader,
        tree: Tree<Self::Digest>,
        indices: &[u64],
        opened: &[&[u8]],
        _: Option<&[Self::Digest]>,
    ) -> Result<()> {
        let mut leaves = [Self::Digest::default(); super::MAX_Q];
        let mut values = [Fp::ZERO; super::MAX_BLOCK];
        for ((dst, &index), &bytes) in leaves.iter_mut().zip(indices).zip(opened) {
            let mut r = Reader(bytes);
            for x in &mut values[..tree.width] {
                *x = r.field()?;
            }
            *dst = quaternary::leaf(tree.id, index, &values[..tree.width])?;
        }
        let mut count = 0;
        let mut children = indices.len();
        for d in 1..=tree.height / 2 {
            let parents = 1 + indices
                .windows(2)
                .filter(|w| w[0] >> (2 * d) != w[1] >> (2 * d))
                .count();
            count += 4 * parents - children;
            children = parents;
        }
        let siblings = input.take(count * 48)?.as_chunks::<48>().0;
        quaternary::Tree {
            id: tree.id,
            height: tree.height / 2,
            root: tree.root,
        }
        .verify_encoded(
            indices,
            &leaves[..indices.len()],
            siblings,
            &mut [quaternary::Scratch::default(); super::MAX_Q],
        )?;
        Ok(())
    }
    #[cfg(feature = "prover")]
    type Tree = quaternary::Poseidon2Merkle4;
    #[cfg(feature = "prover")]
    fn leaf(id: u8, index: u64, values: &[Fp]) -> Result<Self::Digest> {
        Ok(quaternary::leaf(id, index, values)?)
    }
    #[cfg(feature = "prover")]
    fn build(id: u8, leaves: Vec<Self::Digest>) -> Result<Self::Tree> {
        Ok(Self::Tree::build(id, leaves)?)
    }
    #[cfg(feature = "prover")]
    fn root(tree: &Self::Tree) -> Self::Digest {
        tree.root()
    }
    #[cfg(feature = "prover")]
    fn open(tree: &Self::Tree, indices: &[u64], _: u32, out: &mut Proof) -> Result<()> {
        for d in tree.open(indices)? {
            Self::write_root(out, d);
        }
        Ok(())
    }
    #[cfg(feature = "prover")]
    fn get_frontier(_: &Self::Tree) -> Result<Vec<Self::Digest>> {
        Err(Error::Params)
    }
    #[cfg(feature = "prover")]
    fn write_root(out: &mut Proof, root: Self::Digest) {
        out.0.extend(poseidon2::encode(root));
    }
}
