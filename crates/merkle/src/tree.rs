//! Heap-backed trees and scratch allocation for hosts.

use super::{
    Digest, Hasher, MAX_HEIGHT, MerkleError, MerkleMultiProof, MerkleVerifier, PhantomData,
    ScratchNode, hash_leaf, hash_node, validate_indices,
};
use alloc::vec::Vec;

fn buffer<T>(capacity: usize) -> Result<Vec<T>, MerkleError> {
    let mut out = Vec::new();
    out.try_reserve_exact(capacity)
        .map_err(|_| MerkleError::AllocationFailed)?;
    Ok(out)
}

impl<H: Hasher> MerkleMultiProof<'_, H> {
    fn scratch(&self) -> Result<Vec<ScratchNode>, MerkleError> {
        let mut scratch = buffer(self.indices.len())?;
        scratch.resize(self.indices.len(), ScratchNode::default());
        Ok(scratch)
    }

    /// Allocate scratch and check a complete proof.
    ///
    /// # Errors
    /// Fails if allocation or [`MerkleVerifier::verify`] fails.
    pub fn verify(&self, tree_id: u8, height: u32, root: &Digest) -> Result<(), MerkleError> {
        MerkleVerifier::new(tree_id, height).verify(root, self, &mut self.scratch()?)
    }

    /// Allocate scratch and check a proof against trusted frontier digests.
    ///
    /// # Errors
    /// Fails if allocation or [`MerkleVerifier::verify_to_frontier`] fails.
    pub fn verify_to_frontier<F: FnMut(u64) -> Option<Digest>>(
        &self,
        tree_id: u8,
        height: u32,
        depth: u32,
        node_at: F,
    ) -> Result<(), MerkleError> {
        MerkleVerifier::new(tree_id, height).verify_to_frontier(
            depth,
            node_at,
            self,
            &mut self.scratch()?,
        )
    }
}

/// A complete binary tree with nodes stored in breadth-first order.
pub struct MerkleTree<H: Hasher> {
    // The root is at 1. Level d starts at 2^d.
    nodes: Vec<Digest>,
    height: u32,
    suite: PhantomData<H>,
}

impl<H: Hasher> MerkleTree<H> {
    /// Commit to payloads in ascending leaf order.
    ///
    /// # Errors
    /// Rejects invalid sizes, oversized payloads and allocation failure.
    pub fn from_leaf_payloads(tree_id: u8, payloads: &[&[u8]]) -> Result<Self, MerkleError> {
        Self::build(tree_id, payloads.len(), |i| {
            hash_leaf::<H>(tree_id, i as u64, payloads[i])
        })
    }

    /// Build from prehashed leaves already bound to this tree and their indices.
    ///
    /// # Errors
    /// Rejects invalid sizes and allocation failure.
    pub fn from_leaf_digests(tree_id: u8, leaves: &[Digest]) -> Result<Self, MerkleError> {
        Self::build(tree_id, leaves.len(), |i| Ok(leaves[i]))
    }

    fn build(
        tree_id: u8,
        n: usize,
        leaf: impl Fn(usize) -> Result<Digest, MerkleError>,
    ) -> Result<Self, MerkleError> {
        if !n.is_power_of_two() || n.trailing_zeros() > MAX_HEIGHT {
            return Err(MerkleError::InvalidTreeSize);
        }
        let height = n.trailing_zeros();
        let len = n.checked_mul(2).ok_or(MerkleError::InvalidTreeSize)?;
        let mut nodes = buffer(len)?;
        nodes.resize(len, [0; 32]);
        for (i, node) in nodes[n..].iter_mut().enumerate() {
            *node = leaf(i)?;
        }
        #[cfg(feature = "prover")]
        {
            use rayon::prelude::*;
            for depth in (0..height).rev() {
                let level_len = 1usize << depth;
                let (upper, lower) = nodes.split_at_mut(2 * level_len);
                let parents = &mut upper[level_len..];
                let children = &lower[..2 * level_len];
                if level_len >= 64 {
                    parents
                        .as_chunks_mut::<4>()
                        .0
                        .par_iter_mut()
                        .zip(children.as_chunks::<8>().0.par_iter())
                        .try_for_each(|(dst, src)| -> Result<(), MerkleError> {
                            *dst = super::hash_node_x4::<H>(
                                tree_id,
                                depth,
                                [
                                    (&src[0], &src[1]),
                                    (&src[2], &src[3]),
                                    (&src[4], &src[5]),
                                    (&src[6], &src[7]),
                                ],
                            )?;
                            Ok(())
                        })?;
                } else if level_len >= 4 {
                    for (dst, src) in parents
                        .as_chunks_mut::<4>()
                        .0
                        .iter_mut()
                        .zip(children.as_chunks::<8>().0.iter())
                    {
                        *dst = super::hash_node_x4::<H>(
                            tree_id,
                            depth,
                            [
                                (&src[0], &src[1]),
                                (&src[2], &src[3]),
                                (&src[4], &src[5]),
                                (&src[6], &src[7]),
                            ],
                        )?;
                    }
                } else {
                    for (j, dst) in parents.iter_mut().enumerate() {
                        *dst =
                            hash_node::<H>(tree_id, depth, &children[2 * j], &children[2 * j + 1])?;
                    }
                }
            }
        }
        #[cfg(not(feature = "prover"))]
        for i in (1..n).rev() {
            nodes[i] = hash_node::<H>(tree_id, i.ilog2(), &nodes[2 * i], &nodes[2 * i + 1])?;
        }
        Ok(Self {
            nodes,
            height,
            suite: PhantomData,
        })
    }

    /// Return the full root digest.
    #[must_use]
    pub fn root(&self) -> Digest {
        self.nodes[1]
    }

    /// Absolute depth of the leaves.
    #[must_use]
    pub const fn height(&self) -> u32 {
        self.height
    }

    fn level(&self, depth: u32) -> Result<&[Digest], MerkleError> {
        if depth > self.height {
            return Err(MerkleError::InvalidFrontier);
        }
        let start = 1 << depth;
        Ok(&self.nodes[start..2 * start])
    }

    /// Copy one complete level in left-to-right order.
    ///
    /// # Errors
    /// Rejects depth beyond the leaves and allocation failure.
    pub fn frontier(&self, frontier_depth: u32) -> Result<Vec<Digest>, MerkleError> {
        let nodes = self.level(frontier_depth)?;
        let mut out = buffer(nodes.len())?;
        out.extend_from_slice(nodes);
        Ok(out)
    }

    /// Concatenate a frontier's full digests without header or padding.
    ///
    /// # Errors
    /// Rejects depth beyond the leaves and allocation failure.
    pub fn frontier_bytes(&self, frontier_depth: u32) -> Result<Vec<u8>, MerkleError> {
        let bytes = self.level(frontier_depth)?.as_flattened();
        let mut out = buffer(bytes.len())?;
        out.extend_from_slice(bytes);
        Ok(out)
    }

    /// Emit canonical bottom-up siblings for sorted, unique leaf indices.
    ///
    /// # Errors
    /// Rejects empty, out-of-bounds or unordered openings and allocation failure.
    pub fn open_multi(&self, indices: &[u64]) -> Result<Vec<Digest>, MerkleError> {
        self.open_multi_to_frontier(indices, 0)
    }

    /// Emit just the sibling stream below the frontier.
    ///
    /// # Errors
    /// Rejects invalid depths, empty, unordered or invalid indices and allocation failure.
    pub fn open_multi_to_frontier(
        &self,
        indices: &[u64],
        frontier_depth: u32,
    ) -> Result<Vec<Digest>, MerkleError> {
        self.level(frontier_depth)?;
        validate_indices(self.height, indices)?;
        let mut active = buffer(indices.len())?;
        for &i in indices {
            active.push(usize::try_from(i).map_err(|_| MerkleError::IndexOutOfBounds)?);
        }
        let mut proof = Vec::new();
        for depth in (frontier_depth..self.height).rev() {
            let children = self.level(depth + 1)?;
            let mut read = 0;
            let mut written = 0;
            while read < active.len() {
                let index = active[read];
                read += 1;
                if active.get(read) == Some(&(index ^ 1)) {
                    read += 1;
                } else {
                    proof
                        .try_reserve(1)
                        .map_err(|_| MerkleError::AllocationFailed)?;
                    proof.push(children[index ^ 1]);
                }
                active[written] = index >> 1;
                written += 1;
            }
            active.truncate(written);
        }
        Ok(proof)
    }
}
