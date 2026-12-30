//! Ordered Merkle authentication for setup and proof commitments.
//!
//! The verifier uses one caller-owned [`ScratchNode`] per unique opening.
//! The `alloc` feature adds tree construction and verification conveniences.
#![cfg_attr(not(feature = "std"), no_std)]

#[cfg(feature = "alloc")]
extern crate alloc;

pub mod quaternary;
#[cfg(feature = "alloc")]
mod tree;
#[cfg(feature = "alloc")]
pub use tree::MerkleTree;

use core::marker::PhantomData;
use starkryoshka_transcript::{Digest, Domain, Hasher};

/// Absolute depth of the pinned setup frontier, counting from the root.
pub const FRONTIER_DEPTH: u32 = 9;
/// Number of subtree digests in the pinned frontier.
pub const FRONTIER_NODES: usize = 1 << FRONTIER_DEPTH;
/// Size of the raw frontier payload, excluding any contract prefix.
pub const FRONTIER_PAYLOAD_BYTES: usize = FRONTIER_NODES * 32;
const MAX_HEIGHT: u32 = 32;

/// Malformed tree, opening or authentication path.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum MerkleError {
    /// Height exceeds 32 or the leaf count is not a positive power of two.
    InvalidTreeSize,
    /// Frontier depth or digest count is inconsistent with the tree.
    InvalidFrontier,
    /// At least one leaf must be opened.
    EmptyOpening,
    /// Each unique index needs exactly one payload.
    PayloadCount,
    /// The indices are unsorted or contain a duplicate.
    InvalidOrder,
    /// A leaf index exceeds the tree or protocol limit.
    IndexOutOfBounds,
    /// A payload does not fit the hash frame.
    FrameOverflow,
    /// Scratch capacity is smaller than the opening count.
    InsufficientScratch,
    /// The next required sibling is missing.
    MissingSibling,
    /// The stream contains unused digests.
    TrailingSibling,
    /// A pinned digest is missing or differs from the computed digest.
    DigestMismatch,
    /// A prover scratch file could not be written or read.
    #[cfg(feature = "prover")]
    ScratchIo,
    /// An allocating helper could not reserve space.
    #[cfg(feature = "alloc")]
    AllocationFailed,
}

impl core::fmt::Display for MerkleError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str(match self {
            Self::InvalidTreeSize => "invalid Merkle tree size",
            Self::InvalidFrontier => "invalid frontier depth or node count",
            Self::EmptyOpening => "no leaves opened",
            Self::PayloadCount => "leaf and payload counts differ",
            Self::InvalidOrder => "leaf indices must be strictly increasing",
            Self::IndexOutOfBounds => "leaf index outside the tree",
            Self::FrameOverflow => "oversized Merkle hash frame",
            Self::InsufficientScratch => "too few scratch slots",
            Self::MissingSibling => "missing sibling digest",
            Self::TrailingSibling => "unused sibling digest",
            #[cfg(feature = "prover")]
            Self::ScratchIo => "Merkle scratch file I/O failed",
            Self::DigestMismatch => "missing or mismatched commitment",
            #[cfg(feature = "alloc")]
            Self::AllocationFailed => "Merkle buffer allocation failed",
        })
    }
}

impl core::error::Error for MerkleError {}

/// Hash one ordered leaf with its full eight-byte big-endian index.
///
/// # Errors
/// Rejects indices at or above 2^32 and oversized frames.
pub fn hash_leaf<H: Hasher>(
    tree_id: u8,
    leaf_index: u64,
    payload: &[u8],
) -> Result<Digest, MerkleError> {
    if leaf_index >= 1 << MAX_HEIGHT {
        return Err(MerkleError::IndexOutOfBounds);
    }
    H::hash(
        Domain::Leaf,
        &[&[tree_id], &leaf_index.to_be_bytes(), payload],
    )
    .map_err(|_| MerkleError::FrameOverflow)
}

/// Hash a vector of canonical base or extension elements as one byte payload.
/// # Errors
/// Rejects oversized indices and frames.
pub fn hash_field_leaf<H: Hasher, T: starkryoshka_field::Element>(
    tree_id: u8,
    index: u64,
    values: &[T],
) -> Result<Digest, MerkleError> {
    if index >= 1 << MAX_HEIGHT {
        return Err(MerkleError::IndexOutOfBounds);
    }
    H::hash_fields(Domain::Leaf, &[&[tree_id], &index.to_be_bytes()], values)
        .map_err(|_| MerkleError::FrameOverflow)
}

/// Hash four equal-length field leaves simultaneously.
/// # Errors
/// Rejects oversized indices and frames.
pub fn hash_field_leaf_x4<H: Hasher, T: starkryoshka_field::Element>(
    tree_id: u8,
    indices: [u64; 4],
    values: [&[T]; 4],
) -> Result<[Digest; 4], MerkleError> {
    for &index in &indices {
        if index >= 1 << MAX_HEIGHT {
            return Err(MerkleError::IndexOutOfBounds);
        }
    }
    H::hash_field_leaves_x4(tree_id, indices, values).map_err(|_| MerkleError::FrameOverflow)
}

/// Hash an ordered pair at the absolute depth of the parent (root = 0).
///
/// # Errors
/// Returns an error if framing fails.
pub fn hash_node<H: Hasher>(
    tree_id: u8,
    parent_depth: u32,
    left: &Digest,
    right: &Digest,
) -> Result<Digest, MerkleError> {
    H::hash(
        Domain::Node,
        &[&[tree_id], &parent_depth.to_be_bytes(), left, right],
    )
    .map_err(|_| MerkleError::FrameOverflow)
}

/// Hash four ordered pairs at the same absolute parent depth simultaneously.
///
/// # Errors
/// Returns an error if framing fails.
pub fn hash_node_x4<H: Hasher>(
    tree_id: u8,
    parent_depth: u32,
    pairs: [(&Digest, &Digest); 4],
) -> Result<[Digest; 4], MerkleError> {
    H::hash_nodes_x4(tree_id, parent_depth, pairs).map_err(|_| MerkleError::FrameOverflow)
}

fn validate_indices(height: u32, indices: &[u64]) -> Result<(), MerkleError> {
    if height > MAX_HEIGHT {
        return Err(MerkleError::InvalidTreeSize);
    }
    let Some(&last) = indices.last() else {
        return Err(MerkleError::EmptyOpening);
    };
    if indices.windows(2).any(|w| w[0] >= w[1]) {
        return Err(MerkleError::InvalidOrder);
    }
    if last >= 1 << height {
        return Err(MerkleError::IndexOutOfBounds);
    }
    Ok(())
}

/// One live node in the in-place verification queue. Initialize with `Default`.
#[derive(Clone, Copy, Default)]
pub struct ScratchNode {
    index: u64,
    digest: Digest,
}

/// Borrowed opening data. Indices come from sorted, deduplicated query draws.
pub struct MerkleMultiProof<'a, H: Hasher> {
    indices: &'a [u64],
    payloads: &'a [&'a [u8]],
    siblings: &'a [Digest],
    suite: PhantomData<H>,
}

impl<'a, H: Hasher> MerkleMultiProof<'a, H> {
    /// Borrow an opening. Verification checks lengths, indices and sibling order.
    #[must_use]
    pub const fn new(indices: &'a [u64], payloads: &'a [&'a [u8]], siblings: &'a [Digest]) -> Self {
        Self {
            indices,
            payloads,
            siblings,
            suite: PhantomData,
        }
    }
}

/// Public tree parameters for verifying openings with a fixed hash suite.
pub struct MerkleVerifier<H: Hasher> {
    tree_id: u8,
    height: u32,
    suite: PhantomData<H>,
}

impl<H: Hasher> MerkleVerifier<H> {
    /// Select the tree identifier and height from the protocol parameters.
    #[must_use]
    pub const fn new(tree_id: u8, height: u32) -> Self {
        Self {
            tree_id,
            height,
            suite: PhantomData,
        }
    }

    /// Authenticate the complete opening against a pinned root.
    ///
    /// # Errors
    /// Rejects malformed paths, insufficient scratch or a root mismatch.
    pub fn verify(
        &self,
        root: &Digest,
        proof: &MerkleMultiProof<H>,
        scratch: &mut [ScratchNode],
    ) -> Result<(), MerkleError> {
        self.verify_to_frontier(0, |_| Some(*root), proof, scratch)
    }

    /// Authenticate against trusted nodes at the given absolute depth.
    /// The callback receives ascending positions and must return the pinned digest.
    ///
    /// # Errors
    /// Rejects malformed paths, insufficient scratch, absent nodes or mismatches.
    pub fn verify_to_frontier<F: FnMut(u64) -> Option<Digest>>(
        &self,
        depth: u32,
        mut node_at: F,
        proof: &MerkleMultiProof<H>,
        scratch: &mut [ScratchNode],
    ) -> Result<(), MerkleError> {
        if depth > self.height {
            return Err(MerkleError::InvalidFrontier);
        }
        validate_indices(self.height, proof.indices)?;
        let mut count = proof.indices.len();
        if count != proof.payloads.len() {
            return Err(MerkleError::PayloadCount);
        }
        let queue = scratch
            .get_mut(..count)
            .ok_or(MerkleError::InsufficientScratch)?;
        for ((node, &index), payload) in queue.iter_mut().zip(proof.indices).zip(proof.payloads) {
            *node = ScratchNode {
                index,
                digest: hash_leaf::<H>(self.tree_id, index, payload)?,
            };
        }

        let mut siblings = proof.siblings.iter();
        for parent_depth in (depth..self.height).rev() {
            // Each parent consumes one or two children, so writes never
            // overwrite unread children. Only the active prefix is valid.
            let mut read = 0;
            let mut written = 0;
            while read < count {
                let child = queue[read];
                read += 1;
                let (left, right) = if read < count && queue[read].index == (child.index ^ 1) {
                    read += 1;
                    (child.digest, queue[read - 1].digest)
                } else {
                    let other = *siblings.next().ok_or(MerkleError::MissingSibling)?;
                    if child.index & 1 == 0 {
                        (child.digest, other)
                    } else {
                        (other, child.digest)
                    }
                };
                queue[written] = ScratchNode {
                    index: child.index >> 1,
                    digest: hash_node::<H>(self.tree_id, parent_depth, &left, &right)?,
                };
                written += 1;
            }
            count = written;
        }
        if siblings.next().is_some() {
            return Err(MerkleError::TrailingSibling);
        }
        for node in &queue[..count] {
            if node_at(node.index) != Some(node.digest) {
                return Err(MerkleError::DigestMismatch);
            }
        }
        Ok(())
    }
}

/// Verify a canonical sibling stream using one scratch slot per opening.
///
/// # Errors
/// Rejects malformed inputs, insufficient scratch or a root mismatch.
pub fn verify_multi_proof<H: Hasher>(
    tree_id: u8,
    tree_height: u32,
    expected_root: &Digest,
    indices: &[u64],
    leaf_payloads: &[&[u8]],
    siblings: &[Digest],
    scratch: &mut [ScratchNode],
) -> Result<(), MerkleError> {
    MerkleVerifier::<H>::new(tree_id, tree_height).verify(
        expected_root,
        &MerkleMultiProof::new(indices, leaf_payloads, siblings),
        scratch,
    )
}

/// Verify paths ending at pinned frontier nodes. Missing positions fail closed.
///
/// # Errors
/// Rejects invalid dimensions, malformed paths, insufficient scratch or mismatches.
#[allow(
    clippy::too_many_arguments,
    reason = "Explicit tree parameters and borrowed proof buffers"
)]
pub fn verify_multi_proof_to_frontier<H: Hasher, F: FnMut(u64) -> Option<Digest>>(
    tree_id: u8,
    tree_height: u32,
    frontier_depth: u32,
    frontier_node_at: F,
    indices: &[u64],
    leaf_payloads: &[&[u8]],
    siblings: &[Digest],
    scratch: &mut [ScratchNode],
) -> Result<(), MerkleError> {
    MerkleVerifier::<H>::new(tree_id, tree_height).verify_to_frontier(
        frontier_depth,
        frontier_node_at,
        &MerkleMultiProof::new(indices, leaf_payloads, siblings),
        scratch,
    )
}

/// Reconstruct the pinned root from an entire left-to-right frontier.
///
/// # Errors
/// Rejects a wrong node count, depth above 32 or a root mismatch.
pub fn verify_frontier_root<H: Hasher>(
    tree_id: u8,
    frontier_depth: u32,
    frontier_nodes: &[Digest],
    expected_root: &Digest,
) -> Result<(), MerkleError> {
    if frontier_depth > MAX_HEIGHT
        || 1_usize.checked_shl(frontier_depth) != Some(frontier_nodes.len())
    {
        return Err(MerkleError::InvalidFrontier);
    }
    if subtree::<H>(tree_id, 0, frontier_nodes)? != *expected_root {
        return Err(MerkleError::DigestMismatch);
    }
    Ok(())
}

// Exact power-of-two length checked above. At most 32 splits on the stack.
fn subtree<H: Hasher>(tree_id: u8, depth: u32, nodes: &[Digest]) -> Result<Digest, MerkleError> {
    if let [node] = nodes {
        return Ok(*node);
    }
    let (left, right) = nodes.split_at(nodes.len() / 2);
    hash_node::<H>(
        tree_id,
        depth,
        &subtree::<H>(tree_id, depth + 1, left)?,
        &subtree::<H>(tree_id, depth + 1, right)?,
    )
}

#[cfg(test)]
mod tests;
