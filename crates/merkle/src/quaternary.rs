//! Ordered four-way authentication. Height counts pairs of index bits.
use super::{MerkleError as Error, validate_indices};
use starkryoshka_field::Fp;
use starkryoshka_transcript::poseidon2::{Digest, Poseidon2, decode};

#[cfg(feature = "metrics")]
std::thread_local! { static PARENTS: core::cell::Cell<u64> = const {core::cell::Cell::new(0)}; }

/// Thread-local count of parent compressions.
#[cfg(feature = "metrics")]
#[must_use]
pub fn parents() -> u64 {
    PARENTS.get()
}

#[cfg(feature = "metrics")]
std::thread_local! { static LEAVES: core::cell::Cell<u64> = const {core::cell::Cell::new(0)}; }

/// Thread-local count of permutations hashing leaves.
#[cfg(feature = "metrics")]
#[must_use]
pub fn leaves() -> u64 {
    LEAVES.get()
}
type Result<T> = core::result::Result<T, Error>;

/// Hash a length-bound field payload at an absolute leaf index.
/// # Errors
/// Rejects oversized indices and payloads.
pub fn leaf(id: u8, index: u64, values: &[Fp]) -> Result<Digest> {
    if index >= 1 << 32 {
        return Err(Error::IndexOutOfBounds);
    }
    #[cfg(feature = "metrics")]
    LEAVES.set(
        LEAVES
            .get()
            .wrapping_add(values.len().div_ceil(6).max(1) as u64),
    );
    let mut s = [Fp::ZERO; 8];
    s[6] = Fp::from_u64(0x4c45_4146_0000_0000 ^ u64::from(id) << 32 | index);
    s[7] = Fp::from_u64(
        u32::try_from(values.len())
            .map_err(|_| Error::FrameOverflow)?
            .into(),
    );
    if values.is_empty() {
        Poseidon2::permute(&mut s);
    }
    for part in values.chunks(6) {
        for (x, &v) in s.iter_mut().zip(part) {
            *x += v;
        }
        Poseidon2::permute(&mut s);
    }
    Ok([s[0], s[1]])
}

/// Compress four ordered digests at an absolute parent depth in one permutation.
pub fn node(id: u8, depth: u32, children: [Digest; 4]) -> Digest {
    #[cfg(feature = "metrics")]
    PARENTS.set(PARENTS.get().wrapping_add(1));
    let mut s = core::array::from_fn(|i| children[i / 2][i % 2]);
    s[7] += Fp::from_u64(0x4e4f_4400_0000_0000 | u64::from(id) << 32 | u64::from(depth));
    Poseidon2::permute(&mut s);
    [s[0] + children[0][0], s[1] + children[0][1]]
}

/// One slot per opened leaf.
#[derive(Default, Clone, Copy)]
pub struct Scratch {
    index: u64,
    digest: Digest,
}

fn validate(height: u32, indices: &[u64]) -> Result<()> {
    if height > 16 {
        return Err(Error::InvalidTreeSize);
    }
    validate_indices(2 * height, indices)
}

/// Trusted tree description.
#[derive(Clone, Copy)]
pub struct Tree {
    /// Commitment namespace.
    pub id: u8,
    /// Number of four-way levels.
    pub height: u32,
    /// Full commitment.
    pub root: Digest,
}
impl Tree {
    /// Verify full field payloads and a canonical sibling stream.
    /// # Errors
    /// Rejects malformed paths, scratch shortages and root mismatches.
    pub fn verify(
        self,
        indices: &[u64],
        payloads: &[&[Fp]],
        siblings: &[Digest],
        scratch: &mut [Scratch],
    ) -> Result<()> {
        if indices.len() != payloads.len() {
            return Err(Error::PayloadCount);
        }
        self.authenticate(
            indices,
            |i| leaf(self.id, indices[i], payloads[i]),
            siblings.iter().copied().map(Ok),
            scratch,
        )
    }

    /// Authenticate pre-hashed leaves against canonical big-endian sibling pairs.
    /// The caller binds the exact indices and tree ID with [`leaf`].
    /// # Errors
    /// Rejects malformed paths, scratch shortages and root mismatches.
    pub fn verify_encoded(
        self,
        indices: &[u64],
        leaves: &[Digest],
        siblings: &[[u8; 48]],
        scratch: &mut [Scratch],
    ) -> Result<()> {
        if indices.len() != leaves.len() {
            return Err(Error::PayloadCount);
        }
        self.authenticate(
            indices,
            |i| Ok(leaves[i]),
            siblings
                .iter()
                .map(|s| decode(s).ok_or(Error::DigestMismatch)),
            scratch,
        )
    }

    fn authenticate(
        self,
        indices: &[u64],
        hash: impl Fn(usize) -> Result<Digest>,
        mut siblings: impl Iterator<Item = Result<Digest>>,
        scratch: &mut [Scratch],
    ) -> Result<()> {
        validate(self.height, indices)?;
        let mut count = indices.len();
        let queue = scratch.get_mut(..count).ok_or(Error::InsufficientScratch)?;
        for (i, &index) in indices.iter().enumerate() {
            queue[i] = Scratch {
                index,
                digest: hash(i)?,
            };
        }
        for depth in (0..self.height).rev() {
            let (mut read, mut write) = (0, 0);
            while read < count {
                let index = queue[read].index / 4;
                let mut children = [Digest::default(); 4];
                for (j, d) in (4 * index..).zip(&mut children) {
                    if read < count && queue[read].index == j {
                        *d = queue[read].digest;
                        read += 1;
                    } else {
                        *d = siblings.next().ok_or(Error::MissingSibling)??;
                    }
                }
                queue[write] = Scratch {
                    index,
                    digest: node(self.id, depth, children),
                };
                write += 1;
            }
            count = write;
        }
        if siblings.next().is_some() {
            return Err(Error::TrailingSibling);
        }
        if queue[0].digest != self.root {
            return Err(Error::DigestMismatch);
        }
        Ok(())
    }
}

#[cfg(feature = "prover")]
/// Host tree stored in ascending level order from leaves to root.
pub struct Poseidon2Merkle4(Vec<Vec<Digest>>);
#[cfg(feature = "prover")]
impl Poseidon2Merkle4 {
    /// Consume a power of four pre-hashed leaves.
    /// # Errors
    /// Rejects unsupported sizes.
    pub fn build(id: u8, leaves: Vec<Digest>) -> Result<Self> {
        use rayon::prelude::*;
        let bits = leaves.len().trailing_zeros();
        if !leaves.len().is_power_of_two() || bits > 32 || !bits.is_multiple_of(2) {
            return Err(Error::InvalidTreeSize);
        }
        let mut levels = vec![leaves];
        for depth in (0..bits / 2).rev() {
            let prev = levels.last().ok_or(Error::InvalidTreeSize)?;
            levels.push(
                prev.as_chunks::<4>()
                    .0
                    .par_iter()
                    .map(|&g| node(id, depth, g))
                    .collect(),
            );
        }
        Ok(Self(levels))
    }
    /// Return the two-word root.
    pub fn root(&self) -> Digest {
        self.0[self.0.len() - 1][0]
    }
    /// Emit missing children in level, parent and lane order.
    /// # Errors
    /// Rejects empty, unsorted, duplicate or out-of-range indices.
    pub fn open(&self, indices: &[u64]) -> Result<Vec<Digest>> {
        let height = self.0[0].len().trailing_zeros() / 2;
        validate(height, indices)?;
        let mut active = indices.to_vec();
        let mut out = Vec::new();
        for level in &self.0[..height as usize] {
            let mut parents = Vec::new();
            for group in active.chunk_by(|a, b| a / 4 == b / 4) {
                let parent = group[0] / 4;
                parents.push(parent);
                for i in 4 * parent..4 * parent + 4 {
                    if !group.contains(&i) {
                        out.push(level[usize::try_from(i).map_err(|_| Error::IndexOutOfBounds)?]);
                    }
                }
            }
            active = parents;
        }
        Ok(out)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn compression_vector() {
        let children = [[1, 2], [3, 4], [5, 6], [7, 8]].map(|pair| pair.map(Fp::from_u64));
        let expected = hex_literal::hex!(
            "15a4d1b6faf1c42b919cbca2a851d0181751ef30c49ce749
             534341d37eb7f125ec82c7b18ec1f73664523e1b74b415b4"
        );
        assert_eq!(Some(node(7, 3, children)), decode(&expected));
    }

    #[cfg(feature = "prover")]
    #[test]
    fn shared_paths_and_canonical_order() -> Result<()> {
        let values: Vec<_> = (0..64).map(|i| [Fp::from_u64(i); 7]).collect();
        let leaves = values
            .iter()
            .enumerate()
            .map(|(i, v)| leaf(7, i as u64, v))
            .collect::<Result<Vec<_>>>()?;
        let tree = Poseidon2Merkle4::build(7, leaves)?;
        let verifier = Tree {
            id: 7,
            height: 3,
            root: tree.root(),
        };
        let ids = [0, 1, 3, 4, 63];
        let payloads = [
            &values[0][..],
            &values[1],
            &values[3],
            &values[4],
            &values[63],
        ];
        let mut siblings = tree.open(&ids)?;
        // Three parents, then two, then the root.
        assert_eq!(siblings.len(), 7 + 5 + 2);
        let check = |indices: &[u64], path: &[Digest]| {
            verifier.verify(indices, &payloads, path, &mut [Scratch::default(); 5])
        };
        check(&ids, &siblings)?;
        for invalid in [[0, 1, 1, 4, 63], [0, 3, 1, 4, 63]] {
            assert_eq!(check(&invalid, &siblings), Err(Error::InvalidOrder));
            assert_eq!(tree.open(&invalid), Err(Error::InvalidOrder));
        }
        assert_eq!(check(&ids, &siblings[1..]), Err(Error::MissingSibling));
        siblings[0][1] += Fp::ONE;
        assert_eq!(check(&ids, &siblings), Err(Error::DigestMismatch));
        siblings[0][1] -= Fp::ONE;
        siblings.push(Digest::default());
        assert_eq!(check(&ids, &siblings), Err(Error::TrailingSibling));
        assert_ne!(leaf(0, 0, &values[0])?, leaf(2, 0, &values[0])?);
        assert_ne!(leaf(0, 0, &values[0])?, leaf(0, 1, &values[0])?);
        assert_ne!(
            node(0, 0, [Digest::default(); 4]),
            node(0, 1, [Digest::default(); 4])
        );
        Ok(())
    }
}
