//! Ordered four-way authentication. Height counts pairs of index bits.
use super::{MerkleError as Error, validate_indices};
use starkryoshka_field::{Element, Fp};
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

/// Capacity of a leaf sponge.
pub const LEAF: Digest = [
    Fp::from_u64(0x4c45_4146_0000_0001),
    Fp::ZERO,
    Fp::ZERO,
    Fp::ZERO,
];
/// Added to lane 15 of a full, sixteen-element base leaf.
pub const LEAF16: Fp = Fp::from_u64(0x4c45_4146_0000_0002);
/// Added to the last lane of an internal node.
pub const NODE: Fp = Fp::from_u64(0x4e4f_4445_0000_0001);

/// Compress a full 16-lane base leaf once. Other payloads use an
/// overwrite sponge with twelve lanes per block.
/// The digest adds the first four lanes of the last block to the output, as
/// in [`node`]. The enclosing protocol fixes the payload length and height
/// of every tree, and binds each root, so neither is hashed.
/// # Errors
/// Rejects oversized indices and empty payloads.
pub fn leaf<T: Element>(index: u64, values: &[T]) -> Result<Digest> {
    if index >= 1 << 32 {
        return Err(Error::IndexOutOfBounds);
    }
    if values.is_empty() {
        return Err(Error::FrameOverflow);
    }
    let lanes = values
        .len()
        .checked_mul(T::DEGREE)
        .ok_or(Error::FrameOverflow)?;
    if T::DEGREE == 1 && lanes == 16 {
        #[cfg(feature = "metrics")]
        LEAVES.set(LEAVES.get().wrapping_add(1));
        let mut state = core::array::from_fn(|i| values[i].coefficients()[0]);
        state[15] += LEAF16;
        Poseidon2::permute(&mut state);
        return Ok(core::array::from_fn(|i| {
            state[i] + values[i].coefficients()[0]
        }));
    }
    #[cfg(feature = "metrics")]
    LEAVES.set(LEAVES.get().wrapping_add(lanes.div_ceil(12) as u64));
    let mut s = [Fp::ZERO; 16];
    s[12..].copy_from_slice(&LEAF);
    let mut elements = values.iter().flat_map(Element::coefficients);
    let mut digest = Digest::default();
    for _ in 0..lanes.div_ceil(12) {
        for x in &mut s[..12] {
            *x = elements.next().copied().unwrap_or_default();
        }
        digest.copy_from_slice(&s[..4]);
        Poseidon2::permute(&mut s);
    }
    Ok(core::array::from_fn(|i| s[i] + digest[i]))
}

/// Hash four equal-length field payloads simultaneously in four-wide lanes.
/// # Errors
/// Rejects oversized indices, empty payloads or mismatched lengths.
pub fn leaf_x4<T: Element>(indices: [u64; 4], values: [&[T]; 4]) -> Result<[Digest; 4]> {
    for &index in &indices {
        if index >= 1 << 32 {
            return Err(Error::IndexOutOfBounds);
        }
    }
    let len = values[0].len();
    if len == 0 || values.iter().any(|v| v.len() != len) {
        return Err(Error::FrameOverflow);
    }
    let lanes = len.checked_mul(T::DEGREE).ok_or(Error::FrameOverflow)?;
    if T::DEGREE == 1 && lanes == 16 {
        #[cfg(feature = "metrics")]
        LEAVES.set(LEAVES.get().wrapping_add(4));
        let mut state = core::array::from_fn(|i| values.map(|v| v[i].coefficients()[0]));
        for x in &mut state[15] {
            *x += LEAF16;
        }
        Poseidon2::permute_x4(&mut state);
        return Ok(core::array::from_fn(|l| {
            core::array::from_fn(|i| state[i][l] + values[l][i].coefficients()[0])
        }));
    }
    let blocks = lanes.div_ceil(12);
    #[cfg(feature = "metrics")]
    LEAVES.set(LEAVES.get().wrapping_add((4 * blocks) as u64));
    let mut s = [[Fp::ZERO; 4]; 16];
    for i in 0..4 {
        s[12 + i] = [LEAF[i]; 4];
    }

    let mut digest = [[Fp::ZERO; 4]; 4];
    for block in 0..blocks {
        for (i, slot) in s[..12].iter_mut().enumerate() {
            let pos = block * 12 + i;
            *slot = if pos < lanes {
                values.map(|v| v[pos / T::DEGREE].coefficients()[pos % T::DEGREE])
            } else {
                [Fp::ZERO; 4]
            };
        }
        digest.copy_from_slice(&s[..4]);
        Poseidon2::permute_x4(&mut s);
    }
    Ok(core::array::from_fn(|l| {
        core::array::from_fn(|i| s[i][l] + digest[i][l])
    }))
}

/// Compress four ordered digests in one permutation.
#[must_use]
pub fn node(children: [Digest; 4]) -> Digest {
    #[cfg(feature = "metrics")]
    PARENTS.set(PARENTS.get().wrapping_add(1));
    let mut s = core::array::from_fn(|i| children[i / 4][i % 4]);
    s[15] += NODE;
    Poseidon2::permute(&mut s);
    core::array::from_fn(|i| s[i] + children[0][i])
}

/// Compress four independent quaternary parent nodes simultaneously.
#[must_use]
pub fn node_x4(children: [[Digest; 4]; 4]) -> [Digest; 4] {
    #[cfg(feature = "metrics")]
    PARENTS.set(PARENTS.get().wrapping_add(4));
    let mut s = core::array::from_fn(|i| core::array::from_fn(|l| children[l][i / 4][i % 4]));
    for x in &mut s[15] {
        *x += NODE;
    }
    Poseidon2::permute_x4(&mut s);
    core::array::from_fn(|l| core::array::from_fn(|i| s[i][l] + children[l][0][i]))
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
    /// Number of four-way levels.
    pub height: u32,
    /// Full commitment.
    pub root: Digest,
}
impl Tree {
    /// Verify full field payloads and a canonical sibling stream.
    /// # Errors
    /// Rejects malformed paths, scratch shortages and root mismatches.
    pub fn verify<T: Element>(
        self,
        indices: &[u64],
        payloads: &[&[T]],
        siblings: &[Digest],
        scratch: &mut [Scratch],
    ) -> Result<()> {
        if indices.len() != payloads.len() {
            return Err(Error::PayloadCount);
        }
        self.authenticate(
            indices,
            |i| leaf(indices[i], payloads[i]),
            siblings.iter().copied().map(Ok),
            scratch,
        )
    }

    /// Authenticate pre-hashed leaves against canonical big-endian siblings.
    /// The path binds each index.
    /// # Errors
    /// Rejects malformed paths, scratch shortages and root mismatches.
    pub fn verify_encoded(
        self,
        indices: &[u64],
        leaves: &[Digest],
        siblings: &[[u8; 32]],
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
        for _ in 0..self.height {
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
                    digest: node(children),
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
#[derive(Clone)]
pub struct Poseidon2Merkle4 {
    root: Digest,
    leaves: u64,
    levels: std::sync::Arc<Levels>,
}

#[cfg(feature = "prover")]
enum Levels {
    Resident(Vec<Vec<Digest>>),
    Spilled(std::sync::Mutex<std::fs::File>),
}

#[cfg(feature = "prover")]
impl Levels {
    fn get(&self, depth: u32, offset: u64, index: u64) -> Result<Digest> {
        use std::io::{Read, Seek, SeekFrom};
        match self {
            Self::Resident(levels) => {
                let i = usize::try_from(index).map_err(|_| Error::IndexOutOfBounds)?;
                Ok(levels[depth as usize][i])
            }
            Self::Spilled(file) => {
                // The tree has at most 2^32 leaves and fewer than twice as
                // many digests. Hold the cursor across both seek and read.
                let mut f = file.lock().map_err(|_| Error::ScratchIo)?;
                let mut bytes = [0; 32];
                f.seek(SeekFrom::Start((offset + index) * 32))
                    .and_then(|_| f.read_exact(&mut bytes))
                    .map_err(|_| Error::ScratchIo)?;
                decode(&bytes).ok_or(Error::DigestMismatch)
            }
        }
    }
}

#[cfg(feature = "prover")]
impl Poseidon2Merkle4 {
    /// Consume a power of four pre-hashed leaves.
    /// # Errors
    /// Rejects unsupported sizes.
    pub fn build(leaves: Vec<Digest>) -> Result<Self> {
        let count = leaves.len();
        Self::build_padded(leaves, count)
    }

    /// Extend a pre-hashed prefix with zero digests. Hash each wholly
    /// padded subtree once per height.
    /// # Errors
    /// Rejects oversized prefixes or a target other than a power of four.
    pub fn build_padded(mut leaves: Vec<Digest>, count: usize) -> Result<Self> {
        use rayon::prelude::*;
        if leaves.len() > count
            || !count.is_power_of_two()
            || count.trailing_zeros() > 32
            || !count.trailing_zeros().is_multiple_of(2)
        {
            return Err(Error::InvalidTreeSize);
        }
        let mut active = leaves.len();
        let mut pad = Digest::default();
        leaves.resize(count, pad);
        let bits = leaves.len().trailing_zeros();
        let mut levels = vec![leaves];
        for _ in 0..bits / 2 {
            let prev = levels.last().ok_or(Error::InvalidTreeSize)?;
            let next = if prev.len() >= 16 {
                // Fill the exact parent level directly, without per-job
                // vectors or concatenating a parallel flat_map.
                active = active.div_ceil(4);
                if active < prev.len() / 4 {
                    pad = node([pad; 4]);
                }
                let mut parents = vec![pad; prev.len() / 4];
                parents[..active.next_multiple_of(4)]
                    .as_chunks_mut::<4>()
                    .0
                    .par_iter_mut()
                    .zip(prev.as_chunks::<16>().0)
                    .with_min_len(64)
                    .for_each(|(dst, chunk)| {
                        *dst = node_x4(core::array::from_fn(|l| {
                            core::array::from_fn(|c| chunk[4 * l + c])
                        }));
                    });
                parents
            } else {
                prev.as_chunks::<4>()
                    .0
                    .par_iter()
                    .map(|&g| node(g))
                    .collect()
            };
            levels.push(next);
        }
        let root = levels.last().ok_or(Error::InvalidTreeSize)?[0];
        Ok(Self {
            root,
            leaves: 1 << bits,
            levels: Levels::Resident(levels).into(),
        })
    }

    /// Move the authentication levels to an anonymous file owned by this tree.
    /// The root stays resident. Clones share immutable levels, never reopened by name.
    ///
    /// # Errors
    /// Returns an error on creation, write or flush failure.
    pub fn spill(&mut self) -> Result<()> {
        use starkryoshka_transcript::poseidon2::encode;
        use std::io::{BufWriter, Write};
        let Levels::Resident(levels) = self.levels.as_ref() else {
            return Ok(());
        };
        let file = tempfile::tempfile().map_err(|_| Error::ScratchIo)?;
        let mut writer = BufWriter::with_capacity(1 << 20, file);
        for level in &levels[..levels.len() - 1] {
            for &digest in level {
                writer
                    .write_all(&encode(digest))
                    .map_err(|_| Error::ScratchIo)?;
            }
        }
        let file = writer.into_inner().map_err(|_| Error::ScratchIo)?;
        self.levels = Levels::Spilled(std::sync::Mutex::new(file)).into();
        Ok(())
    }

    /// Return the four-word root.
    #[must_use]
    pub fn root(&self) -> Digest {
        self.root
    }
    /// Emit missing children in level, parent and lane order.
    /// # Errors
    /// Rejects empty, unsorted, duplicate or out-of-range indices.
    pub fn open(&self, indices: &[u64]) -> Result<Vec<Digest>> {
        let height = self.leaves.trailing_zeros() / 2;
        validate(height, indices)?;
        let mut offset = 0;
        let mut active = indices.to_vec();
        let mut out = Vec::new();
        for depth in 0..height {
            let mut parents = Vec::new();
            for group in active.chunk_by(|a, b| a / 4 == b / 4) {
                let parent = group[0] / 4;
                parents.push(parent);
                for i in 4 * parent..4 * parent + 4 {
                    if !group.contains(&i) {
                        out.push(self.levels.get(depth, offset, i)?);
                    }
                }
            }
            offset += self.leaves >> (2 * depth);
            active = parents;
        }
        Ok(out)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn full_base_leaf_matches_tagged_permutation() -> Result<()> {
        let inputs: [[Fp; 16]; 4] =
            core::array::from_fn(|l| core::array::from_fn(|i| Fp::from_u64((31 * l + i) as u64)));
        let hashes = leaf_x4([0, 1, 2, 3], inputs.each_ref().map(<[_; 16]>::as_slice))?;
        for (input, digest) in inputs.iter().zip(hashes) {
            let mut state = *input;
            state[15] += Fp::from_u64(0x4c45_4146_0000_0002);
            Poseidon2::permute(&mut state);
            assert_eq!(digest, core::array::from_fn(|j| state[j] + input[j]));
            assert_eq!(digest, leaf(0, input)?);
        }
        Ok(())
    }

    #[test]
    fn compression_vector() {
        let children = core::array::from_fn(|i| {
            core::array::from_fn(|j| Fp::from_u64((4 * i + j + 1) as u64))
        });
        let expected =
            hex_literal::hex!("79b2125a4e5cf1cda45a3560f2a51d9f4f38889c493d2f1e6caf39801da336fa");
        assert_eq!(Some(node(children)), decode(&expected));
    }

    #[cfg(feature = "prover")]
    #[test]
    fn shared_paths_and_canonical_order() -> Result<()> {
        let values: Vec<_> = (0..64).map(|i| [Fp::from_u64(i); 7]).collect();
        let leaves = values
            .iter()
            .enumerate()
            .map(|(i, v)| leaf(i as u64, v))
            .collect::<Result<Vec<_>>>()?;
        let mut tree = Poseidon2Merkle4::build(leaves)?;
        let verifier = Tree {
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
        let resident = tree.clone();
        tree.spill()?;
        let spilled = tree.clone();
        drop(tree);
        assert_eq!(spilled.root(), verifier.root);
        assert_eq!(spilled.open(&ids)?, siblings);
        assert_eq!(resident.open(&ids)?, siblings);
        // Re-open a different path, including the very first sibling.
        let single = spilled.open(&[1])?;
        verifier.verify(&[1], &[&values[1]], &single, &mut [Scratch::default(); 1])?;
        if let Levels::Spilled(file) = spilled.levels.as_ref() {
            file.lock()
                .map_err(|_| Error::ScratchIo)?
                .set_len(1)
                .map_err(|_| Error::ScratchIo)?;
        }
        assert_eq!(spilled.open(&ids), Err(Error::ScratchIo));
        assert_eq!(resident.open(&ids)?, siblings);
        for invalid in [[0, 1, 1, 4, 63], [0, 3, 1, 4, 63]] {
            assert_eq!(check(&invalid, &siblings), Err(Error::InvalidOrder));
            assert_eq!(spilled.open(&invalid), Err(Error::InvalidOrder));
        }
        assert_eq!(check(&ids, &siblings[1..]), Err(Error::MissingSibling));
        siblings[0][1] += Fp::ONE;
        assert_eq!(check(&ids, &siblings), Err(Error::DigestMismatch));
        siblings[0][1] -= Fp::ONE;
        siblings.push(Digest::default());
        assert_eq!(check(&ids, &siblings), Err(Error::TrailingSibling));
        // A digest of children is not a leaf digest of the same lanes.
        let lanes: [Fp; 16] = core::array::from_fn(|i| Fp::from_u64(i as u64));
        let children = core::array::from_fn(|i| core::array::from_fn(|j| lanes[4 * i + j]));
        assert_ne!(leaf(0, &lanes)?, node(children));
        Ok(())
    }
}
