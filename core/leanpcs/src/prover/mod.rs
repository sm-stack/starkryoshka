//! Retain small base oracles. Large ones keep a Merkle tree over 256-row
//! tiles, so openings only finish and hash tiles containing queried rows.
use crate::{Duplex, E, HashSuite, PcsClaim, PcsError, schedule};
use alloc::{vec, vec::Vec};
use rayon::prelude::*;
use starkryoshka_leanvm_verifier::opening::{Merkle, Oracle, TILE_ROWS, Value, Writer, base_tiles, encode_rows};

/// A fresh table can only be opened once. In particular, an application
/// must never reuse its private masks for a second commitment.
///
/// ```compile_fail,E0382
/// use starkryoshka_leanpcs::{Poseidon2Goldilocks, E, prover::{Committed, open}};
/// fn twice(c:Committed<Poseidon2Goldilocks>,p:&[E]) {
///     let _ = open(c,p,E::ZERO);
///     let _ = open(c,p,E::ONE);
/// }
/// ```
pub struct Committed<H: HashSuite> {
    tree: Tree<H>,
}
impl<H: HashSuite> Committed<H> {
    pub fn root(&self) -> H::Root {
        self.tree.root()
    }
}

pub fn commit<H: HashSuite>(words: Vec<u64>) -> Result<Committed<H>, PcsError> {
    commit_with_limit(words, 25)
}

// Bound retained codewords to 256 MiB. An immutable public oracle can
// afford one more bit when the underlying table is at most 32 MiB.
fn commit_with_limit<H: HashSuite>(words: Vec<u64>, limit: usize) -> Result<Committed<H>, PcsError> {
    if !words.len().is_power_of_two() {
        return Err(PcsError::CommittedSize);
    }
    let n = words.len().ilog2() as usize;
    schedule::<H>(n)?;
    let mu = n - 6;
    let (encoded, hashes) = if n + H::LOG_INV_RATE <= limit {
        let mut rows = transpose::<H>(&words, H::LOG_INV_RATE);
        let tree = Merkle::<H::Sponge>::encode_base(&mut rows, mu);
        (Some(rows), tree.hashes)
    } else {
        let message = transpose::<H>(&words, 0);
        let mut rows = vec![0; message.len()];
        let count = (1 << (mu + H::LOG_INV_RATE)) / TILE_ROWS;
        let mut hashes = vec![H::Sponge::leaf(&[]); count];
        for coset in 0..1 << H::LOG_INV_RATE {
            copy(&mut rows, &message);
            hashes.par_extend(
                base_tiles(&mut rows, mu, coset, |_| true)
                    .map(|(_, tile)| Merkle::<H::Sponge>::build(tile, 64).hashes[1]),
            );
        }
        Merkle::<H::Sponge>::parents(&mut hashes);
        (None, hashes)
    };
    Ok(Committed {
        tree: Tree {
            data: words,
            width: 64,
            hashes,
            encoded,
        },
    })
}

/// The caller supplies the claimed evaluation. Release builds leave proof
/// verification to the recipient.
pub fn open<H: HashSuite>(committed: Committed<H>, point: &[E], value: E) -> Result<Vec<u8>, PcsError> {
    if committed.tree.data.len().ilog2() as usize != point.len() {
        return Err(PcsError::MultilinearSize);
    }
    let claim = PcsClaim::<H> {
        root: committed.root(),
        point: point.to_vec(),
        value,
    };
    let policy = schedule::<H>(point.len())?;
    let writer = Writer::new(H::claim_seed(&claim)?);
    let proof = writer.prove(&committed.tree.data, &[(point, E::ONE)], &committed.tree, &policy)?;
    drop(committed);
    #[cfg(any(test, debug_assertions))]
    crate::verify(&claim, &proof)?;
    Ok(proof)
}

fn copy(rows: &mut [u64], message: &[u64]) {
    const CHUNK: usize = 1 << 16;
    rows.par_chunks_mut(CHUNK)
        .zip(message.par_chunks(CHUNK))
        .for_each(|(dst, src)| dst.copy_from_slice(src));
}

fn transpose<H: HashSuite>(words: &[u64], rate: usize) -> Vec<u64> {
    let count = words.len() / 64;
    let mut rows = vec![0; words.len() << rate];
    rows[..words.len()]
        .par_chunks_exact_mut(64)
        .enumerate()
        .for_each(|(i, row)| {
            for (j, x) in row.iter_mut().enumerate() {
                *x = words[H::LEAF_ORDER.lane(j, 64) * count + i];
            }
        });
    rows
}

struct Tree<H: HashSuite> {
    // Original base words for width 64, encoded rows for the smaller extension oracles.
    data: Vec<u64>,
    encoded: Option<Vec<u64>>,
    width: usize,
    hashes: Vec<H::Root>,
}
fn send_row(row: &[u64], back: &mut Vec<u8>) {
    back.extend(row.iter().rev().flat_map(|x| x.to_be_bytes()));
}

impl<H: HashSuite> Oracle<H::Sponge> for Tree<H> {
    fn root(&self) -> H::Root {
        self.hashes[1]
    }
    fn extension(coefficients: &[Value], mu: usize, rate: usize) -> Result<Self, PcsError> {
        let width = 3 << 5;
        let mut data = vec![0; width << (mu + rate)];
        for (dst, v) in data.as_chunks_mut::<3>().0.iter_mut().zip(coefficients) {
            *dst = v.0;
        }
        encode_rows(&mut data, width, mu, 0);
        let hashes = Merkle::<H::Sponge>::build(&data, width).hashes;
        Ok(Self {
            data,
            width,
            hashes,
            encoded: None,
        })
    }
    fn open(&self, positions: &[usize], back: &mut Vec<u8>) -> Result<(), PcsError> {
        let mut active = positions.to_vec();
        active.sort_unstable();
        active.dedup();
        if self.width != 64 || self.encoded.is_some() {
            let rows = self.encoded.as_deref().unwrap_or(&self.data);
            for &i in &active {
                send_row(&rows[i * self.width..][..self.width], back);
            }
            Merkle::<H::Sponge>::siblings(&self.hashes, active, back);
            return Ok(());
        }
        let size = self.data.len() / 64;
        let mu = size.ilog2() as usize;
        let message = transpose::<H>(&self.data, 0);
        let mut rows = vec![0; message.len()];
        let mut levels = vec![Vec::new(); TILE_ROWS.ilog2() as usize];
        let mut top = Vec::new();
        // Rows precede siblings. Preserve height-major, then position-major
        // order across tile and coset boundaries, even for duplicate queries.
        for group in active.chunk_by(|a, b| a / size == b / size) {
            let coset = group[0] / size;
            let first = coset * (size / TILE_ROWS);
            let groups: Vec<_> = group.chunk_by(|a, b| a / TILE_ROWS == b / TILE_ROWS).collect();
            let tile_id = |part: &&[usize]| part[0] / TILE_ROWS - first;
            copy(&mut rows, &message);
            let tiles: Vec<_> = base_tiles(&mut rows, mu, coset, |i| {
                groups.binary_search_by_key(&i, tile_id).is_ok()
            })
            .map(|(i, tile)| (i, Merkle::<H::Sponge>::build(tile, 64)))
            .collect();
            for (i, tree) in tiles {
                let tile = first + i;
                top.push(tile);
                let part = groups[groups
                    .binary_search_by_key(&i, tile_id)
                    .map_err(|_| PcsError::WhirShape)?];
                for &j in part {
                    send_row(&rows[j % size * 64..][..64], back);
                }
                let mut nodes: Vec<_> = part.iter().map(|j| j % TILE_ROWS + TILE_ROWS).collect();
                for level in &mut levels {
                    for &j in &nodes {
                        if nodes.binary_search(&(j ^ 1)).is_err() {
                            level.extend(H::Sponge::encode(tree.hashes[j ^ 1]).as_ref().iter().rev().copied());
                        }
                    }
                    for j in &mut nodes {
                        *j /= 2;
                    }
                    nodes.dedup();
                }
            }
        }
        for level in levels {
            back.extend(level);
        }
        Merkle::<H::Sponge>::siblings(&self.hashes, top, back);
        Ok(())
    }
}

/// Reusable commitment for a completely public, immutable table.
/// There is deliberately no conversion from a one-shot commitment.
pub struct PublicTable<H: HashSuite>(Committed<H>);

impl<H: HashSuite> PublicTable<H> {
    pub fn new(words: Vec<u64>) -> Result<Self, PcsError> {
        let limit = if words.len() <= 1 << 22 { 26 } else { 25 };
        commit_with_limit(words, limit).map(Self)
    }

    pub fn root(&self) -> H::Root {
        self.0.root()
    }

    pub fn words(&self) -> &[u64] {
        &self.0.tree.data
    }

    pub fn open(&self, claim: &PcsClaim<H>) -> Result<Vec<u8>, PcsError> {
        if claim.root != self.root() {
            return Err(PcsError::MerkleRootMismatch);
        }
        if self.words().len().ilog2() as usize != claim.n() {
            return Err(PcsError::MultilinearSize);
        }
        let policy = schedule::<H>(claim.n())?;
        let writer = Writer::new(H::claim_seed(claim)?);
        let proof = writer.prove(self.words(), &[(&claim.point, E::ONE)], &self.0.tree, &policy)?;
        #[cfg(any(test, debug_assertions))]
        crate::verify(claim, &proof)?;
        Ok(proof)
    }
}

pub use starkryoshka_leanvm_verifier::opening::OpeningView;

/// Consume the private commitment and borrow the reusable public one.
/// The returned view is derived during proving and never sent on the wire.
pub fn open_batched<H: HashSuite>(
    private: Committed<H>,
    public: &PublicTable<H>,
    claims: [&PcsClaim<H>; 2],
) -> Result<(Vec<u8>, OpeningView), PcsError> {
    let [a, b] = claims;
    if a.root != private.root() || b.root != public.root() {
        return Err(PcsError::MerkleRootMismatch);
    }
    if a.n() != private.tree.data.len().ilog2() as usize || b.n() != public.words().len().ilog2() as usize {
        return Err(PcsError::MultilinearSize);
    }
    let policy = schedule::<H>(a.n())?;
    let writer = Writer::new(crate::verify::batch_seed(claims)?);
    let result = writer.prove_batched(
        [(&private.tree.data, &private.tree), (public.words(), &public.0.tree)],
        [&a.point, &b.point],
        &policy,
    )?;
    drop(private);
    #[cfg(any(test, debug_assertions))]
    crate::verify_batched(claims, &result.0)?;
    Ok(result)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn compare_oracles<H: HashSuite>() -> Result<(), PcsError> {
        let words: Vec<u64> = (0..1_u64 << 16)
            .map(|i| i.wrapping_mul(0xacc3_190a_4092_45c7))
            .collect();
        let mut reference = transpose::<H>(&words, H::LOG_INV_RATE);
        encode_rows(&mut reference, 64, 10, 0);
        let hashes = Merkle::<H::Sponge>::build(&reference, 64).hashes;
        let retained = commit::<H>(words.clone())?;
        assert_eq!(retained.tree.encoded.as_deref(), Some(reference.as_slice()));
        assert_eq!(retained.tree.hashes, hashes);
        let streamed = commit_with_limit::<H>(words, 0)?;
        assert_eq!(streamed.root(), retained.root());
        assert!(streamed.tree.encoded.is_none());

        // Exercise every coset, duplicate positions, adjacent siblings,
        // non-adjacent tiles, and both sides of the coset boundary.
        let end = reference.len() / 64;
        let spread: Vec<_> = (0..end).step_by(37).rev().collect();
        for queries in [&spread[..], &[end - 1, 1, 0, 255, 256, 256, 1023, 1024], &[end - 1]] {
            let mut expected = Vec::new();
            let mut actual = Vec::new();
            retained.tree.open(queries, &mut expected)?;
            streamed.tree.open(queries, &mut actual)?;
            assert_eq!(actual, expected);
        }
        Ok(())
    }

    #[test]
    fn tiled_commitments_and_multiproofs_match() -> Result<(), PcsError> {
        compare_oracles::<crate::Poseidon2Goldilocks>()?;
        compare_oracles::<crate::Poseidon2Rate4>()?;
        #[cfg(feature = "shake")]
        compare_oracles::<crate::Shake256_320>()?;
        Ok(())
    }
}
