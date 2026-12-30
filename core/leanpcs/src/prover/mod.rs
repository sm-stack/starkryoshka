//! Retain small base oracles for opening. For large tables stream one
//! coset at a time and regenerate queried cosets after the work challenge.
use crate::{Duplex, E, HashSuite, PcsClaim, PcsError, schedule, verify};
use alloc::{vec, vec::Vec};
use rayon::prelude::*;
use starkryoshka_leanvm_verifier::opening::{Merkle, Oracle, Value, Writer, encode_rows};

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
    if !words.len().is_power_of_two() {
        return Err(PcsError::CommittedSize);
    }
    let n = words.len().ilog2() as usize;
    schedule::<H>(n)?;
    // Bound retained codewords to 64 MiB per commitment. Encoding all
    // cosets at offset zero also shares the transpose and FFT setup.
    if n + H::LOG_INV_RATE <= 23 {
        let rows = encode::<H>(&words, 0, H::LOG_INV_RATE);
        let hashes = Merkle::<H::Sponge>::build(&rows, 64).hashes;
        return Ok(Committed {
            tree: Tree {
                data: words,
                width: 64,
                hashes,
                encoded: Some(rows),
            },
        });
    }
    let mut roots = Vec::new();
    for i in 0..1 << H::LOG_INV_RATE {
        let rows = encode::<H>(&words, i, 0);
        roots.push(Merkle::<H::Sponge>::build(&rows, 64).hashes[1]);
    }
    let mut hashes = vec![roots[0]; roots.len()];
    hashes.extend(roots);
    Merkle::<H::Sponge>::parents(&mut hashes);
    Ok(Committed {
        tree: Tree {
            encoded: None,
            data: words,
            width: 64,
            hashes,
        },
    })
}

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
    verify(&claim, &proof)?;
    Ok(proof)
}

fn encode<H: HashSuite>(words: &[u64], index: usize, rate: usize) -> Vec<u64> {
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
    encode_rows(&mut rows, 64, count.ilog2() as usize, index);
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
        let mut levels = vec![Vec::new(); size.ilog2() as usize];
        let mut top = Vec::new();
        // The wire is ordered by height first and position second. Buffer
        // only the missing siblings, never a complete second coset.
        for group in active.chunk_by(|a, b| a / size == b / size) {
            let index = group[0] / size;
            top.push(index);
            let rows = encode::<H>(&self.data, index, 0);
            let tree = Merkle::<H::Sponge>::build(&rows, 64);
            let mut nodes: Vec<_> = group.iter().map(|i| i % size + size).collect();
            for &i in &nodes {
                send_row(&rows[(i - size) * 64..][..64], back);
            }
            for level in &mut levels {
                for &i in &nodes {
                    if nodes.binary_search(&(i ^ 1)).is_err() {
                        level.extend(H::Sponge::encode(tree.hashes[i ^ 1]).as_ref().iter().rev().copied());
                    }
                }
                for i in &mut nodes {
                    *i /= 2;
                }
                nodes.dedup();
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
        commit(words).map(Self)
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
        verify(claim, &proof)?;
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
    let policy = schedule::<H>(a.n())?;
    let writer = Writer::new(crate::verify::batch_seed(claims)?);
    let result = writer.prove_batched(
        [(&private.tree.data, &private.tree), (public.words(), &public.0.tree)],
        [&a.point, &b.point],
        &policy,
    )?;
    drop(private);
    crate::verify_batched(claims, &result.0)?;
    Ok(result)
}
