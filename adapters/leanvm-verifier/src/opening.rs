//! Independent opening of the two remaining claims on the guest bytecode.
//! The first six folds select the high six (lane) bits. All other
//! coefficients are LSB first in the additive novel basis.
use crate::{
    BytecodeClaim, E, K, VerifierError, derive_config,
    hash::{Digest, keccak_hash},
    multilinear::eq_eval,
    require,
    sponge::{Duplex, OuterDigest, Sponge, digest_words},
    transcript::Transcript,
    whir::{Subspace, WhirConfig, verify_config},
};
#[cfg(test)]
use crate::{
    field::{base_mul, extension_product},
    sponge::{hash_pair, leaves},
};
use alloc::{boxed::Box, vec, vec::Vec};
use rayon::prelude::*;
use starkryoshka_prover_isa::Wide;
use starkryoshka_transcript::poseidon2::encode;

pub const QUERIES: [usize; 4] = [66, 38, 26, 21];
const N: usize = 23;
const WIDTH: usize = 64;
const LABEL: &[u8] = b"starkryoshka/leanvm/bytecode/v2";

fn config() -> Result<WhirConfig, VerifierError> {
    let mut policy = derive_config(N, 4)?;
    policy.queries = &QUERIES;
    Ok(policy)
}

fn header(iv: &[u8; 32], root: OuterDigest, claims: &[BytecodeClaim; 2]) -> Result<(Digest, Vec<E>), VerifierError> {
    let mut inputs = Vec::new();
    let [a, b, c, d] = digest_words(root);
    inputs.extend([E::new(a, b, 0), E::new(c, d, 0)]);
    for claim in claims {
        require(claim.point.len() == N, VerifierError::BytecodeShape)?;
        inputs.extend(&claim.point);
        inputs.push(claim.value);
    }
    let mut label = LABEL.to_vec();
    label.extend(iv);
    Ok((keccak_hash(&label), inputs))
}

/// Check the separate opening at the trusted root.
///
/// # Errors
/// Rejects malformed, unconsumed or invalid openings of either claim.
pub fn verify(
    iv: &[u8; 32],
    root: OuterDigest,
    claims: &[BytecodeClaim; 2],
    proof: &[u8],
) -> Result<(), VerifierError> {
    let (domain, inputs) = header(iv, root, claims)?;
    let mut transcript = Transcript::new(proof, domain, Digest([0; 32]));
    for x in inputs {
        transcript.observe(x);
    }
    let mix = transcript.sample();
    let target = claims[0].value + mix * claims[1].value;
    let basis = |point: &[E]| Ok(eq_eval(point, &claims[0].point)? + mix * eq_eval(point, &claims[1].point)?);
    verify_config(&mut transcript, N, WIDTH, target, root, &basis, &config()?)?;
    transcript.finish()
}

// No witness origins or counting hooks on generator intermediates.
#[derive(Clone, Copy, Default)]
pub struct Value(pub [u64; 3]);
impl Value {
    fn scalar(self) -> E {
        let [a, b, c] = self.0;
        E::new(a, b, c)
    }
    fn xor(self, other: Self) -> Self {
        Self(core::array::from_fn(|i| self.0[i] ^ other.0[i]))
    }
    fn scale(self, k: u64) -> Self {
        Self(Wide::scaled(self.0, k).reduce())
    }
    fn product(self, other: Self) -> Self {
        Self(Wide::product(self.0, other.0).reduce())
    }
}

// Multiplication by a twist is binary linear. Build tables by doubling the
// basis modulo x^64+x^4+x^3+x+1, then XOR the independent contributions.
fn butterflies<const STRIDE: usize, const DIGITS: usize>(block: &mut [u64], mut twist: u64, width: usize) {
    let mut table = [[0u64; STRIDE]; DIGITS];
    for row in &mut table {
        let mut n = 1;
        while n < STRIDE {
            for i in 0..n {
                row[n + i] = row[i] ^ twist;
            }
            twist = (twist << 1) ^ (0x1b * (twist >> 63));
            n *= 2;
        }
    }
    let (lo, hi) = block.split_at_mut(block.len() / 2);
    for (a, b) in lo.chunks_exact_mut(width).zip(hi.chunks_exact_mut(width)) {
        for (x, y) in a.iter_mut().zip(b) {
            let mut v = *y;
            for row in &table {
                *x ^= row[usize::from(v.to_le_bytes()[0]) & (STRIDE - 1)];
                v >>= STRIDE.trailing_zeros();
            }
            *y ^= *x;
        }
    }
}

const TILE_BITS: usize = 8;
/// A base tile occupies 128 KiB at 64 lanes per row.
pub const TILE_ROWS: usize = 1 << TILE_BITS;

/// Encode whole consecutive cosets, beginning at the given coset number.
/// Rows are interleaved and every lane is active, including leanPCS partner lanes.
pub fn encode_rows(values: &mut [u64], width: usize, mu: usize, coset: usize) {
    let finish = encode_high(values, width, mu, coset, &|_| true);
    values
        .par_chunks_exact_mut(width << mu.min(TILE_BITS))
        .enumerate()
        .for_each(|(tile, rows)| finish(tile, rows));
}

// The high layers mix tiles. Once complete, each low transform is
// independent and can run immediately before its consumer on the same core.
// A block without included tiles feeds none of them and stays unfinished.
fn encode_high(
    values: &mut [u64],
    width: usize,
    mu: usize,
    coset: usize,
    include: &(dyn Fn(core::ops::Range<usize>) -> bool + Sync),
) -> impl Fn(usize, &mut [u64]) + Sync + Send + use<> {
    let depth = (values.len() / width).trailing_zeros() as usize;
    let subspace = Subspace::new(mu);
    let offset = coset << mu;
    let top = offset + (1usize << depth) - 1;
    let basis: Vec<_> = (0..depth.max(usize::BITS as usize - top.leading_zeros() as usize))
        .map(|i| subspace.at(K(1 << i)))
        .collect();
    let (first, others) = values.split_at_mut(width << mu);
    others
        .par_chunks_exact_mut(first.len())
        .for_each(|block| block.copy_from_slice(first));
    let apply = move |bit: usize, index: usize, block: &mut [u64]| {
        let mut twist = 0;
        let mut bits = index + (offset >> (bit + 1));
        while bits != 0 {
            twist ^= basis[bit + 1 + bits.trailing_zeros() as usize][bit].limb();
            bits &= bits - 1;
        }
        let (lo, hi) = block.split_at_mut(block.len() / 2);
        if starkryoshka_prover_isa::butterfly_pmull(lo, hi, twist) {
            return;
        }
        if bit < 4 {
            butterflies::<16, 16>(block, twist, width);
        } else {
            butterflies::<256, 8>(block, twist, width);
        }
    };
    // Finish the low layers without cycling the whole codeword through RAM.
    let low = mu.min(TILE_BITS);
    for bit in (low..mu).rev() {
        values
            .par_chunks_exact_mut(width << (bit + 1))
            .enumerate()
            .filter(|&(i, _)| {
                let tiles = 1 << (bit + 1 - low);
                include(i * tiles..(i + 1) * tiles)
            })
            .for_each(|(i, block)| apply(bit, i, block));
    }
    move |tile, values| {
        for bit in (0..low).rev() {
            for (i, block) in values.chunks_exact_mut(width << (bit + 1)).enumerate() {
                apply(bit, (tile << (low - bit - 1)) + i, block);
            }
        }
    }
}

/// Encode only the requested low subtrees of a streamed 64-lane coset.
/// Tile indices are relative to the coset. The caller consumes rows while hot.
pub fn base_tiles(
    values: &mut [u64],
    mu: usize,
    coset: usize,
    include: impl Fn(usize) -> bool + Sync + Send,
) -> impl ParallelIterator<Item = (usize, &[u64])> {
    let finish = encode_high(values, WIDTH, mu, coset, &|mut tiles| tiles.any(&include));
    values
        .par_chunks_exact_mut(WIDTH * TILE_ROWS)
        .enumerate()
        .filter_map(move |(i, rows)| {
            if !include(i) {
                return None;
            }
            finish(i, rows);
            Some((i, &*rows))
        })
}

/// Optional witness-only engine for the encoded guest rows and work search.
pub trait Accelerator: Send + Sync {
    /// Encode an unreplicated message and retain the resulting binary tree.
    /// The normalized basis is flattened in [depth][mu] order.
    /// # Errors
    /// Propagates device failures.
    fn encode_tree(
        &self,
        _message: &[u64],
        _width: usize,
        _mu: usize,
        _basis: &[u64],
    ) -> Result<Option<Box<dyn Resident>>, VerifierError> {
        Ok(None)
    }

    /// The rows contain raw binary words, including the partial final pack.
    /// # Errors
    /// Propagates backend failures.
    fn tree(&self, rows: &[u64], width: usize) -> Result<Option<Box<dyn Resident>>, VerifierError>;
    /// First valid u64 nonce, or None for scalar fallback.
    /// # Errors
    /// Propagates backend failures.
    fn grind(&self, capacity: OuterDigest, mask: u64) -> Result<Option<u64>, VerifierError>;
}

/// A complete encoded tree, including the raw binary rows.
pub trait Resident: Send + Sync {
    /// Gather rows in the requested order, before lane reversal.
    /// # Errors
    /// Rejects invalid indices and propagates transfer failures.
    fn rows(&self, sorted_unique: &[usize]) -> Result<Vec<u64>, VerifierError>;
    fn root(&self) -> OuterDigest;
    /// Missing children in ascending order within each level, bottom up.
    /// # Errors
    /// Propagates backend failures.
    fn siblings(&self, sorted_unique: &[usize]) -> Result<Vec<OuterDigest>, VerifierError>;
}

pub static ACCELERATOR: std::sync::OnceLock<Box<dyn Accelerator>> = std::sync::OnceLock::new();

struct Tree {
    width: usize,
    table: Vec<u64>,
    hashes: Vec<OuterDigest>,
    resident: Option<Box<dyn Resident>>,
}

impl Tree {
    fn guest(words: &[u64]) -> Result<Self, VerifierError> {
        let mut table = vec![0; words.len()];
        table[..words.len()]
            .par_chunks_exact_mut(WIDTH)
            .enumerate()
            .for_each(|(i, row)| {
                for (j, v) in row.iter_mut().rev().enumerate() {
                    *v = words[(j << (N - 6)) + i];
                }
            });
        Self::build(table, WIDTH, N - 6, 4)
    }

    fn extension(coefficients: &[Value], mu: usize, rate: usize) -> Result<Self, VerifierError> {
        let mut table = vec![0; 48 << mu];
        for (word, value) in table.as_chunks_mut::<3>().0.iter_mut().zip(coefficients) {
            *word = value.0;
        }
        Self::build(table, 48, mu, rate)
    }

    fn build(mut table: Vec<u64>, width: usize, mu: usize, rate: usize) -> Result<Self, VerifierError> {
        let len = 1usize << (mu + rate);
        if let Some(a) = ACCELERATOR.get() {
            let space = Subspace::new(mu);
            let basis: Vec<_> = (0..mu + rate)
                .flat_map(|i| space.at(K(1 << i)).into_iter().take(mu).map(K::limb))
                .collect();
            if let Some(tree) = a.encode_tree(&table, width, mu, &basis)? {
                return Ok(Self {
                    width,
                    table: Vec::new(),
                    hashes: Vec::new(),
                    resident: Some(tree),
                });
            }
        }
        table.resize(len * width, 0);
        encode_rows(&mut table, width, mu, 0);
        if let Some(a) = ACCELERATOR.get()
            && let Some(tree) = a.tree(&table, width)?
        {
            return Ok(Self {
                width,
                table: Vec::new(),
                hashes: Vec::new(),
                resident: Some(tree),
            });
        }
        let hashes = Merkle::<Sponge>::build(&table, width).hashes;
        Ok(Self {
            width,
            table,
            hashes,
            resident: None,
        })
    }
    fn root(&self) -> OuterDigest {
        self.resident
            .as_ref()
            .map_or_else(|| self.hashes[1], |tree| tree.root())
    }
    fn open(&self, positions: &[usize], back: &mut Vec<u8>) -> Result<(), VerifierError> {
        let mut active = positions.to_vec();
        active.sort_unstable();
        active.dedup();
        let gathered = self.resident.as_ref().map(|t| t.rows(&active)).transpose()?;
        if let Some(rows) = &gathered {
            require(rows.len() == active.len() * self.width, VerifierError::BytecodeShape)?;
        }
        for (j, &i) in active.iter().enumerate() {
            let (table, index) = gathered.as_ref().map_or((&self.table, i), |rows| (rows, j));
            for x in table[index * self.width..(index + 1) * self.width].iter().rev() {
                back.extend(x.to_be_bytes());
            }
        }
        if let Some(tree) = &self.resident {
            for d in tree.siblings(&active)? {
                back.extend(encode(d).into_iter().rev());
            }
            return Ok(());
        }
        Merkle::<Sponge>::siblings(&self.hashes, active, back);
        Ok(())
    }
}

/// Heap-ordered binary tree over interleaved encoded rows.
pub struct Merkle<S: Duplex> {
    pub hashes: Vec<S::Root>,
}
impl<S: Duplex> Merkle<S> {
    /// Encode a complete base oracle and hash the final tiles before eviction.
    pub fn encode_base(table: &mut [u64], mu: usize) -> Self {
        let len = table.len() / WIDTH;
        let finish = encode_high(table, WIDTH, mu, 0, &|_| true);
        let mut hashes = vec![S::leaf(&[]); 2 * len];
        let rows = 1 << mu.min(TILE_BITS);
        table
            .par_chunks_exact_mut(WIDTH * rows)
            .zip(hashes[len..].par_chunks_exact_mut(rows))
            .enumerate()
            .for_each(|(tile, (values, leaves))| {
                finish(tile, values);
                Self::hash_rows(values, WIDTH, leaves);
            });
        Self::parents(&mut hashes);
        Self { hashes }
    }

    fn hash_rows(rows: &[u64], width: usize, leaves: &mut [S::Root]) {
        let (wide, rest) = leaves.as_chunks_mut::<8>();
        for (out, input) in wide.iter_mut().zip(rows.chunks_exact(8 * width)) {
            *out = S::leaves_x8(input, width);
        }
        let tail = &rows[8 * width * wide.len()..];
        for (out, input) in rest.as_chunks_mut::<4>().0.iter_mut().zip(tail.chunks_exact(4 * width)) {
            *out = S::leaves(input, width);
        }
    }

    pub fn build(table: &[u64], width: usize) -> Self {
        let len = table.len() / width;
        let mut hashes = vec![S::leaf(&[]); 2 * len];
        if len <= TILE_ROWS {
            Self::hash_rows(table, width, &mut hashes[len..]);
        } else {
            hashes[len..]
                .par_chunks_mut(TILE_ROWS)
                .zip(table.par_chunks(width * TILE_ROWS))
                .for_each(|(out, rows)| Self::hash_rows(rows, width, out));
        }
        Self::parents(&mut hashes);
        Self { hashes }
    }
    pub fn parents(hashes: &mut [S::Root]) {
        fn level<S: Duplex>(parents: &mut [S::Root], children: &[S::Root]) {
            for (dst, input) in parents
                .as_chunks_mut::<8>()
                .0
                .iter_mut()
                .zip(children.as_chunks::<16>().0)
            {
                *dst = S::pairs_x8(input);
            }
        }
        let mut n = hashes.len() / 4;
        while n >= 8 {
            let (parents, children) = hashes.split_at_mut(2 * n);
            if n < TILE_ROWS {
                level::<S>(&mut parents[n..], children);
            } else {
                parents[n..]
                    .par_chunks_mut(TILE_ROWS / 4)
                    .zip(children.par_chunks(TILE_ROWS / 2))
                    .for_each(|(dst, input)| level::<S>(dst, input));
            }
            n /= 2;
        }
        for i in (1..(hashes.len() / 2).min(8)).rev() {
            hashes[i] = S::pair(hashes[2 * i], hashes[2 * i + 1]);
        }
    }
    pub fn siblings(hashes: &[S::Root], mut active: Vec<usize>, back: &mut Vec<u8>) {
        for i in &mut active {
            *i += hashes.len() / 2;
        }
        while active[0] != 1 {
            for &i in &active {
                if active.binary_search(&(i ^ 1)).is_err() {
                    back.extend(S::encode(hashes[i ^ 1]).as_ref().iter().rev());
                }
            }
            for i in &mut active {
                *i /= 2;
            }
            active.dedup();
        }
    }
}
/// The opening writer only needs the root and a multiproof from each oracle.
pub trait Oracle<S: Duplex>: Sized {
    fn root(&self) -> S::Root;
    /// # Errors
    /// Backend failure.
    fn open(&self, positions: &[usize], back: &mut Vec<u8>) -> Result<(), VerifierError>;
    /// # Errors
    /// Backend failure.
    fn extension(coefficients: &[Value], mu: usize, rate: usize) -> Result<Self, VerifierError>;
}
impl Oracle<Sponge> for Tree {
    fn root(&self) -> OuterDigest {
        self.root()
    }
    fn open(&self, p: &[usize], b: &mut Vec<u8>) -> Result<(), VerifierError> {
        self.open(p, b)
    }
    fn extension(v: &[Value], mu: usize, rate: usize) -> Result<Self, VerifierError> {
        Self::extension(v, mu, rate)
    }
}
pub struct Writer<S: Duplex = Sponge> {
    sponge: S,
    front: Vec<u8>,
    back: Vec<u8>,
}
impl<S: Duplex> Writer<S> {
    pub fn new(sponge: S) -> Self {
        Self {
            sponge,
            front: Vec::new(),
            back: Vec::new(),
        }
    }
    fn scalar(&mut self, x: E) {
        self.front.extend(x.to_bytes());
        self.sponge.observe(x);
    }
    fn root(&mut self, root: S::Root) {
        self.front.extend(S::encode(root).as_ref());
        self.front.resize(self.front.len() + S::ROOT_PADDING, 0);
        self.sponge.observe_root(root);
    }
    fn grind(&mut self, bits: u32) -> Result<(), VerifierError> {
        if bits != 0 {
            let nonce = self
                .sponge
                .grind((1u64 << bits) - 1)
                .ok_or(VerifierError::GrindingNonce)?;
            self.front.extend(nonce.to_bytes());
        }
        Ok(())
    }
    fn queries(&mut self, depth: usize, count: usize, bits: u32) -> Result<Vec<usize>, VerifierError> {
        self.grind(bits)?;
        let mut queries = Vec::with_capacity(count);
        while queries.len() < count {
            let words = self.sponge.sample().limbs();
            for j in 0..(192 / depth).min(count - queries.len()) {
                let index = crate::whir::position(words, j * depth, depth);
                queries.push(usize::try_from(index.limb()).map_err(|_| VerifierError::WhirShape)?);
            }
        }
        Ok(queries)
    }

    fn coin(&mut self, [c, q]: [Value; 2], bits: u32) -> Result<Value, VerifierError> {
        self.scalar(c.scalar());
        self.scalar(q.scalar());
        self.grind(bits)?;
        Ok(Value(self.sponge.sample().limbs()))
    }
    fn fold(&mut self, table: &mut Vec<Value>, weights: &mut Vec<Value>, bits: u32) -> Result<(), VerifierError> {
        let coin = self.coin(messages(table, weights), bits)?;
        fold(table, coin);
        fold(weights, coin);
        Ok(())
    }

    // Contract each row kernel once. For paired roots retain the two
    // K tables separately until the cross evaluations have been absorbed.
    fn lanes(
        &mut self,
        words: &[u64],
        claims: &[(&[E], E)],
        other: Option<&[u64]>,
        bits: u32,
        view: &mut OpeningView,
    ) -> Result<(Vec<Value>, Vec<Value>), VerifierError> {
        let rows = words.len() / 64;
        let mut terms: Vec<_> = claims
            .iter()
            .map(|&(at, scale)| {
                let (row, lane) = at.split_at(rows.ilog2() as usize);
                let weights = eq(row, Value(E::ONE.limbs()));
                (contract(words, &weights), eq(lane, Value(scale.limbs())), weights)
            })
            .collect();
        let gamma = if let Some(other) = other {
            let public = [contract(other, &terms[0].2), contract(other, &terms[1].2)];
            let evaluate = |col: &[Value], lane: &[Value]| {
                let mut sum = Wide::default();
                for (v, w) in col.iter().zip(lane) {
                    sum ^= Wide::product(v.0, w.0);
                }
                Value(sum.reduce()).scalar()
            };
            self.scalar(evaluate(&terms[1].0, &terms[1].1));
            self.scalar(evaluate(&public[0], &terms[0].1));
            let gamma = Value(self.sponge.sample().limbs());
            let eta = Value(self.sponge.sample().limbs());
            for ((col, _, _), extra) in terms.iter_mut().zip(public) {
                for (v, w) in col.iter_mut().zip(extra) {
                    *v = v.xor(gamma.product(w));
                }
            }
            for w in &mut terms[1].1 {
                *w = w.product(eta);
            }
            gamma
        } else {
            Value::default()
        };
        for r in &mut view.coins {
            let msg = terms
                .iter()
                .map(|(col, lane, _)| messages(col, lane))
                .fold(Default::default(), add_messages);
            let coin = self.coin(msg, bits)?;
            *r = coin.scalar();
            for (col, lane, _) in &mut terms {
                fold(col, coin);
                fold(lane, coin);
            }
        }
        let coeffs = eq(&view.coins, Value(E::ONE.limbs()));
        let scaled: Vec<_> = coeffs.iter().map(|&c| c.product(gamma)).collect();
        Ok((0..rows)
            .into_par_iter()
            .map(|i| {
                let mut v = Wide::default();
                let mut add = |coeffs: &[Value], words: &[u64]| {
                    for (c, col) in coeffs.iter().zip(words.chunks_exact(rows)) {
                        if col[i] != 0 {
                            v ^= Wide::scaled(c.0, col[i]);
                        }
                    }
                };
                add(&coeffs, words);
                if let Some(other) = other {
                    add(&scaled, other);
                }
                let mut w = Wide::default();
                for (_, lane, row) in &terms {
                    w ^= Wide::product(lane[0].0, row[i].0);
                }
                (Value(v.reduce()), Value(w.reduce()))
            })
            .unzip())
    }
}

fn contract(words: &[u64], weights: &[Value]) -> Vec<Value> {
    words
        .par_chunks_exact(weights.len())
        .map(|col| {
            let mut sum = Wide::default();
            for (&v, w) in col.iter().zip(weights) {
                if v != 0 {
                    sum ^= Wide::scaled(w.0, v);
                }
            }
            Value(sum.reduce())
        })
        .collect()
}

/// Public transcript coordinates used by application masking checks.
#[derive(Default)]
pub struct OpeningView {
    pub coins: [E; 6],
    pub queries: Vec<usize>,
}

fn add_messages(a: [Value; 2], b: [Value; 2]) -> [Value; 2] {
    [a[0].xor(b[0]), a[1].xor(b[1])]
}

fn messages(table: &[Value], weights: &[Value]) -> [Value; 2] {
    table
        .as_chunks::<2>()
        .0
        .par_iter()
        .zip(weights.as_chunks::<2>().0)
        .with_min_len(1024)
        .fold(<[Wide; 2]>::default, |mut sums, (&[a, b], &[c, d])| {
            sums[0] ^= Wide::product(a.0, c.0);
            sums[1] ^= Wide::product(a.xor(b).0, c.xor(d).0);
            sums
        })
        .map(|sums| sums.map(|v| Value(v.reduce())))
        .reduce(Default::default, add_messages)
}

fn fold(values: &mut Vec<Value>, coin: Value) {
    *values = values
        .as_chunks::<2>()
        .0
        .par_iter()
        .with_min_len(1024)
        .map(|&[a, b]| a.xor(coin.product(a.xor(b))))
        .collect();
}

fn eq(point: &[E], scalar: Value) -> Vec<Value> {
    let mut values = vec![Value::default(); 1 << point.len()];
    values[0] = scalar;
    for (bit, r) in point.iter().enumerate() {
        let (lo, hi) = values[..2 << bit].split_at_mut(1 << bit);
        let x = Value(r.limbs());
        lo.par_iter_mut().zip(hi).with_min_len(1024).for_each(|(a, b)| {
            *b = a.product(x);
            *a = a.xor(*b);
        });
    }
    values
}

fn glue(weights: &mut [Value], point: &[E], lambda: E, queries: &[usize]) {
    let lambda = Value(lambda.limbs());
    let subspace = Subspace::new(point.len());
    let mut power = lambda;
    let terms: Vec<_> = queries
        .iter()
        .map(|&index| {
            power = power.product(lambda);
            (power, subspace.at(K(index as u64)))
        })
        .collect();
    // Split by coefficient, not by query. A query-parallel reduction
    // needs two full columns per worker (192 MiB per worker at n28).
    let low = point.len().min(12);
    let tile = 1 << low;
    weights
        .par_chunks_exact_mut(tile)
        .enumerate()
        .for_each(|(index, chunk)| {
            let mut temp = vec![Value::default(); tile];
            for (scalar, basis) in &terms {
                let mut scale = *scalar;
                let mut bits = index;
                while bits != 0 {
                    scale = scale.scale(basis[low + bits.trailing_zeros() as usize].limb());
                    bits &= bits - 1;
                }
                temp[0] = scale;
                for (bit, v) in basis.iter().take(low).enumerate() {
                    let (lo, hi) = temp[..2 << bit].split_at_mut(1 << bit);
                    for (dst, src) in hi.iter_mut().zip(lo) {
                        *dst = src.scale(v.limb());
                    }
                }
                for (w, &v) in chunk.iter_mut().zip(&temp) {
                    *w = w.xor(v);
                }
            }
        });
    for (w, v) in weights.iter_mut().zip(eq(point, lambda)) {
        *w = w.xor(v);
    }
}

/// Generate the bytecode opening, retaining only adjacent trees. Callers
/// must supply the guest words corresponding to the registered IV.
///
/// # Errors
/// Rejects the wrong shape or a failed self-verification.
pub fn prove(
    words: &[u64],
    iv: &[u8; 32],
    claims: &[BytecodeClaim; 2],
) -> Result<(OuterDigest, Vec<u8>), VerifierError> {
    let pool = starkryoshka_transcript::prover_pool().map_err(|_| VerifierError::WhirShape)?;
    pool.install(|| generate(words, iv, claims, &level_zero(words, iv)?))
}

/// Immutable bytecode, validated IV and level-zero oracle for one guest.
pub struct Guest {
    words: Vec<u64>,
    iv: [u8; 32],
    tree: Tree,
}

impl Guest {
    /// Validate and encode the public program once.
    /// # Errors
    /// Rejects an invalid IV, shape, or failed commitment.
    pub fn new(words: Vec<u64>, iv: [u8; 32]) -> Result<Self, VerifierError> {
        let pool = starkryoshka_transcript::prover_pool().map_err(|_| VerifierError::WhirShape)?;
        let tree = pool.install(|| level_zero(&words, &iv))?;
        Ok(Self { words, iv, tree })
    }
    #[must_use]
    pub const fn iv(&self) -> &[u8; 32] {
        &self.iv
    }
    #[must_use]
    pub fn root(&self) -> OuterDigest {
        self.tree.root()
    }
    /// Generate a fresh opening. Only the first tree is shared.
    /// # Errors
    /// Rejects invalid claims or a failed opening.
    pub fn prove(&self, claims: &[BytecodeClaim; 2]) -> Result<Vec<u8>, VerifierError> {
        let pool = starkryoshka_transcript::prover_pool().map_err(|_| VerifierError::WhirShape)?;
        pool.install(|| generate(&self.words, &self.iv, claims, &self.tree))
            .map(|v| v.1)
    }
}

fn level_zero(words: &[u64], iv: &[u8; 32]) -> Result<Tree, VerifierError> {
    require(words.len() == 1 << N, VerifierError::BytecodeShape)?;
    require(
        crate::bytecode::validated_iv(words)?.0 == *iv,
        VerifierError::BytecodeShape,
    )?;
    Tree::guest(words)
}

fn generate(
    words: &[u64],
    iv: &[u8; 32],
    claims: &[BytecodeClaim; 2],
    first: &Tree,
) -> Result<(OuterDigest, Vec<u8>), VerifierError> {
    let policy = config()?;
    let root = first.root();
    let (domain, inputs) = header(iv, root, claims)?;
    let mut writer = Writer {
        sponge: Sponge::new(domain.words(), [0; 4]),
        front: Vec::new(),
        back: Vec::new(),
    };
    for x in inputs {
        writer.sponge.observe(x);
    }
    let mix = writer.sponge.sample();
    let bytes = writer.prove(
        words,
        &[(&claims[0].point, E::ONE), (&claims[1].point, mix)],
        first,
        &policy,
    )?;
    verify(iv, root, claims, &bytes)?;
    Ok((root, bytes))
}

impl<S: Duplex> Writer<S> {
    /// # Errors
    /// Rejects invalid dimensions, failed work search or an oracle error.
    pub fn prove<T: Oracle<S>>(
        self,
        words: &[u64],
        claims: &[(&[E], E)],
        first: &T,
        policy: &WhirConfig,
    ) -> Result<Vec<u8>, VerifierError> {
        self.chain(words, claims, first, None, policy).map(|pair| pair.0)
    }

    /// Open two same-size tables using one extension-field folding chain.
    /// # Errors
    /// Rejects invalid dimensions, failed work search or an oracle error.
    pub fn prove_batched<T: Oracle<S>>(
        self,
        tables: [(&[u64], &T); 2],
        points: [&[E]; 2],
        policy: &WhirConfig,
    ) -> Result<(Vec<u8>, OpeningView), VerifierError> {
        require(
            tables[0].0.len() == tables[1].0.len() && policy.folds.len() > 1,
            VerifierError::WhirShape,
        )?;
        self.chain(
            tables[0].0,
            &points.map(|p| (p, E::ONE)),
            tables[0].1,
            Some(tables[1]),
            policy,
        )
    }

    fn chain<T: Oracle<S>>(
        mut self,
        words: &[u64],
        claims: &[(&[E], E)],
        first: &T,
        other: Option<(&[u64], &T)>,
        policy: &WhirConfig,
    ) -> Result<(Vec<u8>, OpeningView), VerifierError> {
        require(
            words.len().is_power_of_two()
                && words.len() >= 64
                && policy.shape.initial_fold == 6
                && claims.iter().all(|(x, _)| x.len() == words.len().ilog2() as usize),
            VerifierError::WhirShape,
        )?;
        let mut current = None;
        let mut view = OpeningView::default();
        let (mut table, mut weights) =
            self.lanes(words, claims, other.map(|x| x.0), policy.fold_grind[0], &mut view)?;
        for (i, &k) in policy.folds.iter().enumerate() {
            for _ in 0..if i == 0 { 0 } else { k } {
                self.fold(&mut table, &mut weights, policy.fold_grind[i])?;
            }
            let tree = current.as_ref().unwrap_or(first);
            let mu = table.len().trailing_zeros() as usize;
            let depth = mu + policy.log_inv_rates[i];
            if i + 1 == policy.folds.len() {
                for &x in &table {
                    self.scalar(x.scalar());
                }
                let queries = self.queries(depth, policy.queries[i], policy.shape.grind)?;
                tree.open(&queries, &mut self.back)?;
                for _ in 0..mu {
                    self.fold(&mut table, &mut weights, 0)?;
                }
            } else {
                let next = T::extension(&table, mu - policy.folds[i + 1], policy.log_inv_rates[i + 1])?;
                self.root(next.root());
                let point: Vec<_> = (0..mu).map(|_| self.sponge.sample()).collect();
                let ood = table
                    .par_iter()
                    .zip(eq(&point, Value(E::ONE.limbs())))
                    .map(|(&v, w)| v.product(w))
                    .reduce(Value::default, Value::xor)
                    .scalar();
                self.scalar(ood);
                let queries = self.queries(depth, policy.queries[i], policy.shape.grind)?;
                tree.open(&queries, &mut self.back)?;
                let lambda = self.sponge.sample();
                glue(&mut weights, &point, lambda, &queries);
                if i == 0
                    && let Some((_, public)) = other
                {
                    public.open(&queries, &mut self.back)?;
                    view.queries = queries;
                }
                current = Some(next);
            }
        }
        self.front.extend(self.back.into_iter().rev());
        Ok((self.front, view))
    }
}

#[cfg(all(test, feature = "test-vectors"))]
#[test]
#[ignore = "generates the independent 2^23-word guest opening"]
fn generate_guest_opening() -> Result<(), VerifierError> {
    use crate::{AggregateProof, vectors};
    let (proof, claims) = if std::env::var_os("TRACK2_SECOND").is_some() {
        (vectors::SECOND_PROOF, vectors::SECOND_CLAIMS)
    } else {
        (vectors::PROOF, vectors::CLAIMS)
    };
    let claims = crate::AggregateClaims::from_bytes(claims).ok_or(VerifierError::BytecodeShape)?;
    let proof = AggregateProof::from_bytes(proof, N).ok_or(VerifierError::ProofExhausted)?;
    let reduced = proof.reduce(vectors::GUEST_IV, &claims)?;
    let (root, bytes) = prove(
        &vectors::guest_words().ok_or(VerifierError::BytecodeShape)?,
        vectors::GUEST_IV,
        &reduced,
    )?;
    std::println!("root {:?} proof {} bytes", encode(root), bytes.len());
    if let Some(file) = std::env::var_os("TRACK2_OPENING") {
        let mut record = encode(root).to_vec();
        record.extend(bytes);
        std::fs::write(file, record).map_err(|_| VerifierError::ProofExhausted)?;
    }
    Ok(())
}

#[test]
fn packed_guest_kernels_match_scalar() {
    use crate::sponge::hash_leaf;
    for width in [48, 64] {
        let rows: Vec<_> = (0..8 * width)
            .map(|i| (i as u64).wrapping_mul(0x91b4_fd31_5fac_0913))
            .collect();
        let hashes = leaves(&rows, width);
        for (row, digest) in rows.chunks_exact(width).zip(hashes) {
            assert_eq!(digest, hash_leaf(&row.iter().copied().map(K).collect::<Vec<_>>()));
        }
        let mut block = rows[..4 * width].to_vec();
        if width == 64 {
            for row in block.chunks_exact_mut(width) {
                row[..4].fill(0);
                row[52..].fill(0);
            }
        }
        let twist = 0xfee2_3064_5ad6_1234;
        let mut expected = block.clone();
        let (lo, hi) = expected.split_at_mut(2 * width);
        for (a, b) in lo.iter_mut().zip(hi) {
            *a ^= base_mul(twist, *b);
            *b ^= *a;
        }
        let mut other = block.clone();
        butterflies::<16, 16>(&mut block, twist, width);
        butterflies::<256, 8>(&mut other, twist, width);
        assert_eq!(block, expected);
        assert_eq!(other, expected);
    }
}

#[test]
fn binary_products_match_portable_kernels() {
    let edge = [0, 1, 1 << 63, u64::MAX, 0x5555_5555_5555_5555];
    for (offset, &k) in edge.iter().enumerate() {
        let mut rhs = edge;
        rhs.rotate_left(offset);
        let left = [edge[0], edge[2], edge[4]];
        let right = [rhs[1], rhs[2], rhs[3]];
        assert_eq!(Value(left).product(Value(right)).0, extension_product(left, right));
        assert_eq!(Value(right).scale(k).0, right.map(|x| base_mul(x, k)));
    }
}

// Evaluate each twist directly at the block origin. Check the portable
// tables on the same blocks even when the host dispatches to hardware.
#[cfg(test)]
fn scalar_tree(mut table: Vec<u64>, width: usize, mu: usize) -> Tree {
    let subspace = Subspace::new(mu);
    let size = width << mu;
    table.copy_within(..size, size);
    for bit in (0..mu).rev() {
        let rows = 2 << bit;
        for (i, block) in table.chunks_exact_mut(width * rows).enumerate() {
            let twist = subspace.at(K((i * rows) as u64))[bit].limb();
            let mut lookup = block.to_vec();
            if bit < 4 {
                butterflies::<16, 16>(&mut lookup, twist, width);
            } else {
                butterflies::<256, 8>(&mut lookup, twist, width);
            }
            let (lo, hi) = block.split_at_mut(block.len() / 2);
            for (a, b) in lo.iter_mut().zip(hi) {
                *a ^= base_mul(twist, *b);
                *b ^= *a;
            }
            assert_eq!(lookup, block);
        }
    }
    let len = table.len() / width;
    let mut hashes = vec![OuterDigest::default(); 2 * len];
    for (leaf, row) in hashes[len..].iter_mut().zip(table.chunks_exact(width)) {
        *leaf = crate::sponge::hash_leaf(&row.iter().copied().map(K).collect::<Vec<_>>());
    }
    for i in (1..len).rev() {
        hashes[i] = hash_pair(hashes[2 * i], hashes[2 * i + 1]);
    }
    Tree {
        width,
        table,
        hashes,
        resident: None,
    }
}

#[test]
fn guest_opening_matches_scalar_bytes() -> Result<(), VerifierError> {
    const MU: usize = 9; // Cross the eight-bit tile boundary.
    const WORK_BITS: u32 = 8;
    let writer = || Writer {
        sponge: Sponge::new([1, 2, 3, 4], [0; 4]),
        front: Vec::new(),
        back: Vec::new(),
    };
    let (mut fast, mut reference) = (writer(), writer());
    for width in [WIDTH, 48] {
        let mut rows = vec![0; width << (MU + 1)];
        for (i, x) in rows[..width << MU].iter_mut().enumerate() {
            if width != WIDTH || (4..52).contains(&(i % width)) {
                *x = (i as u64).wrapping_mul(0x91b4_fd31_5fac_0913);
            }
        }
        let tree = Tree::build(rows[..width << MU].to_vec(), width, MU, 1)?;
        let scalar = scalar_tree(rows, width, MU);
        assert_eq!(tree.table, scalar.table);
        assert_eq!(tree.hashes, scalar.hashes);
        for (w, t) in [(&mut fast, tree), (&mut reference, scalar)] {
            w.root(t.root());
            t.open(&[1023, 0, 513, 512, 513, 17], &mut w.back)?;
        }
    }
    assert_eq!(fast.back, reference.back);

    // Enough pairs for the parallel reduction and fold to split.
    let point: Vec<_> = (0..12).map(|i| E::new(i + 2, i * i, i + 5)).collect();
    let mut weights = crate::multilinear::eq_kernel(&point);
    let mut table: Vec<_> = (0..4096).map(|i| E::new(i, i * i, i + 1)).collect();
    let mut packed = table.iter().map(|v| Value(v.limbs())).collect();
    let mut basis = eq(&point, Value(E::ONE.limbs()));
    for _ in 0..2 {
        fast.fold(&mut packed, &mut basis, 0)?;
        let (mut constant, mut quadratic) = (E::ZERO, E::ZERO);
        for (&[a, b], &[c, d]) in table.as_chunks::<2>().0.iter().zip(weights.as_chunks::<2>().0) {
            constant += a * c;
            quadratic += (a + b) * (c + d);
        }
        reference.scalar(constant);
        reference.scalar(quadratic);
        let coin = reference.sponge.sample();
        for (values, actual) in [(&mut table, &packed), (&mut weights, &basis)] {
            *values = values
                .as_chunks::<2>()
                .0
                .iter()
                .map(|&[a, b]| a + coin * (a + b))
                .collect();
            assert_eq!(actual.len(), values.len());
            for (got, expected) in actual.iter().zip(values) {
                assert_eq!(got.scalar().to_bytes(), expected.to_bytes());
            }
        }
    }
    assert_eq!(fast.front, reference.front);

    // Leave an observation pending and check both the minimum nonce and
    // the saved challenge, through the next duplex.
    fast.sponge.observe(packed[0].scalar());
    reference.sponge.observe(table[0]);
    let nonce = fast
        .sponge
        .grind((1 << WORK_BITS) - 1)
        .ok_or(VerifierError::GrindingNonce)?;
    let (expected, mut sponge) = (0..4096)
        .find_map(|i| {
            let mut trial = reference.sponge.clone();
            let n = E::new(i, 0, 0);
            (trial.absorb_nonce(n).trailing_zeros() >= WORK_BITS).then_some((n, trial))
        })
        .ok_or(VerifierError::GrindingNonce)?;
    assert_eq!(nonce.to_bytes(), expected.to_bytes());
    for _ in 0..3 {
        assert_eq!(fast.sponge.sample().to_bytes(), sponge.sample().to_bytes());
    }
    Ok(())
}

#[test]
fn encode_rows_coset_crossing_power_of_two() {
    const MU: usize = 4;
    const WIDTH: usize = 4;
    let mut seed = vec![0u64; WIDTH << MU];
    for (i, slot) in seed.iter_mut().enumerate() {
        *slot = (i as u64 + 1).wrapping_mul(0x9e37_79b9_7f4a_7c15);
    }
    for (coset, extra_bits) in [(3usize, 1usize), (1usize, 2usize), (7usize, 1usize)] {
        let count = 1usize << extra_bits;
        let mut combined = vec![0u64; WIDTH << (MU + extra_bits)];
        combined[..seed.len()].copy_from_slice(&seed);
        encode_rows(&mut combined, WIDTH, MU, coset);

        for k in 0..count {
            let mut single = seed.clone();
            encode_rows(&mut single, WIDTH, MU, coset + k);
            let start = k * seed.len();
            assert_eq!(
                &combined[start..start + seed.len()],
                single.as_slice(),
                "coset={coset}, k={k}"
            );
        }
    }
}
