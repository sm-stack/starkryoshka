//! Independent opening of the two remaining claims on the guest bytecode.
//! The first six folds select the high six (lane) bits. All other
//! coefficients are LSB first in the additive novel basis.
use crate::{
    BytecodeClaim, E, K, QUERY_GRINDING_BITS, VerifierError, derive_config,
    field::{base_mul, extension_product},
    hash::{Digest, keccak_hash},
    multilinear::eq_eval,
    require,
    sponge::{OuterDigest, Sponge, digest_words, hash_pair, leaves, pairs},
    transcript::Transcript,
    whir::{Subspace, WhirConfig, verify_config},
};
use alloc::{boxed::Box, vec, vec::Vec};
use rayon::prelude::*;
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
struct Value([u64; 3]);
impl Value {
    fn scalar(self) -> E {
        let [a, b, c] = self.0;
        E::new(a, b, c)
    }
    fn xor(self, other: Self) -> Self {
        Self(core::array::from_fn(|i| self.0[i] ^ other.0[i]))
    }
    fn scale(self, k: u64) -> Self {
        Self(
            starkryoshka_prover_isa::products(self.0, [k; 3])
                .map_or_else(|| self.0.map(|v| base_mul(v, k)), |p| p.map(crate::field::reduce)),
        )
    }
    fn product(self, other: Self) -> Self {
        let extend = |[a, b, c]: [u64; 3]| [a, b, c, a ^ b, a ^ c, b ^ c];
        if let Some(products) = starkryoshka_prover_isa::products(extend(self.0), extend(other.0)) {
            Self(crate::field::combine_products(products))
        } else {
            Self(extension_product(self.0, other.0))
        }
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
        // Validated slots 0..3 and 15 are identically zero. Each has four
        // sublanes in reversed order. The FFT never mixes different lanes.
        let start = if width == WIDTH { 4 } else { 0 };
        for (x, y) in a[start..start + 48].iter_mut().zip(&mut b[start..start + 48]) {
            let mut v = *y;
            for row in &table {
                *x ^= row[usize::from(v.to_le_bytes()[0]) & (STRIDE - 1)];
                v >>= STRIDE.trailing_zeros();
            }
            *y ^= *x;
        }
    }
}

fn encode_rows(values: &mut [u64], width: usize, mu: usize) {
    let depth = (values.len() / width).trailing_zeros() as usize;
    let subspace = Subspace::new(mu);
    let basis: Vec<_> = (0..depth).map(|i| subspace.at(K(1 << i))).collect();
    let (first, others) = values.split_at_mut(width << mu);
    others
        .par_chunks_exact_mut(first.len())
        .for_each(|block| block.copy_from_slice(first));
    let apply = |bit: usize, index: usize, block: &mut [u64]| {
        let mut twist = 0;
        let mut bits = index;
        while bits != 0 {
            twist ^= basis[bit + 1 + bits.trailing_zeros() as usize][bit].limb();
            bits &= bits - 1;
        }
        // One dispatch for each eight-lane group, including both PMULL halves.
        if starkryoshka_prover_isa::has_products() {
            let (lo, hi) = block.split_at_mut(block.len() / 2);
            let start = if width == WIDTH { 4 } else { 0 };
            for (a, b) in lo.chunks_exact_mut(width).zip(hi.chunks_exact_mut(width)) {
                let dst = a[start..start + 48].as_chunks_mut::<8>().0;
                let src = b[start..start + 48].as_chunks_mut::<8>().0;
                for (x, y) in dst.iter_mut().zip(src) {
                    let products = starkryoshka_prover_isa::products(*y, [twist; 8])
                        .unwrap_or_else(|| y.map(|v| crate::field::clmul(v, twist)));
                    for j in 0..8 {
                        x[j] ^= crate::field::reduce(products[j]);
                        y[j] ^= x[j];
                    }
                }
            }
        } else if bit < 4 {
            butterflies::<16, 16>(block, twist, width);
        } else {
            butterflies::<256, 8>(block, twist, width);
        }
    };
    // Finish the low layers without cycling the whole codeword through RAM.
    let low = mu.min(8);
    for bit in (low..mu).rev() {
        values
            .par_chunks_exact_mut(width << (bit + 1))
            .enumerate()
            .for_each(|(i, block)| apply(bit, i, block));
    }
    values
        .par_chunks_exact_mut(width << low)
        .enumerate()
        .for_each(|(tile, values)| {
            for bit in (0..low).rev() {
                for (i, block) in values.chunks_exact_mut(width << (bit + 1)).enumerate() {
                    apply(bit, (tile << (low - bit - 1)) + i, block);
                }
            }
        });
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
        encode_rows(&mut table, width, mu);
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
        let mut hashes = vec![[starkryoshka_field::Fp::ZERO; 4]; 2 * len];
        hashes[len..]
            .as_chunks_mut::<4>()
            .0
            .par_iter_mut()
            .zip(table.par_chunks_exact(4 * width))
            .for_each(|(out, rows)| *out = leaves(rows, width));
        let mut n = len / 2;
        while n >= 4 {
            let (parents, children) = hashes.split_at_mut(2 * n);
            parents[n..]
                .as_chunks_mut::<4>()
                .0
                .par_iter_mut()
                .zip(children.par_chunks_exact(8))
                .for_each(|(out, input)| *out = pairs(input));
            n /= 2;
        }
        for i in (1..4).rev() {
            hashes[i] = hash_pair(hashes[2 * i], hashes[2 * i + 1]);
        }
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
        for i in &mut active {
            *i += self.hashes.len() / 2;
        }
        while active[0] != 1 {
            for &i in &active {
                if active.binary_search(&(i ^ 1)).is_err() {
                    back.extend(encode(self.hashes[i ^ 1]).into_iter().rev());
                }
            }
            for i in &mut active {
                *i /= 2;
            }
            active.dedup();
        }
        Ok(())
    }
}

struct Writer {
    sponge: Sponge,
    front: Vec<u8>,
    back: Vec<u8>,
}
impl Writer {
    fn scalar(&mut self, x: E) {
        self.front.extend(x.to_bytes());
        self.sponge.observe(x);
    }
    fn root(&mut self, root: OuterDigest) {
        self.front.extend(encode(root));
        let [a, b, c, d] = digest_words(root);
        self.sponge.observe(E::new(a, b, 0));
        self.sponge.observe(E::new(c, d, 0));
    }
    fn queries(&mut self, depth: usize, count: usize) -> Result<Vec<usize>, VerifierError> {
        let nonce = self
            .sponge
            .grind((1 << QUERY_GRINDING_BITS) - 1)
            .ok_or(VerifierError::GrindingNonce)?;
        self.front.extend(nonce.to_bytes());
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

    fn coin(&mut self, [c, q]: [Value; 2]) -> Value {
        self.scalar(c.scalar());
        self.scalar(q.scalar());
        Value(self.sponge.sample().limbs())
    }
    fn fold(&mut self, table: &mut Vec<Value>, weights: &mut Vec<Value>) {
        let coin = self.coin(messages(table, weights));
        fold(table, coin);
        fold(weights, coin);
    }

    // The equality weight of each claim factors over the high six lane
    // bits and the remaining row bits. Contract rows first for the six
    // tiny sumchecks, then reconstruct the folded column only once.
    fn lanes(&mut self, words: &[u64], claims: &[BytecodeClaim; 2], mix: E) -> (Vec<Value>, Vec<Value>) {
        const ROWS: usize = 1 << (N - 6);
        let mut terms = core::array::from_fn::<_, 2, _>(|i| {
            let (row, lane) = claims[i].point.split_at(N - 6);
            let weights = eq(row, Value(E::ONE.limbs()));
            let sums: Vec<_> = words
                .par_chunks_exact(ROWS)
                .map(|col| {
                    col.iter().zip(&weights).fold(
                        Value::default(),
                        |a, (&v, &w)| if v == 0 { a } else { a.xor(w.scale(v)) },
                    )
                })
                .collect();
            (sums, eq(lane, Value([E::ONE, mix][i].limbs())), weights)
        });
        let mut point = Vec::new();
        for _ in 0..6 {
            let msg = terms.each_ref().map(|(col, lane, _)| messages(col, lane));
            let coin = self.coin(add_messages(msg[0], msg[1]));
            point.push(coin.scalar());
            for (col, lane, _) in &mut terms {
                fold(col, coin);
                fold(lane, coin);
            }
        }
        let coeffs = eq(&point, Value(E::ONE.limbs()));
        (0..ROWS)
            .into_par_iter()
            .map(|i| {
                let v = coeffs.iter().enumerate().fold(Value::default(), |sum, (j, &c)| {
                    let word = words[j * ROWS + i];
                    if word == 0 { sum } else { sum.xor(c.scale(word)) }
                });
                let w = terms
                    .iter()
                    .fold(Value::default(), |sum, (_, lane, row)| sum.xor(lane[0].product(row[i])));
                (v, w)
            })
            .unzip()
    }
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
        .map(|(&[a, b], &[c, d])| [a.product(c), a.xor(b).product(c.xor(d))])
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
    let count = weights.len();
    let contributions = terms
        .par_iter()
        .fold(
            || (vec![Value::default(); count], vec![Value::default(); count]),
            |(mut total, mut temp), (scalar, basis)| {
                temp[0] = *scalar;
                for (bit, v) in basis.iter().take(point.len()).enumerate() {
                    let (lo, hi) = temp[..2 << bit].split_at_mut(1 << bit);
                    for (dst, src) in hi.iter_mut().zip(lo) {
                        *dst = src.scale(v.limb());
                    }
                }
                for (t, &c) in total.iter_mut().zip(&temp) {
                    *t = t.xor(c);
                }
                (total, temp)
            },
        )
        .map(|(v, _)| v)
        .reduce(
            || vec![Value::default(); count],
            |mut a, b| {
                for (t, c) in a.iter_mut().zip(b) {
                    *t = t.xor(c);
                }
                a
            },
        );
    for ((w, v), c) in weights.iter_mut().zip(eq(point, lambda)).zip(contributions) {
        *w = w.xor(v).xor(c);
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
    let mut current = None;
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
    let (mut table, mut weights) = writer.lanes(words, claims, mix);
    for (i, &k) in policy.folds.iter().enumerate() {
        for _ in 0..if i == 0 { 0 } else { k } {
            writer.fold(&mut table, &mut weights);
        }
        let tree = current.as_ref().unwrap_or(first);
        let mu = table.len().trailing_zeros() as usize;
        let depth = mu + policy.log_inv_rates[i];
        if i + 1 == policy.folds.len() {
            for &x in &table {
                writer.scalar(x.scalar());
            }
            let queries = writer.queries(depth, policy.queries[i])?;
            tree.open(&queries, &mut writer.back)?;
            for _ in 0..mu {
                writer.fold(&mut table, &mut weights);
            }
        } else {
            let next = Tree::extension(&table, mu - policy.folds[i + 1], policy.log_inv_rates[i + 1])?;
            writer.root(next.root());
            let point: Vec<_> = (0..mu).map(|_| writer.sponge.sample()).collect();
            let ood = table
                .par_iter()
                .zip(eq(&point, Value(E::ONE.limbs())))
                .map(|(&v, w)| v.product(w))
                .reduce(Value::default, Value::xor)
                .scalar();
            writer.scalar(ood);
            let queries = writer.queries(depth, policy.queries[i])?;
            tree.open(&queries, &mut writer.back)?;
            let lambda = writer.sponge.sample();
            glue(&mut weights, &point, lambda, &queries);
            current = Some(next);
        }
    }
    writer.front.extend(writer.back.into_iter().rev());
    verify(iv, root, claims, &writer.front)?;
    Ok((root, writer.front))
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
        let rows: Vec<_> = (0..4 * width)
            .map(|i| (i as u64).wrapping_mul(0x91b4_fd31_5fac_0913))
            .collect();
        let hashes = leaves(&rows, width);
        for (row, digest) in rows.chunks_exact(width).zip(hashes) {
            assert_eq!(digest, hash_leaf(&row.iter().copied().map(K).collect::<Vec<_>>()));
        }
        let mut block = rows;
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
        if let Some(products) = starkryoshka_prover_isa::products(edge, rhs) {
            assert_eq!(products, core::array::from_fn(|i| crate::field::clmul(edge[i], rhs[i])));
        }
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
        fast.fold(&mut packed, &mut basis);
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
