//! Independent opening of the two remaining claims on the guest bytecode.
//! The first six folds select the high six (lane) bits. All other
//! coefficients are LSB first in the additive novel basis.
use crate::{
    BytecodeClaim, E, K, QUERY_GRINDING_BITS, VerifierError, derive_config,
    field::powers,
    hash::{Digest, keccak_hash},
    multilinear::{eq_eval, eq_kernel},
    require,
    sponge::{OuterDigest, Sponge, digest_words, hash_leaf, hash_pair},
    transcript::Transcript,
    whir::{Subspace, WhirConfig, verify_config},
};
use alloc::{vec, vec::Vec};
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

// Stack lanes for a row in natural order. At bit j the normalized
// subspace polynomial is constant over the bottom j bits and toggles by
// one across the two halves. This gives an in-place additive FFT.
fn encode_rows(values: &mut [u64], width: usize, mu: usize) {
    let depth = (values.len() / width).trailing_zeros() as usize;
    let subspace = Subspace::new(mu);
    let basis: Vec<_> = (0..depth).map(|i| subspace.at(K(1 << i))).collect();
    let (first, others) = values.split_at_mut(width << mu);
    for block in others.chunks_exact_mut(first.len()) {
        block.copy_from_slice(first);
    }
    for bit in (0..mu).rev() {
        let half = width << bit;
        let mut twist = 0;
        for (index, block) in values.chunks_exact_mut(2 * half).enumerate() {
            if index != 0 {
                let changes = index ^ (index - 1);
                for row in &basis[bit + 1..bit + 1 + changes.count_ones() as usize] {
                    twist ^= row[bit].0;
                }
            }
            let (lo, hi) = block.split_at_mut(half);
            for (a, b) in lo.iter_mut().zip(hi) {
                *a ^= crate::field::base_mul(twist, *b);
                *b ^= *a;
            }
        }
    }
}

struct Tree {
    width: usize,
    table: Vec<u64>,
    hashes: Vec<OuterDigest>,
}

impl Tree {
    fn new(coefficients: &[E], level: usize, mu: usize, rate: usize) -> Self {
        let width = if level == 0 { WIDTH } else { 48 };
        let len = 1 << (mu + rate);
        let mut table = vec![0; len * width];
        if level == 0 {
            for (row, values) in table.chunks_exact_mut(width).zip(coefficients.chunks_exact(width)) {
                for (out, v) in row.iter_mut().zip(values.iter().rev()) {
                    *out = v.c0;
                }
            }
        } else {
            for (word, value) in table.as_chunks_mut::<3>().0.iter_mut().zip(coefficients) {
                word.copy_from_slice(&[value.c0, value.c1, value.c2]);
            }
        }
        encode_rows(&mut table, width, mu);
        let mut hashes = vec![[starkryoshka_field::Fp::ZERO; 4]; 2 * len];
        let mut words = [K::ZERO; WIDTH];
        for (leaf, row) in hashes[len..].iter_mut().zip(table.chunks_exact(width)) {
            for (dst, &v) in words.iter_mut().zip(row) {
                *dst = K(v);
            }
            *leaf = hash_leaf(&words[..width]);
        }
        for i in (1..len).rev() {
            hashes[i] = hash_pair(hashes[2 * i], hashes[2 * i + 1]);
        }
        Self { width, table, hashes }
    }
    fn root(&self) -> OuterDigest {
        self.hashes[1]
    }
    fn open(&self, positions: &[usize], back: &mut Vec<u8>) {
        let mut active = positions.to_vec();
        active.sort_unstable();
        active.dedup();
        for i in &mut active {
            for x in self.table[*i * self.width..(*i + 1) * self.width].iter().rev() {
                back.extend(x.to_be_bytes());
            }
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
        for n in 0..=u64::MAX {
            let nonce = E::new(n, 0, 0);
            let mut s = self.sponge.clone();
            if s.absorb_nonce(nonce) & ((1 << QUERY_GRINDING_BITS) - 1) == 0 {
                self.sponge = s;
                self.front.extend(nonce.to_bytes());
                break;
            }
        }
        let mut queries = Vec::with_capacity(count);
        while queries.len() < count {
            let e = self.sponge.sample();
            let words = [e.c0, e.c1, e.c2, 0];
            for j in 0..(192 / depth).min(count - queries.len()) {
                let i = j * depth / 64;
                let x = u128::from(words[i]) | (u128::from(words[i + 1]) << 64);
                queries.push(
                    usize::try_from((x >> (j * depth % 64)) & ((1 << depth) - 1))
                        .map_err(|_| VerifierError::WhirShape)?,
                );
            }
        }
        Ok(queries)
    }
    fn fold(&mut self, table: &mut Vec<E>, weights: &mut Vec<E>) {
        let mut constant = E::ZERO;
        let mut quadratic = E::ZERO;
        for ([a, b], [c, d]) in table.as_chunks::<2>().0.iter().zip(weights.as_chunks::<2>().0) {
            constant += *a * *c;
            quadratic += (*a + *b) * (*c + *d);
        }
        self.scalar(constant);
        self.scalar(quadratic);
        let coin = self.sponge.sample();
        for values in [table, weights] {
            for i in 0..values.len() / 2 {
                values[i] = values[2 * i] + coin * (values[2 * i] + values[2 * i + 1]);
            }
            values.truncate(values.len() / 2);
        }
    }
}

fn glue(weights: &mut [E], point: &[E], lambda: E, queries: &[usize]) {
    for (w, v) in weights.iter_mut().zip(eq_kernel(point)) {
        *w += lambda * v;
    }
    let subspace = Subspace::new(point.len());
    for (scalar, &index) in powers(lambda, queries.len() + 2).into_iter().skip(2).zip(queries) {
        let mut coeffs = vec![scalar];
        for v in subspace.at(K(index as u64)).into_iter().take(point.len()) {
            let before = coeffs.len();
            for j in 0..before {
                coeffs.push(coeffs[j] * v);
            }
        }
        for (w, c) in weights.iter_mut().zip(coeffs) {
            *w += c;
        }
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
    require(words.len() == 1 << N, VerifierError::BytecodeShape)?;
    require(
        crate::Bytecode::new(words)?.fiat_shamir_iv() == *iv,
        VerifierError::BytecodeShape,
    )?;
    let policy = config()?;
    let mut table: Vec<_> = (0..words.len())
        .map(|i| E::from(K(words[((i % WIDTH) << (N - 6)) + (i / WIDTH)])))
        .collect();
    let mut tree = Tree::new(&table, 0, N - 6, 4);
    let root = tree.root();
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
    let mut weights = vec![E::ZERO; table.len()];
    for (c, scalar) in claims.iter().zip([E::ONE, mix]) {
        let mut p = c.point.clone();
        p.rotate_right(6);
        for (w, v) in weights.iter_mut().zip(eq_kernel(&p)) {
            *w += scalar * v;
        }
    }
    for (i, &k) in policy.folds.iter().enumerate() {
        for _ in 0..k {
            writer.fold(&mut table, &mut weights);
        }
        let mu = table.len().trailing_zeros() as usize;
        let depth = mu + policy.log_inv_rates[i];
        if i + 1 == policy.folds.len() {
            for &x in &table {
                writer.scalar(x);
            }
            let queries = writer.queries(depth, policy.queries[i])?;
            tree.open(&queries, &mut writer.back);
            for _ in 0..mu {
                writer.fold(&mut table, &mut weights);
            }
        } else {
            let next = Tree::new(&table, i + 1, mu - policy.folds[i + 1], policy.log_inv_rates[i + 1]);
            writer.root(next.root());
            let point: Vec<_> = (0..mu).map(|_| writer.sponge.sample()).collect();
            let ood = crate::multilinear::multilinear_eval(&table, &point)?;
            writer.scalar(ood);
            let queries = writer.queries(depth, policy.queries[i])?;
            tree.open(&queries, &mut writer.back);
            let lambda = writer.sponge.sample();
            glue(&mut weights, &point, lambda, &queries);
            tree = next;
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
