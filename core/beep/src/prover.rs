//! Streaming prover. Codewords are never stored: each block of evaluation
//! points is encoded, hashed and dropped; opened leaves are recomputed.
#![allow(
    clippy::many_single_char_names,
    reason = "protocol notation: transcript, table, weights"
)]
use crate::accelerator::{ENCODER, Resident};
use crate::{
    DEEP, Deep, Error, FINAL, FOLD, MAX_FOLD0, Params, ROWS, Result, TREE, WIDTH0, WIDTH1,
    mpe::{Ntt, Scratch, Tree},
    point, unique,
    verifier::{absorb_answers, draw_samples},
};
use alloc::{vec, vec::Vec};
use rayon::prelude::*;
use starkryoshka_field::{Ef, Fp};
use starkryoshka_merkle::{MerkleTree, hash_field_leaf_x4};
use starkryoshka_transcript::{Digest, Hasher, Transcript};

// n19 and n17 use the same public D0 and D1 points. Cache only these
// two fixed domains (48 MiB total), never witness-dependent products.
fn domain(round: u8, log: u32) -> Option<&'static [Fp]> {
    use std::sync::OnceLock;
    static POINTS: [OnceLock<Vec<Fp>>; 2] = [const { OnceLock::new() }; 2];
    if !matches!((round, log), (0, 22) | (1, 21)) {
        return None;
    }
    let entry = &POINTS[usize::from(round)];
    if entry.get().is_none() {
        // No pool work inside a OnceLock initializer. Concurrent encoders
        // can race to publish the same deterministic vector.
        let values = (0..1usize << log)
            .into_par_iter()
            .map(|j| point(round, j as u64))
            .collect();
        let _ = entry.set(values);
    }
    entry.get().map(Vec::as_slice)
}

/// Encode base polynomials of one length `n` on the round-`round` domain.
/// `leaves(first, values, out)` hashes the leaves of one block, where
/// `values[p][i]` is polynomial `p` at point `first + i`.
///
/// # Errors
/// Rejects incompatible dimensions and propagates leaf callback errors.
pub fn encode<F, D: Send + Copy + Default>(
    round: u8,
    log_domain: u32,
    polys: &[Vec<Fp>],
    leaves: F,
) -> Result<Vec<D>>
where
    F: Fn(u64, &[Vec<Fp>], &mut [D]) -> Result<()> + Sync,
{
    // Both remainder buffers together occupy at most 512 KiB for the
    // 4096-point production blocks. The subproduct tree stays shared.
    const BATCH: usize = 8;
    let n = polys.first().map_or(0, Vec::len);
    if !n.is_power_of_two()
        || n < 2
        || log_domain < n.trailing_zeros()
        || log_domain > 30
        || polys.iter().any(|p| p.len() != n)
    {
        return Err(Error::Params);
    }
    let ntt = Ntt::new(n.trailing_zeros() + 1)?;
    let revs: Vec<Vec<Fp>> = polys.par_iter().map(|f| Tree::reversed(&ntt, f)).collect();
    let cached = domain(round, log_domain);
    let mut digests = vec![D::default(); 1usize << log_domain];
    digests.par_chunks_mut(n).enumerate().try_for_each_init(
        || {
            (
                Scratch::new(n, BATCH.min(polys.len())),
                vec![vec![Fp::ZERO; n]; polys.len()],
            )
        },
        |(scratch, values), (b, out)| {
            let first = (b * n) as u64;
            let points = cached.map_or_else(
                || (0..n as u64).map(|i| point(round, first + i)).collect(),
                |all| all[b * n..(b + 1) * n].to_vec(),
            );
            let tree = Tree::new(&ntt, points);
            for (inputs, outputs) in revs.chunks(BATCH).zip(values.chunks_mut(BATCH)) {
                tree.eval(&ntt, inputs, outputs, scratch);
            }
            leaves(first, values, out)
        },
    )?;
    Ok(digests)
}

fn hash_block<H: Hasher, T: starkryoshka_field::Element + Copy + Default>(
    tree: u8,
    first: u64,
    rows: usize,
    value: impl Fn(usize, usize) -> T,
    out: &mut [Digest],
) -> Result<()> {
    let mut leaves = vec![vec![T::default(); rows]; 4];
    for (g, dst) in out.as_chunks_mut::<4>().0.iter_mut().enumerate() {
        for (lane, leaf) in leaves.iter_mut().enumerate() {
            for (row, x) in leaf.iter_mut().enumerate() {
                *x = value(row, 4 * g + lane);
            }
        }
        let i = first + 4 * g as u64;
        let d = hash_field_leaf_x4::<H, T>(
            tree,
            [i, i + 1, i + 2, i + 3],
            [&leaves[0], &leaves[1], &leaves[2], &leaves[3]],
        )?;
        dst.copy_from_slice(&d);
    }
    Ok(())
}

/// The powers of `x` that [`dot`] pairs with one row of coefficients.
pub(crate) fn ladder<T: Copy + core::ops::Mul<Output = T>>(one: T, x: T, len: usize) -> Vec<T> {
    core::iter::successors(Some(one), |&p| Some(p * x))
        .take(len)
        .collect()
}

/// `sum_j coefs[j] powers[j]` in each limb, which is a row at one point.
/// Unlike Horner's rule its products are independent, and each limb is
/// reduced once.
pub(crate) fn dot<const D: usize>(coefs: &[Fp], powers: &[[Fp; D]]) -> [Fp; D] {
    debug_assert_eq!(coefs.len(), powers.len());
    let mut sums = [(0u128, 0u32); D];
    for (c, p) in coefs.iter().zip(powers) {
        for ((sum, carries), limb) in sums.iter_mut().zip(p) {
            let product = u128::from(c.as_u64()) * u128::from(limb.as_u64());
            let (next, carry) = sum.overflowing_add(product);
            *sum = next;
            *carries += u32::from(carry);
        }
    }
    // 2^128 = -2^32 in this field.
    sums.map(|(sum, carries)| Fp::from_u128(sum) - Fp::from_u64(u64::from(carries) << 32))
}

/// Every row at the extension point `x`.
pub(crate) fn rows_at(rows: &[Vec<Fp>], x: Ef) -> Vec<Ef> {
    let powers: Vec<_> = ladder(Ef::ONE, x, WIDTH0).iter().map(|p| p.0).collect();
    rows.par_iter().map(|row| Ef(dot(row, &powers))).collect()
}

/// Every row at the base point `x`.
pub(crate) fn leaf0(rows: &[Vec<Fp>], x: Fp) -> Vec<Fp> {
    let powers: Vec<_> = ladder(Fp::ONE, x, WIDTH0).iter().map(|&p| [p]).collect();
    rows.iter().map(|row| dot(row, &powers)[0]).collect()
}

pub(crate) fn horner_ext_at(coefs: impl DoubleEndedIterator<Item = Ef>, x: Ef) -> Ef {
    coefs.rev().fold(Ef::ZERO, |acc, c| acc * x + c)
}

/// Monomial row weights: entry `i` is `prod_b beta[b]^(bit b of i)`.
fn mono(beta: &[Ef]) -> Vec<Ef> {
    let mut t = vec![Ef::ONE];
    for &x in beta {
        let n = t.len();
        for i in 0..n {
            let e = t[i] * x;
            t.push(e);
        }
    }
    t
}

/// Row answers `rows[t][i] = row_i(z[t])` and their combined values.
pub(crate) fn combine<const K: usize>(
    beta: &[[Ef; K]; DEEP],
    rows: &[Vec<Ef>; DEEP],
) -> [Ef; DEEP] {
    core::array::from_fn(|t| {
        mono(&beta[t])
            .iter()
            .zip(&rows[t])
            .map(|(&w, &v)| w * v)
            .sum()
    })
}

/// Prove `K` sumcheck steps of `<w, f>`, folding the low index bit. Each
/// message also carries, per out-of-domain point, the split value: the
/// combined claim on the rows whose low bit is one, weighted by the coins of
/// the remaining row bits. The row answers are folded along.
#[allow(
    clippy::too_many_arguments,
    reason = "one sumcheck round in protocol order"
)]
/// Coefficients of `sum_i f_i(X) w_i(X)` over adjacent pairs.
fn quadratic<T>(f: &[T], w: &[Ef]) -> (Ef, Ef, Ef)
where
    T: Copy + Sync + core::ops::Sub<Output = T>,
    Ef: core::ops::Mul<T, Output = Ef>,
{
    let sum = |a: (Ef, Ef, Ef), b: (Ef, Ef, Ef)| (a.0 + b.0, a.1 + b.1, a.2 + b.2);
    let zero = || (Ef::ZERO, Ef::ZERO, Ef::ZERO);
    f.par_chunks(1024)
        .zip(w.par_chunks(1024))
        .map(|(f, w)| {
            let pairs = f.as_chunks::<2>().0.iter().zip(w.as_chunks::<2>().0);
            let (c0, one, c2) = pairs
                .map(|(f, w)| (w[0] * f[0], w[1] * f[1], (w[1] - w[0]) * (f[1] - f[0])))
                .fold(zero(), sum);
            // p(1) = c0 + c1 + c2 saves one cubic multiplication per pair.
            (c0, one - c0 - c2, c2)
        })
        .reduce(zero, sum)
}

/// Fold `f` and `w` once per coin. Before the first round the caller may
/// pass `f` as a `base` table instead, which makes that round cheaper.
#[allow(clippy::too_many_arguments, reason = "one sumcheck state")]
pub(crate) fn sumcheck<H: Hasher, const K: usize>(
    t: &mut Transcript<H>,
    mut base: Option<&[Fp]>,
    f: &mut Vec<Ef>,
    w: &mut Vec<Ef>,
    claim: &mut Ef,
    first: u32,
    beta: &[[Ef; K]; DEEP],
    rows: &mut [Vec<Ef>; DEEP],
    out: &mut Vec<u8>,
) -> Result<[Ef; K]> {
    let mut coins = [Ef::ZERO; K];
    for (s, (b, c)) in (first..).zip(&mut coins).enumerate() {
        let (c0, c1, c2) = match base {
            Some(table) => quadratic(table, w),
            None => quadratic(f, w),
        };
        if c0.double() + c1 + c2 != *claim {
            return Err(Error::Rejected);
        }
        let split: [Ef; DEEP] = core::array::from_fn(|t| {
            mono(&beta[t][s + 1..])
                .iter()
                .zip(rows[t].as_chunks::<2>().0)
                .map(|(&w, p)| w * p[1])
                .sum()
        });
        let mut m = vec![c0, c1, c2];
        m.extend(split);
        for x in [c0, c2].iter().chain(&split) {
            out.extend(x.to_be_bytes());
        }
        t.absorb_fields(b"beep/sumcheck", b, &m)?;
        let r = t.challenge_field(b"beep/fold", b)?;
        let mut tables = vec![&mut *w];
        if let Some(table) = base.take() {
            *f = table
                .par_chunks_exact(2)
                .map(|p| r * (p[1] - p[0]) + p[0])
                .collect();
        } else {
            tables.push(&mut *f);
        }
        for v in tables {
            if starkryoshka_field::packed::ENABLED && v.len() >= 8 {
                debug_assert_eq!(v.len() % 8, 0);
                *v = v
                    .as_chunks::<8>()
                    .0
                    .par_iter()
                    .map(|p| starkryoshka_field::packed::fold4(p, r))
                    .collect::<Vec<_>>()
                    .into_flattened();
                continue;
            }
            let folded: Vec<Ef> = v
                .par_chunks_exact(2)
                .map(|p| p[0] + r * (p[1] - p[0]))
                .collect();
            *v = folded;
        }
        for v in rows.iter_mut() {
            *v = v
                .as_chunks::<2>()
                .0
                .iter()
                .map(|p| p[0] + r * (p[1] - p[0]))
                .collect();
        }
        *claim = c0 + (c1 + c2 * r) * r;
        *c = r;
    }
    Ok(coins)
}

enum Binary<H: Hasher> {
    Host(MerkleTree<H>),
    Device(Box<dyn Resident<Digest>>),
}
impl<H: Hasher + Send + Sync> Binary<H> {
    fn commit(round: u8, log: u32, polys: &[Vec<Fp>]) -> Result<Self> {
        if H::KECCAK
            && let Some(encoder) = ENCODER.get()
            && let Some(tree) = encoder.keccak(round, log, polys)?
        {
            return Ok(Self::Device(tree));
        }
        let digests = encode(round, log, polys, |first, values, out| {
            if round == 0 {
                hash_block::<H, Fp>(round, first, polys.len(), |r, i| values[r][i], out)
            } else {
                hash_block::<H, Ef>(
                    round,
                    first,
                    ROWS,
                    |r, i| Ef([values[3 * r][i], values[3 * r + 1][i], values[3 * r + 2][i]]),
                    out,
                )
            }
        })?;
        Ok(Self::Host(MerkleTree::from_leaf_digests(round, &digests)?))
    }
    fn root(&self) -> Digest {
        match self {
            Self::Host(t) => t.root(),
            Self::Device(t) => t.root(),
        }
    }
}

/// Draw the queries of one round and append the opened leaves and siblings.
fn open<H: Hasher, T: starkryoshka_field::Element>(
    t: &mut Transcript<H>,
    params: &Params,
    round: usize,
    tree: &Binary<H>,
    leaf: impl Fn(Fp) -> Vec<T> + Sync,
    out: &mut Vec<u8>,
) -> Result<Vec<u64>> {
    let count = params.queries[round];
    let mut drawn = vec![0u64; count];
    t.challenge_indices(
        b"beep/query",
        u32::from(TREE[round]),
        params.domain_log[round],
        &mut drawn,
    )?;
    let mut sorted = drawn.clone();
    let distinct = unique(&mut sorted);
    sorted.truncate(distinct);
    let payloads: Vec<Vec<u8>> = sorted
        .par_iter()
        .map(|&i| {
            let mut bytes = Vec::new();
            for x in leaf(point(TREE[round], i)) {
                for c in x.coefficients() {
                    bytes.extend(c.to_be_bytes());
                }
            }
            bytes
        })
        .collect();
    for bytes in payloads {
        out.extend(bytes);
    }
    let siblings = match tree {
        Binary::Host(t) => t.open_multi(&sorted)?,
        Binary::Device(t) => t.open(&sorted)?,
    };
    for s in siblings {
        out.extend(s);
    }
    Ok(drawn)
}

/// Nonces of the last round that [`Committed::open_within`] tries for one
/// nonce of round 0.
pub const ATTEMPTS: usize = 64;
/// Nonces of round 0 that [`Committed::open_within`] tries if no nonce of the
/// last round meets the target.
pub const ATTEMPTS0: usize = 4;

/// The prover state just before the round-0 nonce.
struct Start<H: Hasher> {
    t: Transcript<H>,
    out: Vec<u8>,
    f: Vec<Ef>,
    w: Vec<Ef>,
    claim: Ef,
    late: [Vec<Ef>; DEEP],
    beta1: [[Ef; FOLD]; DEEP],
    closing: Option<[Ef; DEEP]>,
}

impl<H: Hasher> Start<H> {
    fn fork(&self) -> Self {
        Self {
            t: self.t.fork(),
            out: self.out.clone(),
            f: self.f.clone(),
            w: self.w.clone(),
            claim: self.claim,
            late: self.late.clone(),
            beta1: self.beta1,
            closing: self.closing,
        }
    }
}

/// A committed table of `2^K0 WIDTH0` base-field entries: `2^17` for the
/// default `K0 = FOLD`, `2^18` for `K0 = 6`.
pub struct Committed<H: Hasher, const K0: usize = FOLD> {
    params: Params,
    table: Vec<Fp>,
    // The same entries by row.
    rows: Vec<Vec<Fp>>,
    tree: Binary<H>,
    answers: std::sync::OnceLock<([Ef; DEEP], [Vec<Ef>; DEEP])>,
}

impl<H: Hasher + Send + Sync, const K0: usize> Committed<H, K0> {
    const ROWS0: usize = {
        assert!(K0 >= FOLD && K0 <= MAX_FOLD0);
        1 << K0
    };

    /// Encode the `2^K0` rows `sum_j T[i + 2^K0 j] X^j` on `D_0` and commit.
    ///
    /// # Errors
    /// Rejects a wrong table size or unsupported parameters.
    pub fn new(params: Params, table: &[Fp]) -> Result<Self> {
        params.check()?;
        let r0 = Self::ROWS0;
        if table.len() != r0 * WIDTH0 {
            return Err(Error::Params);
        }
        let rows: Vec<Vec<Fp>> = (0..r0)
            .into_par_iter()
            .map(|i| (0..WIDTH0).map(|j| table[i + r0 * j]).collect())
            .collect();
        let tree = Binary::commit(TREE[0], params.domain_log[0], &rows)?;
        Ok(Self {
            params,
            table: table.to_vec(),
            rows,
            answers: std::sync::OnceLock::new(),
            tree,
        })
    }

    /// The commitment root.
    #[must_use]
    pub fn root(&self) -> Digest {
        self.tree.root()
    }

    fn answers0(&self, z: &[Ef; DEEP]) -> [Vec<Ef>; DEEP] {
        z.map(|x| rows_at(&self.rows, x))
    }

    /// Draw the round-0 samples, absorb the combined answers and return them
    /// with their bytes.
    ///
    /// # Errors
    /// Fails on transcript errors.
    pub fn deep(&self, t: &mut Transcript<H>) -> Result<(Deep<K0>, Vec<u8>)> {
        let (z, beta) = draw_samples::<H, K0>(t, b"beep/z0", b"beep/b0")?;
        let answers = self.answers0(&z);
        let y = combine(&beta, &answers);
        let _ = self.answers.set((z, answers));
        absorb_answers(t, b"beep/y0", &y)?;
        let bytes = y.iter().flat_map(|x| x.to_be_bytes()).collect();
        Ok((Deep { z, beta, y }, bytes))
    }

    /// Prove `<weights, T> = claim` after `deep` and the caller's challenges.
    ///
    /// # Errors
    /// Rejects a false claim, wrong sizes and transcript failures.
    pub fn open(
        &self,
        t: &mut Transcript<H>,
        deep: &Deep<K0>,
        weights: &[Ef],
        claim: Ef,
    ) -> Result<Vec<u8>> {
        self.open_within(t, deep, weights, claim, usize::MAX)
    }

    /// As [`Self::open`], batching the final answers after both query
    /// vectors and sending seven additional quadratic rounds. The final
    /// coefficients are still transmitted and bound before the last draws.
    ///
    /// # Errors
    /// Rejects a wrong table, opening, or transcript.
    pub fn open_folded(
        &self,
        t: &mut Transcript<H>,
        deep: &Deep<K0>,
        weights: &[Ef],
        claim: Ef,
    ) -> Result<Vec<u8>> {
        self.open_inner(t, deep, weights, claim, usize::MAX, true)
    }

    /// [`Self::open`] with a target length. The length depends on how far the
    /// authentication paths overlap, so the prover takes the first valid
    /// nonce of the last round whose queries meet the target. If none of
    /// [`ATTEMPTS`] does, it grinds the next nonce of round 0 and tries
    /// again, up to [`ATTEMPTS0`] times. It returns the first opening within
    /// the target, or else the shortest one, so the caller must check the
    /// length. The verifier is the same.
    ///
    /// # Errors
    /// Rejects a false claim, wrong sizes and transcript failures.
    pub fn open_within(
        &self,
        t: &mut Transcript<H>,
        deep: &Deep<K0>,
        weights: &[Ef],
        claim: Ef,
        target: usize,
    ) -> Result<Vec<u8>> {
        self.open_inner(t, deep, weights, claim, target, false)
    }

    #[allow(clippy::too_many_lines, reason = "one transcript in protocol order")]
    fn open_inner(
        &self,
        t: &mut Transcript<H>,
        deep: &Deep<K0>,
        weights: &[Ef],
        claim: Ef,
        target: usize,
        folded: bool,
    ) -> Result<Vec<u8>> {
        let r0 = Self::ROWS0;
        if weights.len() != r0 * WIDTH0 {
            return Err(Error::Params);
        }
        let params = self.params;
        let mut out = Vec::new();
        let mut f = Vec::new();
        let mut w = weights.to_vec();
        let mut claim = claim;
        let mut early = self
            .answers
            .get()
            .filter(|(z, _)| *z == deep.z)
            .map_or_else(|| self.answers0(&deep.z), |(_, a)| a.clone());
        sumcheck(
            t,
            Some(&self.table),
            &mut f,
            &mut w,
            &mut claim,
            0,
            &deep.beta,
            &mut early,
            &mut out,
        )?;

        // Round 1: rows `sum_j f[i + 32 j] Y^j` of the folded table.
        let polys: Vec<Vec<Fp>> = (0..3 * ROWS)
            .map(|p| (0..WIDTH1).map(|j| f[p / 3 + ROWS * j].0[p % 3]).collect())
            .collect();
        let tree1 = Binary::<H>::commit(TREE[1], params.domain_log[1], &polys)?;
        let root1 = tree1.root();
        out.extend(root1);
        t.absorb_digest(b"beep/root1", 0, &root1)?;
        let row1 = |i: usize, x: Ef| horner_ext_at((0..WIDTH1).map(|j| f[i + ROWS * j]), x);
        let (z1, beta1) = draw_samples::<H, FOLD>(t, b"beep/z1", b"beep/b1")?;
        let late: [Vec<Ef>; DEEP] =
            core::array::from_fn(|t| (0..ROWS).map(|i| row1(i, z1[t])).collect());
        let y1 = combine(&beta1, &late);
        for x in &y1 {
            out.extend(x.to_be_bytes());
        }
        absorb_answers(t, b"beep/y1", &y1)?;
        // The length depends on the queries of both rounds. Another nonce
        // of round 1 is cheap; a new nonce of round 0 redoes everything
        // after it and is the fallback.
        let start = Start {
            t: t.fork(),
            out,
            f,
            w,
            claim,
            late,
            beta1,
            closing: folded.then_some(z1),
        };
        let mut best: Option<(Transcript<H>, Vec<u8>)> = None;
        let mut first0 = 0;
        for _ in 0..ATTEMPTS0 {
            let mut s = start.fork();
            let nonce0 = s.t.grind_from(0, params.work[0], first0)?;
            s.out.extend(nonce0.to_be_bytes());
            let (end, bytes) = self.finish(s, deep, &tree1, &polys, &early, target)?;
            let len = bytes.len();
            if best.as_ref().is_none_or(|(_, b)| len < b.len()) {
                best = Some((end, bytes));
            }
            if len <= target {
                break;
            }
            let Some(next) = nonce0.checked_add(1) else {
                break;
            };
            first0 = next;
        }
        let (end, bytes) = best.ok_or(Error::Params)?;
        *t = end;
        Ok(bytes)
    }

    /// Everything after the round-0 nonce: its queries, the batched claim,
    /// round 1 and the shortest last round of [`ATTEMPTS`] nonces.
    fn finish(
        &self,
        s: Start<H>,
        deep: &Deep<K0>,
        tree1: &Binary<H>,
        polys: &[Vec<Fp>],
        early: &[Vec<Ef>; DEEP],
        target: usize,
    ) -> Result<(Transcript<H>, Vec<u8>)> {
        let Start {
            mut t,
            mut out,
            mut f,
            mut w,
            mut claim,
            mut late,
            beta1,
            closing,
        } = s;
        let (t, params) = (&mut t, self.params);
        let q0 = open(
            t,
            &params,
            0,
            &self.tree,
            |x| leaf0(&self.rows, x),
            &mut out,
        )?;
        let gamma = t.challenge_field(b"beep/gamma", 0)?;

        // Batch the round-0 claim, answers and queries into one claim on f.
        let mut points: Vec<Ef> = deep.z.to_vec();
        points.extend(q0.iter().map(|&i| Ef::from_base(point(TREE[0], i))));
        let mut power = gamma;
        for v in early {
            claim += power * v[0];
            power *= gamma;
        }
        for &x in &points[DEEP..] {
            claim += power * horner_ext_at(f.iter().copied(), x);
            power *= gamma;
        }
        let mut g = gamma;
        for x in points {
            let mut p = g;
            for wj in &mut w {
                *wj += p;
                p *= x;
            }
            g *= gamma;
        }
        let round1 = u32::try_from(K0).map_err(|_| Error::Params)?;
        sumcheck(
            t, None, &mut f, &mut w, &mut claim, round1, &beta1, &mut late, &mut out,
        )?;
        if f.len() != FINAL {
            return Err(Error::Params);
        }
        for x in &f {
            out.extend(x.to_be_bytes());
        }
        t.absorb_fields(b"beep/pf", 0, &f)?;
        let mut best: Option<(Transcript<H>, Vec<u8>)> = None;
        let mut first = 0;
        for _ in 0..ATTEMPTS {
            let mut t = t.fork();
            let nonce = t.grind_from(1, params.work[1], first)?;
            let mut last = nonce.to_be_bytes().to_vec();
            let draws = open(
                &mut t,
                &params,
                1,
                tree1,
                |x| {
                    let x = Ef::from_base(x);
                    (0..ROWS).map(|i| row1_at(polys, i, x)).collect()
                },
                &mut last,
            )?;
            if let Some(z) = closing {
                let points = z
                    .into_iter()
                    .chain(draws.into_iter().map(|i| Ef::from_base(point(TREE[1], i))));
                close(&mut t, &mut f, &mut w, points, &mut last)?;
                out.extend(last);
                return Ok((t, out));
            }
            let len = last.len();
            if best.as_ref().is_none_or(|(_, b)| len < b.len()) {
                best = Some((t, last));
            }
            if out.len() + len <= target {
                break;
            }
            let Some(next) = nonce.checked_add(1) else {
                break;
            };
            first = next;
        }
        let (end, last) = best.ok_or(Error::Params)?;
        out.extend(last);
        Ok((end, out))
    }
}

pub(crate) fn row1_at(polys: &[Vec<Fp>], i: usize, x: Ef) -> Ef {
    horner_ext_at(
        (0..WIDTH1).map(|j| Ef([polys[3 * i][j], polys[3 * i + 1][j], polys[3 * i + 2][j]])),
        x,
    )
}

// The terminal polynomial is public, so the verifier can fold it locally.
// Only the scalar products with the combined evaluation weights need a proof.
fn close<H: Hasher>(
    t: &mut Transcript<H>,
    f: &mut Vec<Ef>,
    w: &mut Vec<Ef>,
    points: impl Iterator<Item = Ef>,
    out: &mut Vec<u8>,
) -> Result<()> {
    let gamma = t.challenge_field(b"beep/gamma", 1)?;
    let mut g = gamma;
    for x in points {
        let mut v = g;
        for weight in w.iter_mut() {
            *weight += v;
            v *= x;
        }
        g *= gamma;
    }
    for j in 0..FINAL.ilog2() {
        let mut m = [Ef::ZERO; 2];
        for (a, b) in f.as_chunks::<2>().0.iter().zip(w.as_chunks::<2>().0) {
            m[0] += a[0] * b[0];
            m[1] += (a[1] - a[0]) * (b[1] - b[0]);
        }
        out.extend(m.iter().flat_map(|x| x.to_be_bytes()));
        t.absorb_fields(b"closing", j, &m)?;
        let c = t.challenge_field(b"beep/fold", j)?;
        for a in [&mut *f, &mut *w] {
            for i in 0..a.len() / 2 {
                a[i] = a[2 * i] + c * (a[2 * i + 1] - a[2 * i]);
            }
            a.truncate(a.len() / 2);
        }
    }
    Ok(())
}
