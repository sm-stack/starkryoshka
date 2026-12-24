//! Streaming prover. Codewords are never stored: each block of evaluation
//! points is encoded, hashed and dropped; opened leaves are recomputed.
#![allow(
    clippy::many_single_char_names,
    reason = "protocol notation: transcript, table, weights"
)]
use crate::{
    DEEP, Deep, Error, FINAL, FOLD, Params, ROUND1, ROWS, Result, SIZE, TREE, WIDTH0, WIDTH1,
    eq_table,
    mpe::{Ntt, Scratch, Tree},
    point, unique,
    verifier::{absorb_answers, draw_points},
};
use alloc::{vec, vec::Vec};
use rayon::prelude::*;
use starkryoshka_field::{Ef, Fp};
use starkryoshka_merkle::{MerkleTree, hash_field_leaf_x4};
use starkryoshka_transcript::{Digest, Hasher, Transcript};

/// Encode base polynomials of one length `n` on the round-`round` domain.
/// `leaves(first, values, out)` hashes the leaves of one block, where
/// `values[p][i]` is polynomial `p` at point `first + i`.
fn encode<F>(round: u8, log_domain: u32, polys: &[Vec<Fp>], leaves: F) -> Result<Vec<Digest>>
where
    F: Fn(u64, &[Vec<Fp>], &mut [Digest]) -> Result<()> + Sync,
{
    let n = polys.first().map_or(0, Vec::len);
    if !n.is_power_of_two() || n < 2 || log_domain < n.trailing_zeros() {
        return Err(Error::Params);
    }
    let ntt = Ntt::new(n.trailing_zeros() + 1)?;
    let revs: Vec<Vec<Fp>> = polys.par_iter().map(|f| Tree::reversed(&ntt, f)).collect();
    let mut digests = vec![[0u8; 32]; 1usize << log_domain];
    digests
        .par_chunks_mut(n)
        .enumerate()
        .try_for_each(|(b, out)| {
            let first = (b * n) as u64;
            let points = (0..n as u64).map(|i| point(round, first + i)).collect();
            let tree = Tree::new(&ntt, points);
            let mut scratch = Scratch::new(n);
            let mut values = vec![vec![Fp::ZERO; n]; polys.len()];
            for (rev, v) in revs.iter().zip(&mut values) {
                tree.eval(&ntt, rev, v, &mut scratch);
            }
            leaves(first, &values, out)
        })?;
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

fn horner_base(coefs: impl DoubleEndedIterator<Item = Fp>, x: Fp) -> Fp {
    coefs.rev().fold(Fp::ZERO, |acc, c| acc * x + c)
}

fn horner_ext_at(coefs: impl DoubleEndedIterator<Item = Ef>, x: Ef) -> Ef {
    coefs.rev().fold(Ef::ZERO, |acc, c| acc * x + c)
}

/// Prove `FOLD` sumcheck steps of `<w, f>`, folding the low index bit.
fn sumcheck<H: Hasher>(
    t: &mut Transcript<H>,
    f: &mut Vec<Ef>,
    w: &mut Vec<Ef>,
    claim: &mut Ef,
    first: u32,
    out: &mut Vec<u8>,
) -> Result<[Ef; FOLD]> {
    let mut coins = [Ef::ZERO; FOLD];
    for (b, c) in (first..).zip(&mut coins) {
        let (c0, c1, c2) = f
            .par_chunks_exact(2)
            .zip(w.par_chunks_exact(2))
            .map(|(f, w)| {
                let df = f[1] - f[0];
                let dw = w[1] - w[0];
                (f[0] * w[0], f[0] * dw + df * w[0], df * dw)
            })
            .reduce(
                || (Ef::ZERO, Ef::ZERO, Ef::ZERO),
                |a, b| (a.0 + b.0, a.1 + b.1, a.2 + b.2),
            );
        if c0.double() + c1 + c2 != *claim {
            return Err(Error::Rejected);
        }
        let m = [c0, c1, c2];
        for x in [c0, c2] {
            out.extend(x.to_be_bytes());
        }
        t.absorb_fields(b"beep/sumcheck", b, &m)?;
        let r = t.challenge_field(b"beep/fold", b)?;
        for v in [&mut *f, &mut *w] {
            let folded: Vec<Ef> = v
                .par_chunks_exact(2)
                .map(|p| p[0] + r * (p[1] - p[0]))
                .collect();
            *v = folded;
        }
        *claim = c0 + (c1 + c2 * r) * r;
        *c = r;
    }
    Ok(coins)
}

/// Draw the queries of one round and append the opened leaves and siblings.
fn open<H: Hasher, T: starkryoshka_field::Element>(
    t: &mut Transcript<H>,
    params: &Params,
    round: usize,
    tree: &MerkleTree<H>,
    leaf: impl Fn(Fp) -> Vec<T>,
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
    for &i in &sorted {
        for x in leaf(point(TREE[round], i)) {
            for c in x.coefficients() {
                out.extend(c.to_be_bytes());
            }
        }
    }
    for s in tree.open_multi(&sorted)? {
        out.extend(s);
    }
    Ok(drawn)
}

/// A committed table of `2^17` base-field entries.
pub struct Committed<H: Hasher> {
    params: Params,
    table: Vec<Fp>,
    tree: MerkleTree<H>,
}

impl<H: Hasher + Send + Sync> Committed<H> {
    /// Encode the 32 rows `sum_j T[i + 32 j] X^j` on `D_0` and commit.
    ///
    /// # Errors
    /// Rejects a wrong table size or unsupported parameters.
    pub fn new(params: Params, table: &[Fp]) -> Result<Self> {
        params.check()?;
        if table.len() != SIZE {
            return Err(Error::Params);
        }
        let rows: Vec<Vec<Fp>> = (0..ROWS)
            .map(|i| (0..WIDTH0).map(|j| table[i + ROWS * j]).collect())
            .collect();
        let digests = encode(
            TREE[0],
            params.domain_log[0],
            &rows,
            |first, values, out| {
                hash_block::<H, Fp>(TREE[0], first, ROWS, |r, i| values[r][i], out)
            },
        )?;
        let tree = MerkleTree::<H>::from_leaf_digests(TREE[0], &digests)?;
        Ok(Self {
            params,
            table: table.to_vec(),
            tree,
        })
    }

    /// The commitment root.
    #[must_use]
    pub fn root(&self) -> Digest {
        self.tree.root()
    }

    fn row(&self, i: usize, x: Ef) -> Ef {
        horner_ext_at(
            (0..WIDTH0).map(|j| Ef::from_base(self.table[i + ROWS * j])),
            x,
        )
    }

    /// Draw `z0`, absorb the row answers and return them with their bytes.
    ///
    /// # Errors
    /// Fails on transcript errors.
    pub fn deep(&self, t: &mut Transcript<H>) -> Result<(Deep, Vec<u8>)> {
        let z = draw_points(t, b"beep/z0")?;
        let mut y = [[Ef::ZERO; ROWS]; DEEP];
        for (row, &x) in y.iter_mut().zip(&z) {
            let v: Vec<Ef> = (0..ROWS).into_par_iter().map(|i| self.row(i, x)).collect();
            row.copy_from_slice(&v);
        }
        absorb_answers(t, b"beep/y0", &y)?;
        let bytes = y
            .as_flattened()
            .iter()
            .flat_map(|x| x.to_be_bytes())
            .collect();
        Ok((Deep { z, y }, bytes))
    }

    /// Prove `<weights, T> = claim` after `deep` and the caller's challenges.
    ///
    /// # Errors
    /// Rejects a false claim, wrong sizes and transcript failures.
    #[allow(clippy::too_many_lines, reason = "one transcript in protocol order")]
    pub fn open(
        &self,
        t: &mut Transcript<H>,
        deep: &Deep,
        weights: &[Ef],
        claim: Ef,
    ) -> Result<Vec<u8>> {
        if weights.len() != SIZE {
            return Err(Error::Params);
        }
        let params = self.params;
        let mut out = Vec::new();
        let mut f: Vec<Ef> = self.table.iter().map(|&x| Ef::from_base(x)).collect();
        let mut w = weights.to_vec();
        let mut claim = claim;
        let rho0 = sumcheck(t, &mut f, &mut w, &mut claim, 0, &mut out)?;

        // Round 1: rows `sum_j f[i + 32 j] Y^j` of the folded table.
        let polys: Vec<Vec<Fp>> = (0..3 * ROWS)
            .map(|p| (0..WIDTH1).map(|j| f[p / 3 + ROWS * j].0[p % 3]).collect())
            .collect();
        let digests = encode(
            TREE[1],
            params.domain_log[1],
            &polys,
            |first, values, out| {
                hash_block::<H, Ef>(
                    TREE[1],
                    first,
                    ROWS,
                    |r, i| Ef([values[3 * r][i], values[3 * r + 1][i], values[3 * r + 2][i]]),
                    out,
                )
            },
        )?;
        let tree1 = MerkleTree::<H>::from_leaf_digests(TREE[1], &digests)?;
        drop(digests);
        let root1 = tree1.root();
        out.extend(root1);
        t.absorb_digest(b"beep/root1", 0, &root1)?;
        let row1 = |i: usize, x: Ef| horner_ext_at((0..WIDTH1).map(|j| f[i + ROWS * j]), x);
        let z1 = draw_points(t, b"beep/z1")?;
        let mut y1 = [[Ef::ZERO; ROWS]; DEEP];
        for (row, &x) in y1.iter_mut().zip(&z1) {
            for (i, v) in row.iter_mut().enumerate() {
                *v = row1(i, x);
            }
        }
        for x in y1.as_flattened() {
            out.extend(x.to_be_bytes());
        }
        absorb_answers(t, b"beep/y1", &y1)?;
        out.extend(t.grind(0, params.work[0])?.to_be_bytes());
        let q0 = open(
            t,
            &params,
            0,
            &self.tree,
            |x| {
                (0..ROWS)
                    .map(|i| horner_base((0..WIDTH0).map(|j| self.table[i + ROWS * j]), x))
                    .collect()
            },
            &mut out,
        )?;
        let gamma = t.challenge_field(b"beep/gamma", 0)?;

        // Batch the round-0 claim, answers and queries into one claim on f.
        let eq0 = eq_table(&rho0);
        let mut points: Vec<Ef> = deep.z.to_vec();
        points.extend(q0.iter().map(|&i| Ef::from_base(point(TREE[0], i))));
        let mut power = gamma;
        for v in deep.fold(&eq0) {
            claim += power * v;
            power *= gamma;
        }
        let mut coefs = Vec::with_capacity(points.len());
        for &x in &points[DEEP..] {
            claim += power * horner_ext_at(f.iter().copied(), x);
            coefs.push(power);
            power *= gamma;
        }
        let mut g = gamma;
        let mut all = Vec::with_capacity(points.len());
        for _ in 0..DEEP {
            all.push(g);
            g *= gamma;
        }
        all.extend(coefs);
        for (&x, &c) in points.iter().zip(&all) {
            let mut p = c;
            for wj in &mut w {
                *wj += p;
                p *= x;
            }
        }
        sumcheck(t, &mut f, &mut w, &mut claim, ROUND1, &mut out)?;
        if f.len() != FINAL {
            return Err(Error::Params);
        }
        for x in &f {
            out.extend(x.to_be_bytes());
        }
        t.absorb_fields(b"beep/final", 0, &f)?;
        out.extend(t.grind(1, params.work[1])?.to_be_bytes());
        open(
            t,
            &params,
            1,
            &tree1,
            |x| {
                let x = Ef::from_base(x);
                (0..ROWS).map(|i| row1_at(&polys, i, x)).collect()
            },
            &mut out,
        )?;
        Ok(out)
    }
}

fn row1_at(polys: &[Vec<Fp>], i: usize, x: Ef) -> Ef {
    horner_ext_at(
        (0..WIDTH1).map(|j| Ef([polys[3 * i][j], polys[3 * i + 1][j], polys[3 * i + 2][j]])),
        x,
    )
}
