//! Allocation-free verifier.
use crate::{
    COINS, DEEP, DEEP_BYTES, Error, FINAL, FOLD, MAX_FOLD0, MAX_QUERIES, Params, ROWS, Reader,
    Result, TREE, eq_fill, eq_powers, eq_table, horner, point, sibling_count, unique,
};
use starkryoshka_field::{Ef, Fp};
use starkryoshka_merkle::{ScratchNode, verify_multi_proof};
use starkryoshka_transcript::{Digest, Hasher, Transcript};

/// Out-of-domain samples and combined answers of one round. `K0` is the
/// number of round-0 row bits: 5 for the `2^17` table, 6 for `2^18`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Deep<const K0: usize = FOLD> {
    /// The points.
    pub z: [Ef; DEEP],
    /// Row coins: `beta[t][s]` weights row bit `s` at point `t`.
    pub beta: [[Ef; K0]; DEEP],
    /// Combined answers: `y[t] = sum_i prod_s beta[t][s]^(bit s of i) row_i(z[t])`.
    pub y: [Ef; DEEP],
}

/// Out-of-domain points and row coins of one round.
pub(crate) type Samples<const K: usize> = ([Ef; DEEP], [[Ef; K]; DEEP]);

/// Draw the points (`label_z`, index `t`), then the row coins (`label_b`,
/// index `K t + s`).
pub(crate) fn draw_samples<H: Hasher, const K: usize>(
    t: &mut Transcript<H>,
    label_z: &[u8],
    label_b: &[u8],
) -> Result<Samples<K>> {
    let mut z = [Ef::ZERO; DEEP];
    for (j, x) in (0u32..).zip(&mut z) {
        *x = t.challenge_field(label_z, j)?;
    }
    let mut beta = [[Ef::ZERO; K]; DEEP];
    for (j, b) in (0u32..).zip(beta.as_flattened_mut()) {
        *b = t.challenge_field(label_b, j)?;
    }
    Ok((z, beta))
}

pub(crate) fn absorb_answers<H: Hasher>(
    t: &mut Transcript<H>,
    label: &[u8],
    y: &[Ef; DEEP],
) -> Result<()> {
    Ok(t.absorb_fields(label, 0, y)?)
}

/// Draw the round-0 samples, then read and absorb the combined answers `y0`.
/// Call right after binding the commitment root, before any other challenge.
///
/// # Errors
/// Rejects noncanonical answers and transcript failures.
pub fn read_deep<H: Hasher>(t: &mut Transcript<H>, bytes: &[u8; DEEP_BYTES]) -> Result<Deep> {
    read_deep_rows(t, bytes)
}

/// [`read_deep`] for a table with `2^K0` round-0 rows.
///
/// # Errors
/// Rejects noncanonical answers and transcript failures.
pub fn read_deep_rows<H: Hasher, const K0: usize>(
    t: &mut Transcript<H>,
    bytes: &[u8; DEEP_BYTES],
) -> Result<Deep<K0>> {
    const { assert!(K0 >= FOLD && K0 <= MAX_FOLD0) };
    let (z, beta) = draw_samples(t, b"beep/z0", b"beep/b0")?;
    let y = Reader(bytes).exts()?;
    absorb_answers(t, b"beep/y0", &y)?;
    Ok(Deep { z, beta, y })
}

/// Read `K` sumcheck messages `c0 + c1 X + c2 X^2` sent as `(c0, c2)`, each
/// followed by the split values `s[t]`. At step `b`, the combined claim `y[t]`
/// splits into `e0 = y[t] - beta[t][b] s[t]` and `e1 = s[t]`, then folds to
/// `e0 + r (e1 - e0)`.
pub(crate) fn sumcheck<H: Hasher, const K: usize>(
    t: &mut Transcript<H>,
    r: &mut Reader<'_>,
    claim: &mut Ef,
    first: u32,
    beta: &[[Ef; K]; DEEP],
    y: &mut [Ef; DEEP],
) -> Result<[Ef; K]> {
    let mut coins = [Ef::ZERO; K];
    for (s, (b, c)) in (first..).zip(&mut coins).enumerate() {
        // The prover sends c0 and c2; c1 follows from c0 + (c0 + c1 + c2) = claim.
        let [c0, c2] = r.exts()?;
        let split: [Ef; DEEP] = r.exts()?;
        let mut m = [Ef::ZERO; 3 + DEEP];
        m[..3].copy_from_slice(&[c0, *claim - c0.double() - c2, c2]);
        m[3..].copy_from_slice(&split);
        t.absorb_fields(b"beep/sumcheck", b, &m)?;
        *c = t.challenge_field(b"beep/fold", b)?;
        *claim = m[0] + (m[1] + m[2] * *c) * *c;
        for ((yt, bt), &e1) in y.iter_mut().zip(beta).zip(&split) {
            let e0 = *yt - bt[s] * e1;
            *yt = e0 + *c * (e1 - e0);
        }
    }
    Ok(coins)
}

/// Authenticated leaves of one query round.
struct Opened<'a> {
    drawn: [u64; MAX_QUERIES],
    count: usize,
    unique: [u64; MAX_QUERIES],
    payloads: [&'a [u8]; MAX_QUERIES],
    distinct: usize,
}

impl<'a> Opened<'a> {
    fn read<H: Hasher>(
        t: &mut Transcript<H>,
        r: &mut Reader<'a>,
        params: &Params,
        round: usize,
        root: &Digest,
        leaf_bytes: usize,
    ) -> Result<Self> {
        let count = params.queries[round];
        let log = params.domain_log[round];
        let mut drawn = [0u64; MAX_QUERIES];
        t.challenge_indices(
            b"beep/query",
            u32::from(TREE[round]),
            log,
            &mut drawn[..count],
        )?;
        let mut sorted = drawn;
        let distinct = unique(&mut sorted[..count]);
        let mut payloads: [&[u8]; MAX_QUERIES] = [&[]; MAX_QUERIES];
        for p in &mut payloads[..distinct] {
            *p = r.bytes(leaf_bytes)?;
        }
        let siblings = r.bytes(32 * sibling_count(log, &sorted[..distinct]))?;
        let mut scratch = [ScratchNode::default(); MAX_QUERIES];
        verify_multi_proof::<H>(
            TREE[round],
            log,
            root,
            &sorted[..distinct],
            &payloads[..distinct],
            siblings.as_chunks::<32>().0,
            &mut scratch,
        )?;
        Ok(Self {
            drawn,
            count,
            unique: sorted,
            payloads,
            distinct,
        })
    }

    /// Leaf bytes of the `k`-th drawn query.
    fn leaf(&self, k: usize) -> Result<&'a [u8]> {
        let pos = self.unique[..self.distinct]
            .binary_search(&self.drawn[k])
            .map_err(|_| Error::Rejected)?;
        Ok(self.payloads[pos])
    }
}

/// Fold a round-0 leaf of base-field rows.
fn fold_base(leaf: &[u8], eq: &[Ef]) -> Result<Ef> {
    let mut r = Reader(leaf);
    let mut acc = Ef::ZERO;
    for &e in eq {
        acc += e * r.base()?;
    }
    Ok(acc)
}

/// Fold a round-1 leaf of extension rows.
fn fold_ext(leaf: &[u8], eq: &[Ef; ROWS]) -> Result<Ef> {
    let mut r = Reader(leaf);
    let mut acc = Ef::ZERO;
    for &e in eq {
        acc += e * r.ext()?;
    }
    Ok(acc)
}

/// Verify the BEEP opening of `root` for the caller's claim
/// `<W, T> = claim`, after `read_deep` and the caller's challenges.
///
/// `fold(coins, poly)` must return `sum_t W[t] eq(coins, t mod 2^10)
/// poly[t >> 10]`: the caller's weights folded at the ten coins, paired with
/// the final polynomial.
///
/// # Errors
/// Rejects malformed proofs, failed checks, invalid work and paths.
pub fn verify<H: Hasher>(
    params: &Params,
    t: &mut Transcript<H>,
    root: &Digest,
    deep: &Deep,
    claim: Ef,
    proof: &[u8],
    fold: impl FnOnce(&[Ef; COINS], &[Ef; FINAL]) -> Result<Ef>,
) -> Result<()> {
    verify_rows(params, t, root, deep, claim, proof, fold)
}

/// [`verify`] for a table of `2^K0` round-0 rows of `WIDTH0` coefficients.
/// `C = K0 + FOLD` coins reach `fold`, which must return `sum_t W[t]
/// eq(coins, t mod 2^C) poly[t >> C]`.
///
/// # Errors
/// Rejects malformed proofs, failed checks, invalid work and paths.
pub fn verify_rows<H: Hasher, const K0: usize, const C: usize>(
    params: &Params,
    t: &mut Transcript<H>,
    root: &Digest,
    deep: &Deep<K0>,
    claim: Ef,
    proof: &[u8],
    fold: impl FnOnce(&[Ef; C], &[Ef; FINAL]) -> Result<Ef>,
) -> Result<()> {
    verify_inner::<H, K0, C, false>(params, t, root, deep, claim, proof, fold)
}

/// Verify the seven-round terminal variant from `Committed::open_folded`.
/// The callback receives the equality weights of the seven final coins
/// instead of the coefficients. It must return the projected weight at
/// the complete point. Select this variant before drawing any challenge.
///
/// # Errors
/// Reject malformed encodings and false claims or openings.
pub fn verify_folded<H: Hasher, const K0: usize, const C: usize>(
    params: &Params,
    t: &mut Transcript<H>,
    root: &Digest,
    deep: &Deep<K0>,
    claim: Ef,
    proof: &[u8],
    fold: impl FnOnce(&[Ef; C], &[Ef; FINAL]) -> Result<Ef>,
) -> Result<()> {
    verify_inner::<H, K0, C, true>(params, t, root, deep, claim, proof, fold)
}

#[allow(clippy::too_many_lines, reason = "one transcript in protocol order")]
fn verify_inner<H: Hasher, const K0: usize, const C: usize, const FOLDED: bool>(
    params: &Params,
    t: &mut Transcript<H>,
    root: &Digest,
    deep: &Deep<K0>,
    claim: Ef,
    proof: &[u8],
    fold: impl FnOnce(&[Ef; C], &[Ef; FINAL]) -> Result<Ef>,
) -> Result<()> {
    const { assert!(K0 >= FOLD && K0 <= MAX_FOLD0 && C == K0 + FOLD) };
    params.check()?;
    let mut r = Reader(proof);
    let mut claim = claim;
    let mut y0 = deep.y;
    let rho0 = sumcheck(t, &mut r, &mut claim, 0, &deep.beta, &mut y0)?;
    let round1 = u32::try_from(K0).map_err(|_| Error::Params)?;
    let root1 = *r.array::<32>()?;
    t.absorb_digest(b"beep/root1", 0, &root1)?;
    let (z1, beta1) = draw_samples::<H, FOLD>(t, b"beep/z1", b"beep/b1")?;
    let mut y1: [Ef; DEEP] = r.exts()?;
    absorb_answers(t, b"beep/y1", &y1)?;
    t.verify_grinding(0, params.work[0], r.u64()?)?;
    let q0 = Opened::read(t, &mut r, params, 0, root, (1 << K0) * 8)?;
    let gamma = t.challenge_field(b"beep/gamma", 0)?;

    // Round-1 claim: the folded claim, folded answers and folded leaves.
    let mut eq0 = [Ef::ZERO; 1 << MAX_FOLD0];
    let eq0 = &mut eq0[..1 << K0];
    eq_fill(&rho0, eq0);
    let mut power = gamma;
    for v in y0 {
        claim += power * v;
        power *= gamma;
    }
    let mut xs = [Fp::ZERO; MAX_QUERIES];
    for (k, x) in xs.iter_mut().enumerate().take(q0.count) {
        claim += power * fold_base(q0.leaf(k)?, eq0)?;
        power *= gamma;
        *x = point(TREE[0], q0.drawn[k]);
    }

    let rho1 = sumcheck(t, &mut r, &mut claim, round1, &beta1, &mut y1)?;
    let poly: [Ef; FINAL] = r.exts()?;
    // Seven-byte labels give the answers and the final polynomial a 64-byte
    // frame header, so EVM verifiers hash them as whole words.
    t.absorb_fields(b"beep/pf", 0, &poly)?;
    t.verify_grinding(1, params.work[1], r.u64()?)?;
    let q1 = Opened::read(t, &mut r, params, 1, &root1, ROWS * 24)?;
    let eq1 = eq_table(&rho1);
    let mut coins = [Ef::ZERO; C];
    coins[..K0].copy_from_slice(&rho0);
    coins[K0..].copy_from_slice(&rho1);
    let mut scale = Ef::ONE;
    let mut suffix = Ef::ZERO;
    let mut projected = poly;
    let mut close_coins = [Ef::ZERO; FINAL.ilog2() as usize];
    if FOLDED {
        let mix = t.challenge_field(b"beep/gamma", 1)?;
        let mut g = mix;
        for y in y1 {
            claim += g * y;
            g *= mix;
        }
        for k in 0..q1.count {
            claim += g * fold_ext(q1.leaf(k)?, &eq1)?;
            g *= mix;
        }
        for (j, x) in (0u32..).zip(&mut close_coins) {
            let m: [Ef; 2] = r.exts()?;
            t.absorb_fields(b"closing", j, &m)?;
            *x = t.challenge_field(b"beep/fold", j)?;
            claim = m[0] + *x * (claim - m[0].double() - m[1] + *x * m[1]);
        }
        eq_fill(&close_coins, &mut projected);
        scale = poly.iter().zip(&projected).map(|(&a, &b)| a * b).sum();
        let mut g = mix;
        for x in z1.into_iter().chain(
            q1.drawn[..q1.count]
                .iter()
                .map(|&i| Ef::from_base(point(TREE[1], i))),
        ) {
            suffix += g * crate::powers(&close_coins, x);
            g *= mix;
        }
    } else {
        for (z, y) in z1.iter().zip(&y1) {
            if horner(&poly, *z) != *y {
                return Err(Error::Rejected);
            }
        }
        for k in 0..q1.count {
            let x = Ef::from_base(point(TREE[1], q1.drawn[k]));
            if horner(&poly, x) != fold_ext(q1.leaf(k)?, &eq1)? {
                return Err(Error::Rejected);
            }
        }
    }
    if !r.0.is_empty() {
        return Err(Error::Encoding);
    }
    let mut total = fold(&coins, &projected)? + suffix;
    let mut power = gamma;
    let points = deep
        .z
        .iter()
        .copied()
        .chain(xs[..q0.count].iter().map(|&x| Ef::from_base(x)));
    for z in points {
        let high = z.pow(ROWS as u64);
        let eval = if FOLDED {
            crate::powers(&close_coins, high)
        } else {
            horner(&poly, high)
        };
        total += power * eq_powers(&rho1, z) * eval;
        power *= gamma;
    }
    if total * scale != claim {
        return Err(Error::Rejected);
    }
    Ok(())
}
