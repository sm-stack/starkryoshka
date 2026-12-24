//! Allocation-free verifier.
use crate::{
    COINS, DEEP, DEEP_BYTES, Error, FINAL, FOLD, MAX_QUERIES, Params, ROUND1, ROWS, Reader, Result,
    TREE, eq_powers, eq_table, horner, point, sibling_count, unique,
};
use starkryoshka_field::{Ef, Fp};
use starkryoshka_merkle::{ScratchNode, verify_multi_proof};
use starkryoshka_transcript::{Digest, Hasher, Transcript};

/// Out-of-domain points and row answers of one round.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Deep {
    /// The points.
    pub z: [Ef; DEEP],
    /// Row answers: `y[t][i]` claims row `i` at `z[t]`.
    pub y: [[Ef; ROWS]; DEEP],
}

impl Deep {
    /// Answers folded with the row weights `eq`.
    pub(crate) fn fold(&self, eq: &[Ef; ROWS]) -> [Ef; DEEP] {
        core::array::from_fn(|t| (0..ROWS).map(|i| eq[i] * self.y[t][i]).sum())
    }
}

pub(crate) fn draw_points<H: Hasher>(t: &mut Transcript<H>, label: &[u8]) -> Result<[Ef; DEEP]> {
    let mut z = [Ef::ZERO; DEEP];
    for (j, x) in (0u32..).zip(&mut z) {
        *x = t.challenge_field(label, j)?;
    }
    Ok(z)
}

pub(crate) fn absorb_answers<H: Hasher>(
    t: &mut Transcript<H>,
    label: &[u8],
    y: &[[Ef; ROWS]; DEEP],
) -> Result<()> {
    Ok(t.absorb_fields(label, 0, y.as_flattened())?)
}

fn read_answers(r: &mut Reader<'_>) -> Result<[[Ef; ROWS]; DEEP]> {
    let mut y = [[Ef::ZERO; ROWS]; DEEP];
    for row in &mut y {
        *row = r.exts()?;
    }
    Ok(y)
}

/// Draw the round-0 points `z0`, then read and absorb the row answers `y0`.
/// Call right after binding the commitment root, before any other challenge.
///
/// # Errors
/// Rejects noncanonical answers and transcript failures.
pub fn read_deep<H: Hasher>(t: &mut Transcript<H>, bytes: &[u8; DEEP_BYTES]) -> Result<Deep> {
    let z = draw_points(t, b"beep/z0")?;
    let y = read_answers(&mut Reader(bytes))?;
    absorb_answers(t, b"beep/y0", &y)?;
    Ok(Deep { z, y })
}

/// Read `FOLD` sumcheck messages `c0 + c1 X + c2 X^2` sent as `(c0, c2)`.
fn sumcheck<H: Hasher>(
    t: &mut Transcript<H>,
    r: &mut Reader<'_>,
    claim: &mut Ef,
    first: u32,
) -> Result<[Ef; FOLD]> {
    let mut coins = [Ef::ZERO; FOLD];
    for (b, c) in (first..).zip(&mut coins) {
        // The prover sends c0 and c2; c1 follows from c0 + (c0 + c1 + c2) = claim.
        let [c0, c2] = r.exts()?;
        let m = [c0, *claim - c0.double() - c2, c2];
        t.absorb_fields(b"beep/sumcheck", b, &m)?;
        *c = t.challenge_field(b"beep/fold", b)?;
        *claim = m[0] + (m[1] + m[2] * *c) * *c;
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
fn fold_base(leaf: &[u8], eq: &[Ef; ROWS]) -> Result<Ef> {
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
    params.check()?;
    let mut r = Reader(proof);
    let mut claim = claim;
    let rho0 = sumcheck(t, &mut r, &mut claim, 0)?;
    let root1 = *r.array::<32>()?;
    t.absorb_digest(b"beep/root1", 0, &root1)?;
    let z1 = draw_points(t, b"beep/z1")?;
    let y1 = read_answers(&mut r)?;
    absorb_answers(t, b"beep/y1", &y1)?;
    t.verify_grinding(0, params.work[0], r.u64()?)?;
    let q0 = Opened::read(t, &mut r, params, 0, root, ROWS * 8)?;
    let gamma = t.challenge_field(b"beep/gamma", 0)?;

    // Round-1 claim: the folded claim, folded answers and folded leaves.
    let eq0 = eq_table(&rho0);
    let mut power = gamma;
    for v in deep.fold(&eq0) {
        claim += power * v;
        power *= gamma;
    }
    let mut xs = [Fp::ZERO; MAX_QUERIES];
    for (k, x) in xs.iter_mut().enumerate().take(q0.count) {
        claim += power * fold_base(q0.leaf(k)?, &eq0)?;
        power *= gamma;
        *x = point(TREE[0], q0.drawn[k]);
    }

    let rho1 = sumcheck(t, &mut r, &mut claim, ROUND1)?;
    let poly: [Ef; FINAL] = r.exts()?;
    // Seven-byte labels give y0, y1 and the final polynomial a 64-byte
    // frame header, so EVM verifiers hash them as whole words.
    t.absorb_fields(b"beep/pf", 0, &poly)?;
    t.verify_grinding(1, params.work[1], r.u64()?)?;
    let q1 = Opened::read(t, &mut r, params, 1, &root1, ROWS * 24)?;
    if !r.0.is_empty() {
        return Err(Error::Encoding);
    }

    let eq1 = eq_table(&rho1);
    for (z, y) in z1.iter().zip(&deep_fold(&y1, &eq1)) {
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
    let mut coins = [Ef::ZERO; COINS];
    coins[..FOLD].copy_from_slice(&rho0);
    coins[FOLD..].copy_from_slice(&rho1);
    let mut total = fold(&coins, &poly)?;
    let mut power = gamma;
    let points = deep
        .z
        .iter()
        .copied()
        .chain(xs[..q0.count].iter().map(|&x| Ef::from_base(x)));
    for z in points {
        total += power * eq_powers(&rho1, z) * horner(&poly, z.pow(ROWS as u64));
        power *= gamma;
    }
    if total != claim {
        return Err(Error::Rejected);
    }
    Ok(())
}

fn deep_fold(y: &[[Ef; ROWS]; DEEP], eq: &[Ef; ROWS]) -> [Ef; DEEP] {
    core::array::from_fn(|t| (0..ROWS).map(|i| eq[i] * y[t][i]).sum())
}
