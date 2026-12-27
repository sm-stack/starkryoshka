//! B1 core commitment, using the two BEEP codes with 128 and 32 rows.
//!
//! The verifier here performs the public part of the reduction. Its result
//! is a set of obligations, **not** an acceptance decision. Stage B binds
//! the machine transcript, both weighted sums of authenticated leaves,
//! the final polynomial digest and the last multilinear value.
use crate::{
    Error, Reader, Result, horner, point,
    verifier::{absorb_answers, draw_samples, sumcheck},
};
use starkryoshka_field::Ef;
use starkryoshka_transcript::{
    Keccak256Hasher as KH, Transcript,
    poseidon2::{Digest, decode},
};

/// Number of queries, counting repetitions.
pub const Q: [usize; 2] = [14, 10];
/// Keccak work before drawing the two query vectors.
pub const WORK: [u32; 2] = [24, 21];
/// Bytes crossing the recursive boundary.
pub const PUBLIC: usize = 5008;
/// Machine challenges and openings between the DEEP samples and the folds.
pub const MACHINE: usize = 107;
/// First-round interleaving log.
pub const K: usize = 7;
/// Two folding rounds followed by a terminal quadratic sumcheck.
pub const N: usize = 19;
/// Pinned width of the final polynomial.
pub const LAST: usize = 128;

fn start(statement: &[u8; 65], root: [u8; 32]) -> Result<Transcript<KH>> {
    let mut t = Transcript::init_with_mode(0, 0, 0, root, [0; 32], b"starkryoshka/b1/core/v1")?;
    t.absorb(b"publics", 0, statement)?;
    Ok(t)
}

/// Folded evaluation of the coefficient vector of a univariate evaluation.
fn powers(coins: &[Ef], mut x: Ef) -> Ef {
    let mut e = Ef::ONE;
    for &r in coins {
        e *= Ef::ONE + r * (x - Ef::ONE);
        x = x.square();
    }
    e
}

/// Public obligations of the two rounds and the seven terminal folds.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Reduction {
    /// State bound by the machine before deriving its bus challenges.
    pub seed: [u8; 32],
    /// Machine Fiat-Shamir draws and openings, checked by Stage B.
    pub machine: [Ef; MACHINE],
    /// Merkle commitments.
    pub roots: [Digest; 2],
    /// Final coefficient commitment.
    pub closing: Digest,
    /// In-order queries. Only the first Q[r] slots are used.
    pub indices: [[u64; 14]; 2],
    /// Point of the projected functional.
    pub coins: [Ef; N],
    /// Batch challenges. The first leaf has weight gamma^5.
    pub gamma: [Ef; 2],
    /// Claimed weighted sums of folded leaves.
    pub sums: [Ef; 2],
    /// Multilinear evaluation of the committed final coefficients.
    pub v: Ef,
}

/// Replay the PCS transcript and check the terminal identity. The caller
/// must also check every returned obligation.
///
/// # Errors
/// Reject invalid encodings, work or terminal equations.
#[allow(clippy::too_many_lines, reason = "fixed order of the two BEEP rounds")]
pub fn reduce(
    statement: &[u8; 65],
    raw: &[u8],
    projection: impl FnOnce(&[Ef; MACHINE], &[Ef; N]) -> Ef,
) -> Result<Reduction> {
    let mut reader = Reader(raw);
    let root = *reader.array()?;
    let mut t = start(statement, root)?;
    let (z0, b0) = draw_samples::<_, 7>(&mut t, b"beep/z0", b"beep/b0")?;
    let mut y0 = reader.exts()?;
    absorb_answers(&mut t, b"beep/y0", &y0)?;
    let seed = t.state();
    let machine: [Ef; MACHINE] = reader.exts()?;
    t.absorb_fields(b"machine", 0, &machine)?;
    let mut claim = horner(&machine[22..106], machine[106]);
    let mut coins = [Ef::ZERO; N];
    coins[..7].copy_from_slice(&sumcheck(&mut t, &mut reader, &mut claim, 0, &b0, &mut y0)?);
    let next = *reader.array()?;
    t.absorb_digest(b"beep/root1", 0, &next)?;
    let roots = [
        decode(&root).ok_or(Error::Encoding)?,
        decode(&next).ok_or(Error::Encoding)?,
    ];
    let (z1, b1) = draw_samples::<_, 5>(&mut t, b"beep/z1", b"beep/b1")?;
    let mut y1 = reader.exts()?;
    absorb_answers(&mut t, b"beep/y1", &y1)?;
    let mut indices = [[0; 14]; 2];
    let mut gamma = [Ef::ZERO; 2];
    let mut sums = [Ef::ZERO; 2];
    let mut closing = Digest::default();
    for r in 0..2 {
        let round = [0, 1][r];
        t.verify_grinding(round, WORK[r], reader.u64()?)?;
        t.challenge_indices(b"beep/query", round, 22 - round, &mut indices[r][..Q[r]])?;
        gamma[r] = t.challenge_field(b"beep/gamma", round)?;
        let mut g = gamma[r];
        for y in [y0, y1][r] {
            claim += g * y;
            g *= gamma[r];
        }
        sums[r] = reader.ext()?;
        claim += sums[r];
        t.absorb_field(b"leafsum", round, sums[r])?;
        if r == 0 {
            coins[7..12].copy_from_slice(&sumcheck(
                &mut t,
                &mut reader,
                &mut claim,
                7,
                &b1,
                &mut y1,
            )?);
            let digest = reader.array()?;
            closing = decode(digest).ok_or(Error::Encoding)?;
            t.absorb_digest(b"beep/pf", 0, digest)?;
        }
    }
    for (j, c) in (12..19).zip(&mut coins[12..]) {
        let m: [Ef; 2] = reader.exts()?;
        t.absorb_fields(b"closing", j, &m)?;
        *c = t.challenge_field(b"beep/fold", j)?;
        claim = m[0] + *c * (claim - m[0].double() - m[1] + *c * m[1]);
    }
    let v = reader.ext()?;
    let mut w = projection(&machine, &coins);
    for (r, z) in [z0, z1].into_iter().enumerate() {
        let mut g = gamma[r];
        for x in z.into_iter().chain(
            indices[r][..Q[r]]
                .iter()
                .map(|&i| Ef::from_base(point([0, 1][r], i))),
        ) {
            w += g * powers(&coins[[7, 12][r]..], x);
            g *= gamma[r];
        }
    }
    if !reader.0.is_empty() || claim != v * w {
        return Err(Error::Rejected);
    }
    Ok(Reduction {
        seed,
        machine,
        roots,
        closing,
        indices,
        coins,
        gamma,
        sums,
        v,
    })
}

#[cfg(feature = "prover")]
mod prove;
#[cfg(feature = "prover")]
pub use prove::Commitment;
