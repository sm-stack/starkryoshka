//! WHIR over low-bit-first multilinear tables and shifted Reed–Solomon codes.
//! Parameters, claims and commitment roots are trusted verifier inputs.
#![cfg_attr(not(feature = "std"), no_std)]

#[cfg(feature = "alloc")]
extern crate alloc;
#[cfg(feature = "prover")]
pub mod accelerator;
mod mode;
#[cfg(feature = "prover")]
mod prover;
#[cfg(feature = "prover")]
mod rank;
mod suite;
mod verifier;
#[cfg(feature = "prover")]
pub use mode::sample_zk_mask;
pub use mode::{BlindingError, WrapMode, ZkBlindingBudget, validate_zk_dof};
#[cfg(feature = "prover")]
pub use prover::{Committed, SharedSetup, StagedSetup, Tensor, evaluate};
pub use suite::StageA;
pub use verifier::{WhirVerifier, algebraic_inner};

#[cfg(feature = "alloc")]
use alloc::vec::Vec;
use starkryoshka_field::{Ef, Fp};
use starkryoshka_merkle::MerkleError;
use starkryoshka_transcript::{Digest, Hasher, TranscriptError, protocol::Coins};
use suite::Backend;

const MAX_Q: usize = 128;
// Every draw, including repetitions, plus one OOD per transition.
const MAX_TERMS: usize = 128 + 62 + 41 + 31 + 25 + 4;
const MAX_N: usize = 26;
const MAX_BLOCK: usize = 32;
const MAX_FINAL: usize = 512;
const SETUP: u8 = 128;

/// Public schedule. Use generated values for production. Structural checks
/// cannot certify a custom schedule's soundness.
#[derive(Debug, Clone, Copy, Eq, PartialEq)]
pub struct WhirParams<'a> {
    /// Logarithm of the logical input table length.
    pub log_degree: u32,
    /// Initial log blowup.
    pub log_inv_rate: u32,
    /// Variables eliminated per iteration.
    pub folding_factors: &'a [u8],
    /// Logarithmic domain reductions.
    pub domain_shrink: &'a [u8],
    /// Number of draws before deduplication.
    pub num_queries: &'a [u8],
    /// Leading zero bits per query phase.
    pub grinding_bits_queries: &'a [u8],
    /// OOD counts per transition.
    pub num_ood_samples: &'a [u8],
    /// One witness or witness plus setup.
    pub batch_size: u8,
    /// Upper bound on sumcheck degree.
    pub constraint_degree: u8,
    /// Digest width in bits.
    pub hash_size_bits: u32,
    /// Pinned privacy policy.
    pub wrap_mode: WrapMode,
    /// Zero for a full path or nine for setup pruning.
    pub frontier_depth: u8,
    /// Required mask dimension for this encoding.
    pub min_zk_blinding_dof: u32,
}

/// One dual opening of the dedicated SP1 AIR.
pub const DUAL_N26: WhirParams<'static> = WhirParams {
    log_degree: 26,
    log_inv_rate: 2,
    folding_factors: &[4; 5],
    domain_shrink: &[2, 2, 2, 2, 1],
    num_queries: &[128, 62, 41, 31, 25],
    grinding_bits_queries: &[16; 5],
    num_ood_samples: &[1; 4],
    batch_size: 2,
    constraint_degree: 3,
    hash_size_bits: 256,
    wrap_mode: WrapMode::NonZk,
    frontier_depth: 0,
    min_zk_blinding_dof: 0,
};

/// leanVM uses eight cosets at the same initial domain size as SP1.
/// The four folds leave 512 coefficients.
pub const DUAL_N25: WhirParams<'static> = WhirParams {
    log_degree: 25,
    log_inv_rate: 3,
    folding_factors: &[4; 4],
    domain_shrink: &[2, 2, 2, 1],
    num_queries: &[88, 52, 36, 28],
    grinding_bits_queries: &[16; 4],
    num_ood_samples: &[1; 3],
    ..DUAL_N26
};

/// One dual opening of the dedicated `ZisK` AIR. The bridge has its own schedule.
pub const DUAL_N22: WhirParams<'static> = WhirParams {
    log_degree: 22,
    folding_factors: &[4; 4],
    domain_shrink: &[2, 2, 2, 1],
    num_queries: &[128, 62, 41, 31],
    grinding_bits_queries: &[16; 4],
    num_ood_samples: &[1; 3],
    ..DUAL_N26
};

/// [`DUAL_N25`] with more work per round, for first proofs below an aggregate
/// of four.
pub const DUAL_N25_WORK18: WhirParams<'static> = WhirParams {
    grinding_bits_queries: &[18; 4],
    ..DUAL_N25
};

/// [`DUAL_N26`] with more work per round, for the same use.
pub const DUAL_N26_WORK22: WhirParams<'static> = WhirParams {
    grinding_bits_queries: &[22; 5],
    ..DUAL_N26
};

/// Public multilinear evaluation at a common point. Use zero for absent setup.
#[derive(Clone, Copy)]
pub struct Claim<'a> {
    /// Point in least significant variable first order.
    pub point: &'a [Ef],
    /// Claimed witness evaluation.
    pub value: Ef,
    /// Claimed setup evaluation.
    pub setup: Ef,
}

/// Inner product with a contiguous slice of the logical witness. Dual
/// proofs bind the corresponding setup inner product before batching.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LinearClaim<'a> {
    /// First logical index, before private expansion.
    pub offset: usize,
    /// Nonempty coefficients, with implicit zeros outside the slice.
    pub weights: &'a [Ef],
    /// Claimed witness inner product.
    pub value: Ef,
}

/// External binding for the PCS instance.
#[derive(Clone, Copy)]
pub struct Statement<'a, D = Digest> {
    /// Pinned digest of the enclosing protocol and public statement.
    pub context: D,
    /// Pinned fixed tree root, zero for witness only.
    pub setup_root: D,
    /// Previously committed witness root.
    pub witness_root: D,
    /// Public evaluation claims.
    pub claims: &'a [Claim<'a>],
    /// Optional final functional, batched after all point claims.
    pub linear: Option<LinearClaim<'a>>,
}

#[cfg(feature = "alloc")]
/// Canonical proof, excluding the public statement and commitments.
pub struct Proof(Vec<u8>);
#[cfg(feature = "alloc")]
impl Proof {
    /// Decode using the statement and transcript, authenticating every opening.
    ///
    /// # Errors
    /// Returns the same errors as the allocation-free verifier.
    pub fn decode<H: Hasher>(
        params: WhirParams,
        statement: Statement,
        frontier: Option<&[Digest]>,
        bytes: Vec<u8>,
    ) -> Result<Self> {
        WhirVerifier::<H>::verify(params, statement, frontier, &bytes)?;
        Ok(Self(bytes))
    }
    /// Take the compact wire bytes.
    #[must_use]
    pub fn encode(self) -> Vec<u8> {
        self.0
    }
    #[cfg(feature = "prover")]
    fn field(&mut self, v: Ef) {
        self.0.extend(v.to_be_bytes());
    }
}

/// A protocol, wire, entropy or authentication failure.
#[derive(Debug, Clone, Copy, Eq, PartialEq)]
pub enum Error {
    /// Unsupported or inconsistent configuration.
    Params,
    /// Incorrect input shape or evaluation.
    Claim,
    /// Truncated, noncanonical or trailing proof data.
    Encoding,
    /// Authentication failed.
    Merkle(MerkleError),
    /// Challenge or nonce failed.
    Transcript(TranscriptError),
    /// A sumcheck or final opening failed.
    Relation,
    /// The required independent mask span could not be certified.
    MaskRank,
    /// OS entropy unavailable.
    Entropy,
}
impl From<MerkleError> for Error {
    fn from(e: MerkleError) -> Self {
        Self::Merkle(e)
    }
}
impl From<TranscriptError> for Error {
    fn from(e: TranscriptError) -> Self {
        Self::Transcript(e)
    }
}
impl core::fmt::Display for Error {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(f, "WHIR {self:?}")
    }
}
impl core::error::Error for Error {}
type Result<T> = core::result::Result<T, Error>;

impl WhirParams<'_> {
    fn zk(self) -> bool {
        self.wrap_mode == WrapMode::Zk
    }
    fn n(self) -> u32 {
        self.log_degree + u32::from(self.zk())
    }
    fn domain(self, i: usize) -> u32 {
        self.n() + self.log_inv_rate
            - self.domain_shrink[..i]
                .iter()
                .map(|&x| u32::from(x))
                .sum::<u32>()
    }
    fn k(self, i: usize) -> u32 {
        u32::from(self.folding_factors[i])
    }
    fn height(self, i: usize) -> u32 {
        self.domain(i) - self.k(i)
    }
    fn rounds(self) -> usize {
        self.folding_factors.len()
    }
    /// Check dimensions, local resource bounds and the expanded private budget.
    ///
    /// # Errors
    /// Rejects malformed shapes, unsupported sizes and insufficient masks.
    pub fn validate(self) -> Result<()> {
        self.validate_suite(false)
    }
    fn validate_suite(self, algebraic: bool) -> Result<()> {
        let m = self.rounds();
        // Only the pinned algebraic pairs need the larger verifier buffers.
        let dedicated = algebraic
            && [
                DUAL_N26,
                DUAL_N25,
                DUAL_N22,
                DUAL_N25_WORK18,
                DUAL_N26_WORK22,
            ]
            .contains(&self);
        if !(2..=5).contains(&m)
            || self.num_queries.len() != m
            || m - 1
                + self
                    .num_queries
                    .iter()
                    .map(|&q| usize::from(q))
                    .sum::<usize>()
                > MAX_TERMS
            || self.grinding_bits_queries.len() != m
            || self.domain_shrink.len() != m
            || self.num_ood_samples.len() != m - 1
            || self.num_ood_samples.iter().any(|&s| s != 1)
            || (!dedicated
                && (m > 4
                    || !(1..=24).contains(&self.log_degree)
                    || self.num_queries.iter().any(|&q| q > 64)))
            || !(1..=12).contains(&self.log_inv_rate)
            || !matches!(self.batch_size, 1 | 2)
            || self.constraint_degree != 3
            || self.hash_size_bits != 256
            || (algebraic && self.frontier_depth != 0)
            || !matches!((self.batch_size, self.frontier_depth), (1 | 2, 0) | (2, 9))
        {
            return Err(Error::Params);
        }
        let mut degree = self.n();
        let mut exposure = 3 * 64;
        if self.domain(0) > 32 {
            return Err(Error::Params);
        }
        for i in 0..m {
            let k = self.k(i);
            let delta = self.domain_shrink[i];
            let q = self.num_queries[i];
            if !(1..=5).contains(&k)
                || k > degree
                || !matches!(delta, 1 | 2)
                || u32::from(delta) > k
                || self.height(i) > 32
                || (algebraic && !self.height(i).is_multiple_of(2))
                || q == 0
                || usize::from(q) > MAX_Q
                || u64::from(q) > 1u64 << self.height(i)
                || self.grinding_bits_queries[i] > 63
            {
                return Err(Error::Params);
            }
            degree -= k;
            exposure +=
                (u32::from(q) << k) * if i == 0 { 1 } else { 3 } + 3 * (2 * k + u32::from(i > 0));
        }
        if 1 << degree > MAX_FINAL || self.height(0) < u32::from(self.frontier_depth) {
            return Err(Error::Params);
        }
        exposure += 3 << degree;
        if self.zk()
            && (self.min_zk_blinding_dof < exposure
                || ZkBlindingBudget::new(1 << self.log_degree, self.min_zk_blinding_dof).is_err())
        {
            return Err(Error::Params);
        }
        Ok(())
    }
}

struct Start<H: Backend> {
    t: H::Channel,
    alpha: Ef,
    beta: Ef,
    claim: Ef,
}
#[cfg(all(test, feature = "prover"))]
fn start<H: Backend>(
    p: WhirParams,
    s: Statement<H::Digest>,
    linear_setup: Option<Ef>,
) -> Result<Start<H>> {
    initialize::<H>(p, s, linear_setup, None)
}

// The direct variant binds a functional derived entirely from the context.
// The point claim fixes slot zero to one for homogeneous affine wiring.
fn initialize<H: Backend>(
    p: WhirParams,
    s: Statement<H::Digest>,
    linear_setup: Option<Ef>,
    direct: Option<(Ef, Ef)>,
) -> Result<Start<H>> {
    p.validate_suite(H::ALGEBRAIC)?;
    if direct.is_some() && (p.zk() || s.linear.is_some() || s.claims.len() != 1) {
        return Err(Error::Params);
    }
    if linear_setup.is_some() != (p.batch_size == 2 && s.linear.is_some()) {
        return Err(Error::Claim);
    }
    if s.claims.is_empty()
        || s.claims.len() > 64
        || (p.batch_size == 1 && s.setup_root != H::Digest::default())
    {
        return Err(Error::Claim);
    }
    let mut t = H::channel(p, s)?;
    for (j, c) in (0u32..).zip(s.claims) {
        if c.point.len() != p.log_degree as usize || (p.batch_size == 1 && c.setup != Ef::ZERO) {
            return Err(Error::Claim);
        }
        if !H::ALGEBRAIC {
            t.absorb_fields(b"point", j, c.point)?;
            t.absorb_fields(b"values", j, &[c.value, c.setup])?;
        }
    }
    if let Some(l) = s.linear {
        if l.weights.is_empty()
            || l.offset
                .checked_add(l.weights.len())
                .is_none_or(|end| end > 1 << p.log_degree)
        {
            return Err(Error::Claim);
        }
        if !H::ALGEBRAIC {
            let j = round(s.claims.len());
            t.absorb(b"offset", j, &round(l.offset).to_be_bytes())?;
            t.absorb_fields(b"linear", j, l.weights)?;
            t.absorb_field(b"value", j, l.value)?;
            if let Some(fixed) = linear_setup {
                t.absorb_field(b"linear-setup", j, fixed)?;
            }
        }
    }
    if let Some((value, setup_value)) = direct {
        t.absorb_field(b"direct", 0, value)?;
        if p.batch_size == 2 {
            t.absorb_field(b"direct-setup", 0, setup_value)?;
        } else if setup_value != Ef::ZERO {
            return Err(Error::Claim);
        }
    }
    let [alpha, beta] = if H::COMPACT {
        let mut coins = [Ef::ZERO; 2];
        t.challenge_fields(b"alpha-beta", 0, &mut coins)?;
        coins
    } else {
        [
            t.challenge_field(b"alpha", 0)?,
            t.challenge_field(b"beta", 0)?,
        ]
    };
    let linear_value = match (s.linear, direct) {
        (Some(l), None) => l.value + alpha * linear_setup.unwrap_or_default(),
        (None, Some((vw, vs))) => vw + alpha * vs,
        (None, None) => Ef::ZERO,
        (Some(_), Some(_)) => return Err(Error::Params),
    };
    let claim = s.claims.iter().rev().fold(linear_value, |acc, c| {
        acc * beta + c.value + alpha * c.setup
    });
    Ok(Start {
        t,
        alpha,
        beta,
        claim,
    })
}

fn interpolate(a: Ef, b: Ef, r: Ef) -> Ef {
    a + r * (b - a)
}
fn horner(f: &[Ef], x: Ef) -> Ef {
    f.iter().rev().fold(Ef::ZERO, |v, &c| v * x + c)
}
fn root(log: u32) -> Result<Fp> {
    Fp::two_adic_root_of_unity(log).map_err(|_| Error::Params)
}
#[cfg(feature = "prover")]
fn base_point(p: WhirParams, i: usize, index: u64) -> Result<Fp> {
    Ok(Fp::COSET_SHIFT * root(p.domain(i))?.pow_u64(index))
}

fn ood(t: &mut impl Coins, round: u32, degree: u32, domain: u32) -> Result<Ef> {
    let shift = Ef::BASE_GENERATOR.pow(1 << domain);
    Ok(t.challenge_field_with_filter(b"ood", round, |x| {
        x.pow_u64(1 << degree) != Ef::ONE && x.pow_u64(1 << domain) != shift
    })?)
}

fn sumcheck(
    transcript: &mut impl Coins,
    step: u32,
    values: [Ef; 2],
    claim: &mut Ef,
    zk: bool,
) -> Result<Ef> {
    transcript.absorb_fields(b"sc", step, &values)?;
    let r = transcript.challenge_field(if zk && step == 0 { b"rho_zk" } else { b"fold" }, step)?;
    if zk && (r == Ef::ZERO || r == Ef::ONE) {
        return Err(Error::MaskRank);
    }
    let [h0, h2] = values;
    let h1 = *claim - h0;
    let half = Ef::HALF;
    *claim = interpolate(h0, h1, r) + r * (r - Ef::ONE) * (h0 + h2 - h1.double()) * half;
    Ok(r)
}

struct Queries {
    draws: [u64; MAX_Q],
    sorted: [u64; MAX_Q],
    unique: usize,
    count: usize,
}
impl Queries {
    fn sample(t: &mut impl Coins, p: WhirParams, i: usize) -> Result<Self> {
        let count = usize::from(p.num_queries[i]);
        let mut draws = [0; MAX_Q];
        t.challenge_indices(b"query", round(i), p.height(i), &mut draws[..count])?;
        let mut sorted = draws;
        sorted[..count].sort_unstable();
        let mut unique = 0;
        for j in 0..count {
            if unique == 0 || sorted[j] != sorted[unique - 1] {
                sorted[unique] = sorted[j];
                unique += 1;
            }
        }
        Ok(Self {
            draws,
            sorted,
            unique,
            count,
        })
    }
    fn indices(&self) -> &[u64] {
        &self.sorted[..self.unique]
    }
    fn position(&self, j: usize) -> Result<usize> {
        self.indices()
            .binary_search(&self.draws[j])
            .map_err(|_| Error::Encoding)
    }
}

// All callers use a validated iteration or variable index below 32.
fn round(i: usize) -> u32 {
    u32::try_from(i).unwrap_or(u32::MAX)
}
fn tree_id(i: usize) -> u8 {
    round(i).to_le_bytes()[0]
}

#[cfg(all(test, feature = "prover"))]
mod tests;
