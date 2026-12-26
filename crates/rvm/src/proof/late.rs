//! Dedicated four-table protocol. The fixed program is paired with main,
//! and the two late commitments are paired in a separate WHIR session.
//! The existing one- and two-table transcripts do not enter this module.
use super::{
    Coins, DEGREE, Digest, Ef, Fp, MAIN_OPENINGS, PublicInputs, Reader, Result, RvmError, StageA,
    StageATranscript, WhirParams, WhirVerifier, WrapMode, challenges, functional, horner,
    sumcheck_round,
};
use starkryoshka_adapter_common::ZkVmId;
use starkryoshka_transcript::poseidon2::encode;

#[cfg(feature = "prover")]
mod prover;
#[cfg(feature = "prover")]
pub use prover::{Prover, fixed_commitment, prove};
#[cfg(all(test, feature = "prover"))]
mod tests;

/// `Q_m` has 63 × 3 coefficients followed by `Q_n` with 127 × 2.
pub const QUOTIENT: usize = 443;
/// One uncompressed row opening for each of fixed, main, late-1 and late-2.
pub type Openings = [[Ef; MAIN_OPENINGS]; 4];
/// Root and first coefficient (the WHIR point claim at zero).
pub type Commitment = (Digest, Fp);

/// Track 2 n26 profile. Both pairs use this same schedule.
pub const N26: WhirParams<'static> = WhirParams {
    log_degree: 26,
    log_inv_rate: 4,
    folding_factors: &[4; 5],
    domain_shrink: &[2, 2, 2, 2, 1],
    num_queries: &[58, 39, 30, 24, 21],
    grinding_bits_queries: &[24, 24, 22, 20, 20],
    num_ood_samples: &[1; 4],
    batch_size: 2,
    constraint_degree: 3,
    hash_size_bits: 256,
    wrap_mode: WrapMode::NonZk,
    frontier_depth: 0,
    min_zk_blinding_dof: 0,
};

/// Registration inputs. The admitted shape belongs to the relation, never
/// to the supplied proof.
#[derive(Clone, Copy)]
pub struct Key {
    /// Binary guest commitment.
    pub bytecode: Digest,
    /// Exact upstream IV bytes.
    pub iv: [u8; 32],
    /// Authenticated wiring table.
    pub fixed: Commitment,
}

impl Key {
    /// Fixed program identity for the innermost I-5 step.
    ///
    /// # Errors
    /// Rejects an invalid description.
    pub fn program(&self, air: &impl Air) -> Result<Digest> {
        Ok(StageATranscript::description(&[
            b"starkryoshka/leanvm/program/v2",
            &self.vk(air)?,
        ])?)
    }
    /// Canonical program key for registration.
    ///
    /// # Errors
    /// Rejects an invalid description.
    pub fn vk(&self, air: &impl Air) -> Result<[u8; 32]> {
        let p = schedule(air);
        let shape = air.shape();
        let policy = StageATranscript::description(&[
            b"starkryoshka/leanvm/policy/v2",
            shape.as_ref(),
            &p.log_degree.to_be_bytes(),
            &p.log_inv_rate.to_be_bytes(),
            p.folding_factors,
            p.domain_shrink,
            p.num_queries,
            p.grinding_bits_queries,
            p.num_ood_samples,
            &encode(self.fixed.0),
            &self.fixed.1.to_be_bytes(),
        ])?;
        Ok(encode(StageATranscript::description(&[
            b"starkryoshka/leanvm/vk/v2",
            &encode(self.bytecode),
            &self.iv,
            &encode(policy),
        ])?))
    }
}

/// Lookup challenges, including the powers needed to fingerprint a
/// bit decomposition. The tuple discriminator uses the constant term.
pub struct Lookup {
    /// beta^0 through beta^192.
    pub powers: [Ef; 193],
    /// Pole.
    pub gamma: Ef,
}
impl Lookup {
    fn new(beta: Ef, gamma: Ef) -> Self {
        let mut next = Ef::ONE;
        let powers = core::array::from_fn(|_| {
            let v = next;
            next *= beta;
            v
        });
        Self { powers, gamma }
    }
}
/// Coins available after main, before any quotient coefficient.
pub struct Early {
    /// Main bus.
    pub bus: Lookup,
    /// Node batching scalar.
    pub rho: Ef,
}
/// Coins and public evaluation available for the first late table.
pub struct Point {
    /// Main-table challenges.
    pub early: Early,
    /// Binary word variable.
    pub z: Ef,
    /// Cubic extension variable.
    pub w: Ef,
    /// Q*_m(z,w)m(z) + Q*_n(z,w)n(w).
    pub quotient: Ef,
}
impl Point {
    fn new(early: Early, [z, w]: [Ef; 2], q: &[Ef; QUOTIENT]) -> Self {
        let eval = |poly: &[Ef], stride| {
            poly.chunks_exact(stride)
                .rev()
                .fold(Ef::ZERO, |s, c| s * w + horner(c, z))
        };
        let mx = z.pow(64) + z.pow(4) + z.pow(3) + z + Ef::ONE;
        let ny = w.pow(3) + w + Ef::ONE;
        let quotient = eval(&q[..189], 63) * mx + eval(&q[189..], 127) * ny;
        Self {
            early,
            z,
            w,
            quotient,
        }
    }
}
/// Public inputs to the constraint evaluator.
pub struct Relation {
    /// First round and quotient.
    pub point: Point,
    /// Independent lookup challenges after late-1.
    pub bus: Lookup,
    /// Constraint batch sampled after late-2.
    pub alpha: Ef,
    /// The nine public statement words.
    pub public: [Fp; 9],
}

/// Dedicated relation, fixed by the verifier. Each constraint has row
/// degree at most eight and batch degree below 4096.
pub trait Air {
    /// Canonical, length-framed description of this relation and admitted shapes.
    type Shape: AsRef<[u8]>;
    /// Fixed shape and circuit version.
    fn shape(&self) -> Self::Shape;
    /// One batched polynomial on the four table openings.
    fn evaluate(&self, row: &Openings, relation: &Relation) -> Ef;
    #[cfg(test)]
    #[doc(hidden)]
    fn small_test(&self) -> bool {
        false
    }
}

fn schedule(air: &impl Air) -> WhirParams<'static> {
    #[cfg(not(test))]
    let _ = air;
    #[cfg(test)]
    if air.small_test() {
        return WhirParams {
            log_degree: 14,
            log_inv_rate: 4,
            folding_factors: &[4; 2],
            domain_shrink: &[2, 1],
            num_queries: &[4, 3],
            grinding_bits_queries: &[4; 2],
            num_ood_samples: &[1],
            ..N26
        };
    }
    N26
}

fn begin(air: &impl Air, key: &Key, public: PublicInputs) -> Result<StageATranscript> {
    if public.zkvm_id != ZkVmId::LeanVm || public.program_vkey != key.vk(air)? {
        return Err(RvmError::Statement);
    }
    let mut t = StageATranscript::new([super::TRANSCRIPT_TAG, Fp::ZERO, Fp::ZERO, Fp::ZERO]);
    t.absorb_fields(b"program", 0, &key.program(air)?.map(Ef::from_base))?;
    t.absorb_fields(
        b"statement",
        0,
        &super::public_words(public).map(Ef::from_base),
    )?;
    Ok(t)
}

// This backend ignores the API labels. Put each phase tag in the message.
fn table(t: &mut StageATranscript, index: u64, (root, first): Commitment) {
    t.absorb_base_fields(&[
        root[0],
        root[1],
        root[2],
        root[3],
        Fp::ZERO,
        Fp::ZERO,
        first,
        Fp::ZERO,
        Fp::ZERO,
        Fp::from_u64(index),
    ]);
}
fn main_coins(t: &mut StageATranscript, main: Commitment) -> Result<Early> {
    table(t, 1, main);
    let [beta, gamma, rho] = challenges(t, b"main")?;
    Ok(Early {
        bus: Lookup::new(beta, gamma),
        rho,
    })
}
fn bind_quotient(t: &mut StageATranscript, q: &[Ef; QUOTIENT]) -> Result<[Ef; 2]> {
    t.absorb_base_fields(&[
        Fp::from_u64(2),
        Fp::ZERO,
        Fp::ZERO,
        Fp::from_u64(QUOTIENT as u64),
    ]);
    t.absorb_fields(b"quotient", 0, q)?;
    challenges(t, b"point")
}
fn second_bus(t: &mut StageATranscript, late: Commitment) -> Result<Lookup> {
    table(t, 3, late);
    let [beta, gamma] = challenges(t, b"late-1")?;
    Ok(Lookup::new(beta, gamma))
}
fn finish(
    t: &mut StageATranscript,
    public: PublicInputs,
    point: Point,
    bus: Lookup,
    late: Commitment,
) -> Result<Relation> {
    table(t, 4, late);
    let [alpha] = challenges(t, b"late-2")?;
    Ok(Relation {
        point,
        bus,
        alpha,
        public: super::public_words(public),
    })
}
fn batch(t: &mut StageATranscript, open: &Openings) -> Result<(Ef, Digest)> {
    t.absorb_fields(b"openings", 0, open.as_flattened())?;
    let [eta] = challenges(t, b"eta")?;
    t.absorb_base_fields(&[Fp::from_u64(5)]);
    Ok((eta, t.state()))
}
fn continuation(state: Digest) -> Digest {
    let mut t = StageATranscript::new(state);
    t.absorb_base_fields(&[Fp::from_u64(6)]);
    t.state()
}

struct Batch<'a> {
    policy: WhirParams<'static>,
    point: &'a [Ef],
    eta: Ef,
    open: &'a Openings,
    commitments: [Commitment; 4],
}
impl Batch<'_> {
    fn verify_pair(&self, index: usize, context: Digest, bytes: &[u8]) -> Result<Digest> {
        let setup = self.commitments[index];
        let witness = self.commitments[index + 1];
        WhirVerifier::<StageA>::verify_direct_dual_state(
            self.policy,
            context,
            witness.0,
            setup.0,
            Ef::from_base(witness.1),
            Ef::from_base(setup.1),
            horner(&self.open[index + 1], self.eta),
            horner(&self.open[index], self.eta),
            bytes,
            |coins, poly| Ok(functional(self.point, self.eta, coins) * poly[0]),
        )
        .map_err(|_| RvmError::Whir)
    }
}

/// Verify both commitment pairs and the intervening sumcheck. The
/// verifier alone selects the relation and parameters.
///
/// # Errors
/// Rejects a different key, malformed input, failed relation or invalid opening.
pub fn verify(air: &impl Air, key: &Key, public: PublicInputs, proof: &[u8]) -> Result<()> {
    let policy = schedule(air);
    let mut t = begin(air, key, public)?;
    let mut input = Reader(proof);
    let main = (input.digest()?, input.base()?);
    let early = main_coins(&mut t, main)?;
    let q = input.fields()?;
    let point = Point::new(early, bind_quotient(&mut t, &q)?, &q);
    let first = (input.digest()?, input.base()?);
    let bus = second_bus(&mut t, first)?;
    let second = (input.digest()?, input.base()?);
    let relation = finish(&mut t, public, point, bus, second)?;
    let mut point = [Ef::ZERO; 20];
    let point = &mut point[..policy.log_degree as usize - 6];
    t.challenge_fields(b"row", 0, point)?;
    let mut claim = Ef::ZERO;
    for (i, x) in point.iter_mut().enumerate() {
        let message: [Ef; DEGREE] = input.fields()?;
        *x = sumcheck_round(&mut t, b"zerocheck", i, &message, *x, &mut claim)?;
    }
    let open = [
        input.fields()?,
        input.fields()?,
        input.fields()?,
        input.fields()?,
    ];
    if air.evaluate(&open, &relation) != claim {
        return Err(RvmError::Relation);
    }
    let (eta, context) = batch(&mut t, &open)?;
    let split = u32::from_be_bytes(input.word()?) as usize;
    let (late, base) = input.0.split_at_checked(split).ok_or(RvmError::Encoding)?;
    let batch = Batch {
        policy,
        point,
        eta,
        open: &open,
        commitments: [key.fixed, main, first, second],
    };
    let state = batch.verify_pair(2, context, late)?;
    batch.verify_pair(0, continuation(state), base)?;
    Ok(())
}
