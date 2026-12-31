//! Dedicated four-table protocol. The fixed program is paired with main,
//! and the two late commitments are paired in a separate WHIR session.
//! The existing one- and two-table transcripts do not enter this module.
use super::{
    Coins, DEGREE, Digest, Ef, Fp, MAIN_OPENINGS, PublicInputs, Reader, Result, RvmError, StageA,
    StageATranscript, WhirParams, WhirVerifier, challenges, functional, horner, sumcheck_round,
};
use crate::air::{Arith, Native};
use starkryoshka_adapter_common::ZkVmId;
use starkryoshka_transcript::poseidon2::encode;

#[cfg(feature = "prover")]
mod prover;
#[cfg(feature = "prover")]
mod registered;
#[cfg(feature = "prover")]
pub use prover::{
    BaseTables, FixedCommitment, Prepared, Prover, fixed_commitment, prove, prove_prepared,
    prove_with_fixed,
};
#[cfg(feature = "prover")]
pub use registered::RegisteredTable;
#[cfg(feature = "leanvm")]
pub(crate) use registered::Wiring;
#[cfg(all(test, feature = "prover"))]
mod tests;

/// `Q_m` has 63 × 3 coefficients followed by `Q_n` with 127 × 2.
pub const QUOTIENT: usize = 443;
/// One uncompressed row opening for each of fixed, main, late-1 and late-2.
pub type Openings<V = Ef> = [[V; MAIN_OPENINGS]; 4];
/// Root and first coefficient (the WHIR point claim at zero).
pub type Commitment = (Digest, Fp);

/// Commitment and opening parameters chosen by a dedicated AIR.
pub type Schedule = WhirParams<'static>;

pub use starkryoshka_whir::{
    DUAL_N22 as N22, DUAL_N25 as N25, DUAL_N25_WORK18 as AGG4_N25, DUAL_N26 as N26,
    DUAL_N26_WORK22 as AGG4_N26,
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
        let p = air.schedule();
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
pub struct Lookup<V = Ef> {
    /// beta^0 through beta^192.
    pub powers: [V; 193],
    /// Pole.
    pub gamma: V,
}
impl<V: Copy> Lookup<V> {
    pub(crate) fn new(a: &mut impl Arith<V = V>, beta: V, gamma: V) -> Self {
        let mut powers = [a.one(); 193];
        for i in 1..powers.len() {
            powers[i] = a.mul(powers[i - 1], beta);
        }
        Self { powers, gamma }
    }
}
/// Coins available after main, before any quotient coefficient.
pub struct Early<V = Ef> {
    /// Main bus.
    pub bus: Lookup<V>,
    /// Node batching scalar.
    pub rho: V,
}
/// Coins and public evaluation available for the first late table.
pub struct Point<V = Ef> {
    /// Main-table challenges.
    pub early: Early<V>,
    /// Binary word variable.
    pub z: V,
    /// Cubic extension variable.
    pub w: V,
    /// `Q*_m(z,w)m(z) + Q*_n(z,w)n(w)`.
    pub quotient: V,
}
impl<V: Copy> Point<V> {
    pub(crate) fn new(
        a: &mut impl Arith<V = V>,
        early: Early<V>,
        [z, w]: [V; 2],
        coeffs: &[V; QUOTIENT],
    ) -> Self {
        let zero = a.zero();
        let one = a.one();
        let mut eval = |poly: &[V], stride| {
            poly.chunks_exact(stride).rev().fold(zero, |sum, row| {
                let value = row.iter().rev().fold(zero, |acc, &v| a.fma(acc, z, v));
                a.fma(sum, w, value)
            })
        };
        let qm = eval(&coeffs[..189], 63);
        let qn = eval(&coeffs[189..], 127);
        let z2 = a.mul(z, z);
        let z3 = a.mul(z2, z);
        let z4 = a.mul(z2, z2);
        let z64 = (0..4).fold(z4, |v, _| a.mul(v, v));
        let mx = a.sum(&[z64, z4, z3, z, one]);
        let w2 = a.mul(w, w);
        let w3 = a.mul(w2, w);
        let ny = a.sum(&[w3, w, one]);
        let quotient = a.dot(&[(qm, mx), (qn, ny)], zero);
        Self {
            early,
            z,
            w,
            quotient,
        }
    }
}
/// Public inputs to the constraint evaluator.
pub struct Relation<V = Ef> {
    /// First round and quotient.
    pub point: Point<V>,
    /// Independent lookup challenges after late-1.
    pub bus: Lookup<V>,
    /// Constraint batch sampled after late-2.
    pub alpha: V,
    /// The nine public statement words.
    pub public: [V; 9],
}

/// Dedicated relation, fixed by the verifier. Each constraint has row
/// degree at most eight and batch degree below 4096.
pub trait Air {
    /// Identifier fixed at circuit construction, checked by both verifiers.
    fn zkvm_id(&self) -> ZkVmId;
    /// Fixed WHIR profile for both pairs, shared by key derivation and verification.
    fn schedule(&self) -> Schedule;
    /// Canonical, length-framed description of this relation and admitted shapes.
    type Shape: AsRef<[u8]>;
    /// Fixed shape and circuit version.
    fn shape(&self) -> Self::Shape;
    /// One batched polynomial on the four table openings.
    fn evaluate<A: Arith>(
        &self,
        a: &mut A,
        row: &Openings<A::V>,
        relation: &Relation<A::V>,
    ) -> A::V;

    /// Prover samples on `at + j * step`. At round zero both endpoints
    /// vanish. Otherwise Gruen's claim supplies the omitted endpoint.
    #[cfg(feature = "prover")]
    fn samples<A: Arith<V = Ef>>(
        &self,
        a: &mut A,
        at: &mut Openings,
        step: &Openings,
        relation: &Relation,
        omit: usize,
    ) -> [Ef; DEGREE + 1] {
        core::array::from_fn(|i| {
            if i != 0 {
                starkryoshka_field::packed::advance(at.as_flattened_mut(), step.as_flattened());
            }
            if (i == omit && omit < 2) || (omit == 2 && i < 2) {
                Ef::ZERO
            } else {
                self.evaluate(a, at, relation)
            }
        })
    }
}

/// The relation of `A` with more work per query round: [`AGG4_N25`] in place
/// of [`N25`] and [`AGG4_N26`] in place of [`N26`]. First proofs below an
/// [`crate::aggregate::Aggregate4`] need it, see
/// [`crate::aggregate::Aggregate4::admits`].
///
/// Tables, constraints and their shape are those of `A`, and so is the fixed
/// commitment. [`Key::vk`] hashes the work of every round, so the same client
/// has another key and program here. A proof for one never verifies for the
/// other.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MoreWork<A> {
    air: A,
    schedule: Schedule,
}

impl<A: Air> MoreWork<A> {
    /// `None` for a relation with any other schedule.
    #[must_use]
    pub fn new(air: A) -> Option<Self> {
        let schedule = match air.schedule() {
            N25 => AGG4_N25,
            N26 => AGG4_N26,
            _ => return None,
        };
        Some(Self { air, schedule })
    }
}

impl<A: Air> Air for MoreWork<A> {
    type Shape = A::Shape;
    fn zkvm_id(&self) -> ZkVmId {
        self.air.zkvm_id()
    }
    fn schedule(&self) -> Schedule {
        self.schedule
    }
    fn shape(&self) -> Self::Shape {
        self.air.shape()
    }
    fn evaluate<B: Arith>(
        &self,
        a: &mut B,
        row: &Openings<B::V>,
        relation: &Relation<B::V>,
    ) -> B::V {
        self.air.evaluate(a, row, relation)
    }
    #[cfg(feature = "prover")]
    fn samples<B: Arith<V = Ef>>(
        &self,
        a: &mut B,
        at: &mut Openings,
        step: &Openings,
        relation: &Relation,
        omit: usize,
    ) -> [Ef; DEGREE + 1] {
        self.air.samples(a, at, step, relation, omit)
    }
}

fn begin(air: &impl Air, key: &Key, public: PublicInputs) -> Result<StageATranscript> {
    if public.zkvm_id != air.zkvm_id() || public.program_vkey != key.vk(air)? {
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
        bus: Lookup::new(&mut Native, beta, gamma),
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
    Ok(Lookup::new(&mut Native, beta, gamma))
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
        public: super::public_words(public).map(Ef::from_base),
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
    let policy = air.schedule();
    let mut t = begin(air, key, public)?;
    let mut input = Reader(proof);
    let main = (input.digest()?, input.base()?);
    let early = main_coins(&mut t, main)?;
    let q = input.fields()?;
    let point = Point::new(&mut Native, early, bind_quotient(&mut t, &q)?, &q);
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
    if air.evaluate(&mut Native, &open, &relation) != claim {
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
