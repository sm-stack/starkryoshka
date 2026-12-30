//! Reduction from the v5g transcript to W, wiring, and T, in that order.
pub mod circuit;
#[cfg(feature = "prover")]
pub mod layout;
#[cfg(feature = "prover")]
pub mod prover;
pub mod transcript;
pub mod verifier;
use crate::{
    Error,
    scalar::{Channel, Scalar},
    statement::Statement,
};
use starkryoshka_leanpcs::{self as pcs, PcsClaim};
use transcript::{AppSuite, Stream};

pub const NAME: &[u8] = b"membership-v5g";
pub const IV_TAG: &[u8] = b"membership-iv-v5g";

/// Trusted circuit parameters. Never obtain the index root from a proof.
#[derive(Clone, Copy, Debug)]
pub struct VerifyingKey<H: AppSuite> {
    pub log_rows: usize,
    pub depth: usize,
    pub root: H::Root,
}
#[derive(Clone, Debug)]
pub struct Proof {
    pub stream: Vec<u8>,
    pub openings: [Vec<u8>; 3],
}

pub trait AppPiop {
    type Public;
    type Witness;
    const LABEL: &'static [u8];
    fn reduce<S: Scalar>(channel: &mut impl Channel<S>, log_rows: usize) -> Result<verifier::Reduced<S>, Error>;
    #[cfg(feature = "prover")]
    fn prove<H: AppSuite>(
        index: &prover::Index<H>,
        public: &Self::Public,
        witness: &Self::Witness,
    ) -> Result<Proof, Error>;
}
pub struct Membership;
impl AppPiop for Membership {
    type Public = Statement;
    type Witness = crate::statement::Secret;
    const LABEL: &'static [u8] = NAME;
    fn reduce<S: Scalar>(channel: &mut impl Channel<S>, log_rows: usize) -> Result<verifier::Reduced<S>, Error> {
        verifier::reduce(channel, log_rows)
    }
    #[cfg(feature = "prover")]
    fn prove<H: AppSuite>(
        index: &prover::Index<H>,
        public: &Statement,
        witness: &Self::Witness,
    ) -> Result<Proof, Error> {
        prover::prove(index, public, witness)
    }
}

pub fn claims<H: AppSuite>(vk: &VerifyingKey<H>, public: &Statement, bytes: &[u8]) -> Result<[PcsClaim<H>; 3], Error> {
    if vk.depth > 32 || !(14..=22).contains(&vk.log_rows) {
        return Err(Error::Shape);
    }
    if !crate::statement::key_is_empty(&public.piop) {
        return Err(Error::Key);
    }
    let mut stream = Stream::<H>::new(vk.root, public, bytes);
    let reduced = Membership::reduce(&mut stream, vk.log_rows)?;
    let [w, t] = stream.roots()?;
    let make = |root, (point, value)| {
        #[cfg(feature = "witness")]
        let (point, value) = {
            let point: Vec<crate::E> = point;
            (
                point.into_iter().map(pcs::witness::claim).collect(),
                pcs::witness::claim(value),
            )
        };
        PcsClaim::<H> { root, point, value }
    };
    Ok([
        make(w, reduced.witness),
        make(vk.root, reduced.wiring),
        make(t, reduced.copy),
    ])
}
pub fn verify<H: AppSuite>(vk: &VerifyingKey<H>, public: &Statement, proof: &Proof) -> Result<(), Error> {
    for (claim, opening) in claims(vk, public, &proof.stream)?.iter().zip(&proof.openings) {
        pcs::verify(claim, opening)?;
    }
    Ok(())
}
#[cfg(all(test, feature = "prover"))]
mod tests;
