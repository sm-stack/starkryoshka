//! A statement binds the ordered list, duplicates included, and its one-byte count.
use crate::{Duplex, HashSuite, PcsClaim, PcsError, eq_eval, schedule, shake320};
use alloc::vec::Vec;
use starkryoshka_leanvm_verifier::pcs::{Transcript, verify_config};

pub const MAX_PCS_CLAIMS_PER_STATEMENT: usize = 16;

pub fn verify<H: HashSuite>(claim: &PcsClaim<H>, proof: &[u8]) -> Result<(), PcsError> {
    let config = schedule::<H>(claim.n())?;
    let mut transcript = Transcript::seeded(proof, H::claim_seed(claim)?);
    verify_config(
        &mut transcript,
        claim.n(),
        64,
        claim.value,
        claim.root,
        &|x| eq_eval(x, &claim.point),
        &config,
    )?;
    transcript.finish()
}

pub fn tag32(tag: &[u8]) -> [u8; 32] {
    let mut out = [0; 32];
    out[..tag.len()].copy_from_slice(tag);
    out
}

pub fn h40(tag: &[u8], input: &[u8]) -> [u8; 40] {
    shake320(&[&tag32(tag)[..], input].concat())
}
pub fn pcs_statement<H: HashSuite>(claims: &[PcsClaim<H>]) -> Result<[u8; 40], PcsError> {
    if !(1..=MAX_PCS_CLAIMS_PER_STATEMENT).contains(&claims.len()) {
        return Err(PcsError::StackedClaims);
    }
    let mut input = Vec::new();
    for claim in claims {
        input.extend(h40(b"leanPCS-claim", &claim.encode()?));
    }
    input.push(u8::try_from(claims.len()).map_err(|_| PcsError::StackedClaims)?);
    Ok(h40(b"leanPCS-statement", &input))
}

pub fn verify_statement<H: HashSuite>(
    statement: &[u8; 40],
    claims: &[PcsClaim<H>],
    proofs: &[&[u8]],
) -> Result<(), PcsError> {
    if claims.len() != proofs.len() {
        return Err(PcsError::LengthMismatch);
    }
    if pcs_statement(claims)? != *statement {
        return Err(PcsError::StatementMismatch);
    }
    for (claim, proof) in claims.iter().zip(proofs) {
        verify(claim, proof)?;
    }
    Ok(())
}

// Separate from single-root claims, with fixed arity and a common domain.
pub(crate) fn batch_seed<H: HashSuite>(claims: [&PcsClaim<H>; 2]) -> Result<H::Sponge, PcsError> {
    let n = claims[0].n();
    if n != claims[1].n() {
        return Err(PcsError::MultilinearSize);
    }
    let mut sponge = H::tagged(
        0x4c45_414e_0000_0009,
        1 | ((n as u64) << 8) | ((H::LOG_INV_RATE as u64) << 16),
    )?;
    for c in claims {
        sponge.observe_root(c.root);
        for &x in c.point.iter().chain([&c.value]) {
            sponge.observe(x);
        }
    }
    Ok(sponge)
}

/// Verify one WHIR chain for two ordered roots at two points.
pub fn verify_batched<H: HashSuite>(claims: [&PcsClaim<H>; 2], proof: &[u8]) -> Result<(), PcsError> {
    let [a, b] = claims;
    let config = schedule::<H>(a.n())?;
    let mut transcript = Transcript::seeded(proof, batch_seed(claims)?);
    let cross_ab = transcript.next_scalar()?;
    let cross_ba = transcript.next_scalar()?;
    let gamma = transcript.sample();
    let eta = transcript.sample();
    let target = a.value + gamma * cross_ba + eta * (cross_ab + gamma * b.value);
    starkryoshka_leanvm_verifier::pcs::verify_roots(
        &mut transcript,
        a.n(),
        64,
        target,
        (a.root, Some((b.root, gamma))),
        &|x| Ok(eq_eval(x, &a.point)? + eta * eq_eval(x, &b.point)?),
        &config,
    )?;
    transcript.finish()
}
