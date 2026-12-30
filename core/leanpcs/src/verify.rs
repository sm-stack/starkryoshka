//! A statement binds the ordered list, duplicates included, and its one-byte count.
use crate::{HashSuite, PcsClaim, PcsError, eq_eval, schedule, shake320};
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
