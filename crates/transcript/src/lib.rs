//! Shared hash interface for Fiat–Shamir, Merkle trees and WHIR.
#![cfg_attr(not(feature = "std"), no_std)]

use core::marker::PhantomData;

/// Full commitment or transcript digest.
pub type Digest = [u8; 32];

/// Single-byte domain separators in the Phase 0 wire format.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
#[repr(u8)]
pub enum Domain {
    /// Protocol version, parameters and public statement.
    Init = 0x01,
    /// Prover message absorbed into the transcript.
    Absorb = 0x02,
    /// Verifier randomness derived from the transcript.
    Challenge = 0x03,
    /// Ordered Merkle leaf payload.
    Leaf = 0x04,
    /// Ordered pair of child digests.
    Node = 0x05,
    /// Proof-of-work nonce check.
    Grind = 0x06,
}

/// Hash suite selected by the protocol version.
pub trait Hasher {
    /// Hash the domain and length-framed parts as specified in docs/phase0-spec.md.
    fn hash(domain: Domain, parts: &[&[u8]]) -> Digest;
}

/// Fiat–Shamir transcript placeholder parameterized by the hash suite.
pub struct Transcript<H: Hasher>(PhantomData<H>);

#[cfg(test)]
mod tests {
    use super::Domain;

    #[test]
    fn domain_tags_match_phase_zero() {
        let tags = [
            Domain::Init,
            Domain::Absorb,
            Domain::Challenge,
            Domain::Leaf,
            Domain::Node,
            Domain::Grind,
        ];
        assert_eq!(tags.map(|tag| tag as u8), [1, 2, 3, 4, 5, 6]);
    }
}
