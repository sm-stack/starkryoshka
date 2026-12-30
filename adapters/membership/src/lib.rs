//! Zero-knowledge membership over binary WHIR. Adapted from leanEthereum/leanPCS
//! 67e63be3 (MIT OR Apache-2.0). The circuit and state tree always use SHAKE.
//! The outer suite selects both commitments and the application transcript.
#![forbid(unsafe_code)]
#![allow(
    missing_docs,
    clippy::missing_panics_doc,
    clippy::missing_errors_doc,
    clippy::must_use_candidate,
    clippy::doc_markdown,
    clippy::many_single_char_names,
    reason = "upstream circuit builders and protocol equations"
)]
pub mod circuit;
pub mod domain;
pub mod half;
pub mod mask;
pub mod scalar;
pub mod statement;
pub mod v5z;
use starkryoshka_leanpcs::{E, K, PcsError};
#[cfg(feature = "prover")]
pub use v5z::prover::{Index, prove};
pub use v5z::{AppPiop, Membership, Proof, VerifyingKey, verify};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    Shape,
    Key,
    Transcript,
    Degenerate,
    Wiring,
    Entropy,
    Witness,
    Opening(PcsError),
}
impl From<PcsError> for Error {
    fn from(x: PcsError) -> Self {
        Self::Opening(x)
    }
}
