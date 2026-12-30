//! Single and paired binary WHIR commitments. SHAKE follows leanEthereum/leanPCS
//! 67e63be3, MIT OR Apache-2.0. Poseidon2 uses a distinct claim transcript.
//! One opening reveals linear functions of the table. Masking belongs to the application.
#![no_std]
#![forbid(unsafe_code)]
#![allow(
    missing_docs,
    clippy::must_use_candidate,
    clippy::missing_errors_doc,
    reason = "protocol modules document the common rejection path through PcsError"
)]
extern crate alloc;
#[cfg(any(test, feature = "prover"))]
extern crate std;

mod claim;
#[cfg(feature = "prover")]
pub mod prover;
#[cfg(feature = "shake")]
mod shake;
pub mod shape;
pub mod suite;
mod tables;
mod verify;

pub use claim::*;
#[cfg(feature = "shake")]
pub use shake::Shake256_320;
pub use shape::schedule;
#[cfg(feature = "witness")]
pub use starkryoshka_leanvm_verifier::witness;
pub use starkryoshka_leanvm_verifier::{
    E, K, VerifierError as PcsError,
    pcs::{eq_eval, multilinear_eval},
    sponge::{Duplex, LeafOrder},
};
pub use suite::*;
pub use verify::*;

#[cfg(all(test, feature = "prover"))]
mod tests;
