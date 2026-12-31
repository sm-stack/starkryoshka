//! A machine that proves wired circuits over Goldilocks and its cubic
//! extension, and verifies its own proofs.
//!
//! A program is a list of rows that read write-once memory cells at fixed
//! addresses. There is no control flow. The rows are wide enough for the
//! verifier of the machine itself: sums of products, S-boxes, Poseidon2
//! permutations, coset folds with their Merkle paths, and equality products.
//! See [`layout`] for the blocks and [`air`] for the relation.
//!
//! The digest of the program and the block sizes form the verification key,
//! see [`Key`]. [`recursion`] holds the verifier as a program.
#![no_std]
#![cfg_attr(
    not(feature = "prover"),
    allow(rustdoc::broken_intra_doc_links, reason = "prover modules are absent")
)]

#[cfg(feature = "prover")]
extern crate alloc;

#[cfg(feature = "prover")]
pub mod accelerator;
pub mod aggregate;
pub mod air;
#[cfg(feature = "prover")]
pub mod circuit;
#[cfg(any(test, feature = "test-vectors"))]
pub mod example;
pub mod fixed;
pub mod gadgets;
pub mod gkr;
pub mod gkr_keccak;
pub mod layout;
pub mod leanpcs;
pub mod leanvm;
#[cfg(feature = "prover")]
pub mod poly;
pub mod proof;
#[cfg(feature = "prover")]
pub mod recursion;
pub mod registry;
#[cfg(feature = "prover")]
pub mod witness;

#[cfg(all(test, feature = "prover"))]
mod tests;

#[cfg(feature = "prover")]
pub use proof::prove;
pub use proof::{Key, Policy, RvmError, verify};
