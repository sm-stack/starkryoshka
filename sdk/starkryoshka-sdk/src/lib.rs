//! Native Keccak circuits. Use synthetic inputs while the masking model is experimental.
//!
//! Build a [`CircuitBuilder`], then compile it into an immutable [`Blueprint`].
//! Connect results to public words explicitly. The verifier must independently
//! trust the circuit, the statement and the chosen [`HashSuite`].
//!
//! ```
//! # #[cfg(feature = "prover")]
//! # fn run() -> Result<(), &'static str> {
//! use starkryoshka_sdk::{CircuitBuilder, Inputs, Poseidon2Goldilocks};
//! let mut c = CircuitBuilder::new();
//! let value = c.private_word64();
//! let limit = c.public_word64();
//! c.assert_le64(value, limit);
//! let circuit = c.compile().map_err(|_| "compile")?;
//! let witness = Inputs { words: vec![7], bits: vec![] };
//! let proof = circuit.prove::<Poseidon2Goldilocks>(&witness, &[10]).map_err(|_| "prove")?;
//! circuit.verify(&[10], &proof).map_err(|_| "verify")?;
//! # Ok(()) }
//! # #[cfg(feature = "prover")]
//! # assert!(run().is_ok());
//! ```
//!
//! For indexed proofs, preprocess the same circuit once with the chosen suite.
//! Keep the resulting proving key and pin its [`BlueprintVk`] independently.
//! Reuse only public wiring. Each proof needs fresh masking randomness.
//! Both Poseidon2 profiles support indexed RVM verification. Choose
//! [`Poseidon2Rate4`] for faster proving or [`Poseidon2Goldilocks`] (Rate16)
//! for the smallest proofs. [`Shake256_320`] targets native EIP-8288 verification.
//! Disable default features for verification with core and alloc.
//!
//! [`BlueprintVk::to_bytes`] and [`SuccinctProof::to_bytes`] give versioned
//! encodings for storage or a remote wrap server. Decoding a key checks its
//! commitment against its other fields but does not make it trusted.
//!
//! A program wrapped with the Keccak-256 public hash exposes [`blueprint_keccak_hash`]
//! of its public words as the `publicValuesHash` that contracts recompute.
//!
//! Use [`CircuitBuilder::merkle_root`] for inclusion. For incremental trees,
//! authenticate [`CircuitBuilder::merkle_frontier_root_bound`] before calling
//! [`CircuitBuilder::merkle_frontier_append`] or [`CircuitBuilder::merkle_frontier_close`].
//! [`CircuitBuilder::merkle_frontier_root`] requires independent count authentication.
#![no_std]
#![forbid(unsafe_code)]

pub use starkryoshka_gkr_keccak::{
    BLUEPRINT_KECCAK_DOMAIN, BlueprintVk, GkrKeccakMembership, KeccakMode, Proof, Secret,
    Statement, SuccinctProof,
    blueprint::{Blueprint, Inputs},
    blueprint_keccak_hash,
    edsl::{
        Bit, BuildError, CircuitBuilder, Digest32, LeanSphincsParams, Word64, Word96,
        merkle_membership, shielded_spend, verify_lean_sphincs,
    },
};
#[cfg(feature = "prover")]
pub use starkryoshka_gkr_keccak::{BlueprintKey, prover::Error as ProverError};
pub use starkryoshka_leanpcs::{
    HashSuite, PcsError, Poseidon2Goldilocks, Poseidon2Rate4, Shake256_320,
};
