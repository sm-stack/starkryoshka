//! Ordered Merkle authentication for setup and proof commitments.
#![cfg_attr(not(feature = "std"), no_std)]

use core::marker::PhantomData;
use starkryoshka_transcript::Hasher;

/// Merkle verifier placeholder using the transcript's hash suite.
pub struct MerkleVerifier<H: Hasher>(PhantomData<H>);
