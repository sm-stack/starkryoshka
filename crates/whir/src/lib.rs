//! WHIR polynomial commitment scheme.
#![cfg_attr(not(feature = "std"), no_std)]

use core::marker::PhantomData;
use starkryoshka_merkle::MerkleVerifier;
use starkryoshka_transcript::{Hasher, Transcript};

/// WHIR verifier placeholder tying both components to one hash suite.
pub struct WhirVerifier<H: Hasher>(PhantomData<(Transcript<H>, MerkleVerifier<H>)>);
