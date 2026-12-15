//! Shared statement and protocol boundaries for the STARK wrapper.
#![cfg_attr(not(feature = "std"), no_std)]

/// Verified production WHIR schedules.
pub mod generated_params;

pub use starkryoshka_adapter_common::{PublicInputs, ZkVmId};
pub use starkryoshka_transcript::{Digest, Hasher, Transcript};
pub use starkryoshka_whir::WhirVerifier;
