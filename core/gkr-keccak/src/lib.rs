//! Experimental binary circuits and membership reductions. Intermediate evaluations are private.
//! See README.md for the limits of the proposed masking construction.
#![no_std]
#![forbid(unsafe_code)]
#![allow(clippy::many_single_char_names, reason = "standard algebraic indices")]
extern crate alloc;
#[cfg(any(test, feature = "prover"))]
extern crate std;

use alloc::vec::Vec;
use starkryoshka_leanpcs::{E, sponge_block};
use starkryoshka_leanvm_verifier::pcs::eq_kernel;

mod binding;
#[cfg(feature = "prover")]
pub mod prover;
mod reduction;
#[cfg(all(test, feature = "prover"))]
mod tests;

/// The digest is the first 32 bytes in both modes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum KeccakMode {
    /// Original Keccak-256 padding.
    Keccak256,
    /// SHAKE256 with a 40-byte squeeze, truncated for the statement.
    Shake256_320,
}
impl KeccakMode {
    fn suffix(self) -> u8 {
        match self {
            Self::Keccak256 => 1,
            Self::Shake256_320 => 31,
        }
    }
    fn hash(self, input: &[u8; 64]) -> [u8; 32] {
        let block = sponge_block(input, self.suffix());
        core::array::from_fn(|i| block[i])
    }
}
/// Public inputs.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Statement {
    /// Final node, or the leaf at depth zero.
    pub root: [u8; 32],
    /// Domain-separated digest of the secret.
    pub nullifier: [u8; 32],
    /// Number of siblings.
    pub depth: u8,
    /// Application hash, independent of the PCS suite.
    pub mode: KeccakMode,
}
/// Private inputs in leaf-to-root order.
pub struct Secret {
    /// Shared leaf and nullifier preimage.
    pub secret: [u8; 32],
    /// One sibling per level.
    pub siblings: Vec<[u8; 32]>,
    /// True when the current node is on the right.
    pub path_bits: Vec<bool>,
}
/// Canonical membership relation.
pub struct GkrKeccakMembership;

/// Domain of the Keccak-256 public input digest, exactly one EVM word.
pub const BLUEPRINT_KECCAK_DOMAIN: &[u8; 32] = b"starkryoshka/blueprint/keccak/v1";

/// Ethereum Keccak-256 of [`BLUEPRINT_KECCAK_DOMAIN`] and the little-endian public words.
#[must_use]
pub fn blueprint_keccak_hash(public: &[u64]) -> [u8; 32] {
    let mut input = BLUEPRINT_KECCAK_DOMAIN.to_vec();
    input.extend(public.iter().flat_map(|word| word.to_le_bytes()));
    let block = sponge_block(&input, KeccakMode::Keccak256.suffix());
    core::array::from_fn(|i| block[i])
}

fn pair(left: [u8; 32], right: [u8; 32]) -> [u8; 64] {
    let mut input = [0; 64];
    input[..32].copy_from_slice(&left);
    input[32..].copy_from_slice(&right);
    input
}
fn domain(nullifier: bool) -> [u8; 32] {
    starkryoshka_leanpcs::tag32(if nullifier {
        b"gkr-keccak/nullifier/v1"
    } else {
        b"gkr-keccak/leaf/v1"
    })
}
impl GkrKeccakMembership {
    /// Compute public inputs, rejecting inconsistent paths and depths above 32.
    #[must_use]
    pub fn statement(mode: KeccakMode, witness: &Secret) -> Option<Statement> {
        Self::walk(mode, witness, |_, _| {})
    }
    fn walk(
        mode: KeccakMode,
        w: &Secret,
        mut visit: impl FnMut([u8; 64], bool),
    ) -> Option<Statement> {
        let depth = u8::try_from(w.siblings.len()).ok()?;
        if depth > 32 || w.path_bits.len() != w.siblings.len() {
            return None;
        }
        let mut call = |input, bit| {
            visit(input, bit);
            mode.hash(&input)
        };
        let mut root = call(pair(domain(false), w.secret), false);
        let nullifier = call(pair(domain(true), w.secret), false);
        for (&sibling, &bit) in w.siblings.iter().zip(&w.path_bits) {
            root = call(
                if bit {
                    pair(sibling, root)
                } else {
                    pair(root, sibling)
                },
                bit,
            );
        }
        Some(Statement {
            root,
            nullifier,
            depth,
            mode,
        })
    }
}
const MAX_LOG_BATCH: usize = 16;
const STANDARD_LOG_BATCH: usize = 12;

fn half_share(log: usize) -> bool {
    log >= 15
}
fn packed_len(batch: usize) -> usize {
    batch * if batch >= 256 { 32 } else { 64 }
}
fn batch_log(depth: u8) -> usize {
    (usize::from(depth) + 2).next_power_of_two().ilog2().max(2) as usize
}

fn linear(a: &[u64; 25]) -> [u64; 25] {
    let c: [u64; 5] = core::array::from_fn(|x| (0..5).fold(0, |s, y| s ^ a[5 * y + x]));
    let mut b = [0; 25];
    for i in 0..25 {
        b[pi(i)] = (a[i] ^ c[(i + 4) % 5] ^ c[(i + 1) % 5].rotate_left(1)).rotate_left(ROT[i]);
    }
    b
}
fn round(b: &[u64; 25], rc: u64) -> [u64; 25] {
    let mut out = core::array::from_fn(|i| b[i] ^ (!b[shift(i, 1)] & b[shift(i, 2)]));
    out[0] ^= rc;
    out
}

const ROT: [u32; 25] = [
    0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8, 18, 2, 61, 56, 14,
];
fn pi(l: usize) -> usize {
    let (x, y) = (l % 5, l / 5);
    y + 5 * ((2 * x + 3 * y) % 5)
}
fn shift(l: usize, d: usize) -> usize {
    l / 5 * 5 + (l + d) % 5
}
const RC: [u64; 24] = [
    0x0001,
    0x8082,
    0x8000_0000_0000_808a,
    0x8000_0000_8000_8000,
    0x808b,
    0x8000_0001,
    0x8000_0000_8000_8081,
    0x8000_0000_0000_8009,
    0x008a,
    0x0088,
    0x8000_8009,
    0x8000_000a,
    0x8000_808b,
    0x8000_0000_0000_008b,
    0x8000_0000_0000_8089,
    0x8000_0000_0000_8003,
    0x8000_0000_0000_8002,
    0x8000_0000_0000_0080,
    0x800a,
    0x8000_0000_8000_000a,
    0x8000_0000_8000_8081,
    0x8000_0000_0000_8080,
    0x8000_0001,
    0x8000_0000_8000_8008,
];
#[cfg(feature = "prover")]
fn bit(word: u64, z: usize) -> E {
    E::new((word >> z) & 1, 0, 0)
}
fn words(bytes: [u8; 32]) -> [u64; 4] {
    core::array::from_fn(|i| u64::from_le_bytes(bytes.as_chunks().0[i]))
}
#[cfg(feature = "prover")]
pub use reduction::circuit::indexed::BlueprintKey;
pub use reduction::circuit::indexed::{BlueprintVk, SuccinctProof};
pub use reduction::{Proof, verify};
pub mod blueprint;
#[cfg(all(test, feature = "prover"))]
mod circuit_tests;
pub mod edsl;
#[cfg(all(test, feature = "prover"))]
mod masks;
