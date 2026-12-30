//! A real aggregate proof, exported from OUR PATCHED leanVM (`patches/leanvm-521e2b2-poseidon2-outer.patch`, feature
//! `poseidon2-outer`: a Poseidon2 outer Merkle tree and Fiat-Shamir sponge), not from vanilla upstream, which uses
//! Keccak there. The program that its guest runs comes with it.
//!
//! The proof covers four leanXMSS signatures, one leanSPHINCS signature and one blob, at rate `2^-4`. The exporter is
//! `patches/export_leanvm_golden.rs`. `patches/README.md` has the export command and every fixture's SHA-256.
//!
//! `guest.zz` is a zlib stream (level 9, no preset dictionary): the number of distinct words and of instructions, 32
//! bits each, the words, then for each of the twelve populated bus coordinates the low bytes and the high bytes of the
//! word indices. The rest of the program is padding. `patches/guest_zz.py` packs and checks it.

use crate::{AggregateClaims, Bytecode, VerifierError};
use alloc::{vec, vec::Vec};
use miniz_oxide::inflate::decompress_to_vec_zlib_with_limit;

/// The aggregate proof.
pub const PROOF: &[u8] = include_bytes!("../fixtures/leanvm.proof");
/// A different blob aggregate for the same guest and admitted shape.
pub const SECOND_PROOF: &[u8] = include_bytes!("../fixtures/leanvm_second.proof");
/// Claims authenticated by [`SECOND_PROOF`].
pub const SECOND_CLAIMS: &[u8] = include_bytes!("../fixtures/leanvm_second.claims");
/// Our separate two-claim opening, prefixed with the 32-byte guest commitment.
#[cfg(feature = "witness")]
pub const OPENING: &[u8] = include_bytes!("../fixtures/leanvm.opening");
/// Its claims, in upstream's encoding.
pub const CLAIMS: &[u8] = include_bytes!("../fixtures/leanvm.claims");
/// The Fiat-Shamir IV that upstream computes for the guest.
pub const GUEST_IV: &[u8; 32] = include_bytes!("../fixtures/guest.iv");
/// Variables of the guest's stacked bytecode.
pub const GUEST_VARIABLES: usize = 23;

const GUEST: &[u8] = include_bytes!("../fixtures/guest.zz");
/// Instructions, padding included.
const ROWS: usize = 1 << 19;
/// The first populated bus coordinate and their number.
const COORDINATES: (usize, usize) = (3, 12);
/// The opcode and the first operand of the padding.
const PADDING: [u64; 2] = [4, 1];
const LIMIT: usize = 1 << 24;

/// The guest's stacked bytecode, `2^23` words. `None` if the fixture is damaged.
#[must_use]
pub fn guest_words() -> Option<Vec<u64>> {
    let raw = decompress_to_vec_zlib_with_limit(GUEST, LIMIT).ok()?;
    let (counts, rest) = raw.split_first_chunk::<8>()?;
    let ([distinct, code], _) = counts.as_chunks::<4>().0.split_first_chunk()?;
    let distinct = usize::try_from(u32::from_le_bytes(*distinct)).ok()?;
    let code = usize::try_from(u32::from_le_bytes(*code)).ok()?;
    let (dictionary, columns) = rest.split_at_checked(distinct.checked_mul(8)?)?;
    let dictionary: Vec<u64> = dictionary
        .as_chunks()
        .0
        .iter()
        .map(|w| u64::from_le_bytes(*w))
        .collect();
    let (first, count) = COORDINATES;
    // `code <= ROWS`, so the products below are small.
    if code == 0 || code > ROWS || columns.len() != 2 * code * count {
        return None;
    }
    let mut words = vec![0; 1 << GUEST_VARIABLES];
    for (column, bytes) in columns.chunks_exact(2 * code).enumerate() {
        let out = words.get_mut((first + column) * ROWS..)?.get_mut(..ROWS)?;
        let (low, high) = bytes.split_at(code);
        let (head, padding) = out.split_at_mut(code);
        for (word, (&low, &high)) in head.iter_mut().zip(low.iter().zip(high)) {
            *word = *dictionary.get(usize::from(u16::from_le_bytes([low, high])))?;
        }
        padding.fill(PADDING.get(column).copied().unwrap_or(0));
    }
    Some(words)
}

/// The guest, prepared for the verifier.
///
/// # Errors
/// Fails if the fixture is damaged.
pub fn guest() -> Result<Bytecode, VerifierError> {
    Bytecode::new(&guest_words().ok_or(VerifierError::BytecodeShape)?)
}

/// The claims of [`PROOF`].
#[must_use]
pub fn claims() -> Option<AggregateClaims> {
    AggregateClaims::from_bytes(CLAIMS)
}
