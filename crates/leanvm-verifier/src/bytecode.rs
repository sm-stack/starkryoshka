//! The program a proof is about, prepared once so that verifying many proofs of it hashes its bytecode once.

use crate::field::{E, K};
use crate::hash::Digest;
use crate::layout::{
    BUS_BITS, KECCAK_FLAG_IN_ODD, KECCAK_FLAG_OUT_ODD, KECCAK_FLAG_PLACE, KECCAK_FLAG_STATE, KECCAK_FLAG_TWO,
    KECCAK_FLAG_VAL, KECCAK_FLAGS, MAX_LOG_BYTECODE, N_TABLES, OP_DEREF, OP_KECCAK, OP_SET, TAG,
};
use crate::multilinear::eq_kernel;
use crate::{BytecodeClaim, VerifierError, require};
use alloc::collections::BTreeMap;
use alloc::vec::Vec;
use starkryoshka_transcript::{Hasher, Keccak256Hasher};

/// The stacked bytecode multilinear, prepared to be evaluated, and the Fiat-Shamir IV it gives every transcript.
///
/// The multilinear is fixed while the points vary, so its values on the hypercube are grouped once (`blocks`).
#[derive(Clone, Debug)]
pub struct Bytecode {
    len: usize,
    pub(crate) fiat_shamir_iv: Digest,
    /// The values cut into blocks of `2^BLOCK_LOG` consecutive ones: a block's index is the high coordinates, a
    /// position within it the low ones. For each block, every distinct nonzero value, with the positions where it
    /// occurs; zeros are left out.
    blocks: Vec<Vec<(K, Vec<u16>)>>,
}

/// How many low coordinates one block of [`Bytecode::evaluate`] spans: their eq table stays in cache.
const BLOCK_LOG: usize = 14;
const _: () = assert!(BLOCK_LOG <= u16::BITS as usize, "a position within a block is a u16");

impl Bytecode {
    /// The Fiat-Shamir IV every transcript of this program starts from.
    pub fn fiat_shamir_iv(&self) -> [u8; 32] {
        self.fiat_shamir_iv.0
    }

    /// From the multilinear's values on the hypercube, LSB-first: what `isa::Program::stacked_bytecode` returns.
    ///
    /// # Errors
    /// Rejects a bytecode that is not the encoding of a program (`is_valid_encoding_of_a_leanisa_program`).
    pub fn new(stacked_bytecode: &[u64]) -> Result<Self, VerifierError> {
        let fiat_shamir_iv = validated_iv(stacked_bytecode)?;
        let blocks = stacked_bytecode
            .chunks(1 << BLOCK_LOG)
            .map(|block| {
                let mut members = BTreeMap::<u64, Vec<u16>>::new();
                for (position, &word) in block.iter().enumerate().filter(|&(_, &word)| word != 0) {
                    // A block is `2^BLOCK_LOG` words, and `BLOCK_LOG <= 16`.
                    let position = u16::try_from(position).map_err(|_| VerifierError::BytecodeShape)?;
                    members.entry(word).or_default().push(position);
                }
                // Fewest positions first: the sum over a value's positions then runs one length many times over, so
                // its loop exit is predicted.
                let mut members: Vec<(K, Vec<u16>)> = members.into_iter().map(|(word, at)| (K(word), at)).collect();
                members.sort_by_key(|(_, at)| at.len());
                Ok(members)
            })
            .collect::<Result<_, VerifierError>>()?;
        Ok(Self {
            len: stacked_bytecode.len(),
            fiat_shamir_iv,
            blocks,
        })
    }

    /// Variables of the stacked multilinear.
    pub fn variables(&self) -> usize {
        self.len.trailing_zeros() as usize
    }

    /// Whether a claim on this bytecode holds.
    ///
    /// # Errors
    /// Rejects a false claim, and a point of the wrong size.
    pub fn check(&self, claim: &BytecodeClaim) -> Result<(), VerifierError> {
        require(
            self.evaluate(&claim.point)? == claim.value,
            VerifierError::BytecodeValue,
        )
    }

    /// The multilinear at an LSB-first `point`, equal to `multilinear_eval` of its values.
    ///
    /// The low coordinates' eq table weighs the values of a block, and the high coordinates' weighs the blocks. Within
    /// a block, the weights of a value's positions are summed before it multiplies them, once per distinct value.
    ///
    /// # Errors
    /// Rejects a point of the wrong size.
    pub fn evaluate(&self, point: &[E]) -> Result<E, VerifierError> {
        require(
            point.len() < 64 && self.len == 1 << point.len(),
            VerifierError::MultilinearSize,
        )?;
        let (low, high) = point.split_at(point.len().min(BLOCK_LOG));
        let (low_weights, high_weights) = (eq_kernel(low), eq_kernel(high));
        let block_value = |block: &Vec<(K, Vec<u16>)>| {
            block
                .iter()
                .map(|(word, at)| at.iter().map(|&i| low_weights[usize::from(i)]).sum::<E>() * *word)
                .sum::<E>()
        };
        Ok(self
            .blocks
            .iter()
            .zip(&high_weights)
            .map(|(block, &weight)| weight * block_value(block))
            .sum())
    }
}

/// Validate the encoding before deriving its IV. The opening only needs this
/// stream, not the index used to answer repeated multilinear evaluations.
pub(crate) fn validated_iv(words: &[u64]) -> Result<Digest, VerifierError> {
    require(
        is_valid_encoding_of_a_leanisa_program(words),
        VerifierError::BytecodeShape,
    )?;
    let mut hash = Keccak256Hasher::default();
    hash.update(TAG);
    let mut buffer = [0u8; 8192];
    for chunk in words.chunks(buffer.len() / 8) {
        for (dst, word) in buffer.as_chunks_mut::<8>().0.iter_mut().zip(chunk) {
            *dst = word.to_le_bytes();
        }
        hash.update(&buffer[..chunk.len() * 8]);
    }
    Ok(Digest(hash.finalize()))
}

fn is_valid_encoding_of_a_leanisa_program(stacked_bytecode: &[u64]) -> bool {
    let n = stacked_bytecode.len() >> BUS_BITS;
    let instruction = |pc: usize| {
        let slot = |s: usize| stacked_bytecode[s * n + pc];
        let zero_from = |first: usize| (first..1 << BUS_BITS).all(|s| slot(s) == 0);
        (0..3).all(|s| slot(s) == 0)
            && match (0..N_TABLES).find(|&op| slot(3) == 1 << op) {
                Some(OP_DEREF) => matches!((slot(7), slot(8)), (0 | 1, 0) | (0, 1)) && zero_from(9),
                Some(OP_KECCAK) => {
                    keccak_flags_are_valid(slot(KECCAK_BYTECODE_FLAG_SLOT)) && zero_from(KECCAK_BYTECODE_FLAG_SLOT + 1)
                }
                Some(OP_SET) => zero_from(8),
                Some(_) => zero_from(7),
                None => false,
            }
    };
    n.is_power_of_two()
        && stacked_bytecode.len() == n << BUS_BITS
        && n <= 1 << MAX_LOG_BYTECODE
        && (0..n).all(instruction)
}

/// The bytecode slot of a `KECCAK`'s flag word: after the opcode and the ten offsets.
pub const KECCAK_BYTECODE_FLAG_SLOT: usize = 14;

/// A `KECCAK`'s flag operand, bit `k` its flag `k` (`g = x`): no bit from `KECCAK_FLAGS` on; exactly one write mode,
/// the state, its first two cells or a placed write; the odd output layout only for the state; the value slots read
/// on an even row.
pub fn keccak_flags_are_valid(word: u64) -> bool {
    let flag = |k: usize| word >> k & 1 == 1;
    let modes = (word >> KECCAK_FLAG_PLACE).count_ones()
        + u32::from(flag(KECCAK_FLAG_STATE))
        + u32::from(flag(KECCAK_FLAG_TWO));
    // The odd output layout only for the state, and the value slots only on an even row.
    word >> KECCAK_FLAGS == 0
        && modes == 1
        && (!flag(KECCAK_FLAG_OUT_ODD) || flag(KECCAK_FLAG_STATE))
        && (!flag(KECCAK_FLAG_VAL) || !flag(KECCAK_FLAG_IN_ODD))
}

#[cfg(test)]
#[allow(clippy::expect_used, reason = "tests")]
mod tests {
    use super::*;
    use crate::field::xorshift;
    use crate::layout::OP_XOR;
    use crate::multilinear::multilinear_eval;
    use std::vec;

    #[test]
    fn evaluate_matches_the_fold() {
        // Programs of XORs with random operands: distinct words, a repeated one (the opcode), zero slots, at the
        // largest size zero blocks (slots 7 to 15), and points on both sides of the block split.
        let mut next = xorshift(0x9E37_79B9_7F4A_7C15);
        for variables in [BUS_BITS, BUS_BITS + 3, BLOCK_LOG, BLOCK_LOG + 2] {
            let n = 1 << (variables - BUS_BITS);
            let mut stacked_bytecode = vec![0u64; 1 << variables];
            stacked_bytecode[3 * n..4 * n].fill(1 << OP_XOR);
            stacked_bytecode[4 * n..7 * n].fill_with(&mut next);
            let point: Vec<E> = (0..variables).map(|_| E::new(next(), next(), next())).collect();
            let words: Vec<K> = stacked_bytecode.iter().map(|&word| K(word)).collect();
            let bytecode = Bytecode::new(&stacked_bytecode).expect("a program");
            assert_eq!(bytecode.evaluate(&point), multilinear_eval(&words, &point));
        }
    }
}
