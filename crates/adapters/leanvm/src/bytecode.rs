//! Guest `leanISA` stacked bytecode multilinear and Case A Poseidon2 Fiat-Shamir IV,
//! mirroring `leanEthereum/leanVM` (`521e2b2`) `crates/verifier/src/bytecode.rs`.

use alloc::collections::BTreeMap;
use alloc::vec::Vec;

use crate::VerifierError;
use crate::field::{E, K};
use crate::poseidon2::{Digest, NoopSink, hash_bytes_domain};
use crate::trace::LeanVmTrace;

/// Protocol domain tag matching `leanEthereum/leanVM` (`521e2b2`).
pub const TAG: &[u8] = b"leanVM-case-a-poseidon2-v1";
/// Number of bus-slot address bits (`2^4 = 16` bytecode slots per PC).
pub const BUS_BITS: usize = 4;
/// Maximum `log2` number of instructions in a `leanISA` program.
pub const MAX_LOG_BYTECODE: usize = 16;
/// Number of ISA execution tables (`DEREF, SET, ADD, XOR, AND, KECCAK`).
pub const N_TABLES: usize = 6;
/// Opcode table indices matching `leanVM/crates/verifier/src/layout.rs`.
pub const OP_DEREF: usize = 0;
/// `SET` opcode table index.
pub const OP_SET: usize = 1;
/// `XOR` opcode table index.
pub const OP_XOR: usize = 3;
/// `KECCAK` opcode table index.
pub const OP_KECCAK: usize = 5;

/// Bytecode slot holding a `KECCAK` instruction's flag word.
pub const KECCAK_BYTECODE_FLAG_SLOT: usize = 14;
/// Number of `KECCAK` flag bits (`0..14`).
pub const KECCAK_FLAGS: usize = 14;
/// Flag bit indices for `KECCAK` write modes and odd layouts.
pub const KECCAK_FLAG_STATE: usize = 0;
/// Write first two cells flag.
pub const KECCAK_FLAG_TWO: usize = 1;
/// Value-slot input flag.
pub const KECCAK_FLAG_VAL: usize = 2;
/// Odd input layout flag.
pub const KECCAK_FLAG_IN_ODD: usize = 3;
/// Odd output layout flag.
pub const KECCAK_FLAG_OUT_ODD: usize = 4;
/// First placed-write mode flag bit (`bits 5..14`).
pub const KECCAK_FLAG_PLACE: usize = 5;

/// How many low coordinates one cache-friendly block of [`Bytecode::evaluate`] spans.
const BLOCK_LOG: usize = 14;

/// Prepared stacked `leanISA` bytecode multilinear + Case A Goldilocks Poseidon2 Fiat-Shamir IV.
#[derive(Clone, Debug)]
pub struct Bytecode {
    len: usize,
    fiat_shamir_iv: Digest,
    blocks: Vec<Vec<(K, Vec<u16>)>>,
}

impl Bytecode {
    /// Case A Goldilocks Poseidon2 Fiat-Shamir IV binding this guest program.
    #[must_use]
    pub const fn fiat_shamir_iv(&self) -> Digest {
        self.fiat_shamir_iv
    }

    /// Prepare a validated `leanISA` stacked bytecode multilinear (LSB-first).
    ///
    /// # Errors
    /// Rejects any slice that is not a valid `leanISA` stacked bytecode encoding.
    pub fn new(stacked_bytecode: &[u64]) -> Result<Self, VerifierError> {
        if !is_valid_encoding_of_a_leanisa_program(stacked_bytecode) {
            return Err(VerifierError::BytecodeShape);
        }
        let mut preimage = Vec::with_capacity(TAG.len() + stacked_bytecode.len() * 8);
        preimage.extend_from_slice(TAG);
        for &word in stacked_bytecode {
            preimage.extend_from_slice(&word.to_le_bytes());
        }
        let fiat_shamir_iv = hash_bytes_domain(0x4259_5445, &preimage, &mut NoopSink);

        let blocks = stacked_bytecode
            .chunks(1usize << BLOCK_LOG)
            .map(|block| {
                let mut members = BTreeMap::<u64, Vec<u16>>::new();
                for (position, &word) in block.iter().enumerate() {
                    if word != 0
                        && let Ok(pos_u16) = u16::try_from(position)
                    {
                        members.entry(word).or_default().push(pos_u16);
                    }
                }
                let mut grouped: Vec<(K, Vec<u16>)> = members
                    .into_iter()
                    .map(|(word, at)| (K(word), at))
                    .collect();
                grouped.sort_by_key(|(_, at)| at.len());
                grouped
            })
            .collect();

        Ok(Self {
            len: stacked_bytecode.len(),
            fiat_shamir_iv,
            blocks,
        })
    }

    /// Total number of stacked bytecode hypercube entries (`16 * n_instructions`).
    #[must_use]
    pub const fn len(&self) -> usize {
        self.len
    }

    /// Returns `true` if the bytecode is empty.
    #[must_use]
    pub const fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// Evaluate the stacked bytecode multilinear at an LSB-first `point`, recording every
    /// binary-field operation in `trace`.
    ///
    /// # Errors
    /// Fails if `self.len != 2^point.len()`.
    pub fn evaluate(&self, point: &[E], trace: &mut LeanVmTrace) -> Result<E, VerifierError> {
        if point.len() >= usize::BITS as usize || self.len != 1usize << point.len() {
            return Err(VerifierError::MultilinearSize);
        }
        let (low, high) = point.split_at(point.len().min(BLOCK_LOG));
        let low_weights = traced_eq_kernel(low, trace);
        let high_weights = traced_eq_kernel(high, trace);

        let mut total = E::ZERO;
        for (block, &weight) in self.blocks.iter().zip(&high_weights) {
            let mut block_acc = E::ZERO;
            for (word, positions) in block {
                let mut sum = E::ZERO;
                for &idx in positions {
                    sum = trace.add_e(sum, low_weights[usize::from(idx)]);
                }
                let scaled = trace.mul_e(sum, E::from(*word));
                block_acc = trace.add_e(block_acc, scaled);
            }
            let weighted = trace.mul_e(weight, block_acc);
            total = trace.add_e(total, weighted);
        }
        Ok(total)
    }
}

/// Traced equality kernel `eq(i, point)` for all `i < 2^point.len()`.
fn traced_eq_kernel(point: &[E], trace: &mut LeanVmTrace) -> Vec<E> {
    let mut out = alloc::vec![E::ZERO; 1usize << point.len()];
    out[0] = E::ONE;
    for (k, &r) in point.iter().enumerate() {
        let (low, high) = out[..2usize << k].split_at_mut(1usize << k);
        for (v, h) in low.iter_mut().zip(high) {
            *h = trace.mul_e(*v, r);
            *v = trace.add_e(*v, *h);
        }
    }
    out
}

/// Validate a `KECCAK` instruction flag word (exact mirror of upstream `keccak_flags_are_valid`).
#[must_use]
pub const fn keccak_flags_are_valid(word: u64) -> bool {
    let f_state = ((word >> KECCAK_FLAG_STATE) & 1) == 1;
    let f_two = ((word >> KECCAK_FLAG_TWO) & 1) == 1;
    let f_val = ((word >> KECCAK_FLAG_VAL) & 1) == 1;
    let f_in_odd = ((word >> KECCAK_FLAG_IN_ODD) & 1) == 1;
    let f_out_odd = ((word >> KECCAK_FLAG_OUT_ODD) & 1) == 1;
    let modes = (word >> KECCAK_FLAG_PLACE).count_ones() + (f_state as u32) + (f_two as u32);
    (word >> KECCAK_FLAGS) == 0 && modes == 1 && (f_state || !f_out_odd) && !(f_val && f_in_odd)
}

/// Validate that `stacked_bytecode` is a canonical `leanISA` program encoding.
#[must_use]
pub fn is_valid_encoding_of_a_leanisa_program(stacked_bytecode: &[u64]) -> bool {
    let n = stacked_bytecode.len() >> BUS_BITS;
    let instruction = |pc: usize| {
        let slot = |s: usize| stacked_bytecode[s * n + pc];
        let zero_from = |first: usize| (first..(1usize << BUS_BITS)).all(|s| slot(s) == 0);
        (0..3).all(|s| slot(s) == 0)
            && match (0..N_TABLES).find(|&op| slot(3) == 1u64 << op) {
                Some(OP_DEREF) => matches!((slot(7), slot(8)), (0 | 1, 0) | (0, 1)) && zero_from(9),
                Some(OP_KECCAK) => {
                    keccak_flags_are_valid(slot(KECCAK_BYTECODE_FLAG_SLOT))
                        && zero_from(KECCAK_BYTECODE_FLAG_SLOT + 1)
                }
                Some(OP_SET) => zero_from(8),
                Some(_) => zero_from(7),
                None => false,
            }
    };
    n.is_power_of_two()
        && stacked_bytecode.len() == (n << BUS_BITS)
        && n <= (1usize << MAX_LOG_BYTECODE)
        && (0..n).all(instruction)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::multilinear::multilinear_eval;

    fn lcg(state: &mut u64) -> u64 {
        *state = state
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        *state
    }

    #[test]
    fn evaluate_matches_the_fold() {
        let mut seed = 0x9E37_79B9_7F4A_7C15;
        for variables in [BUS_BITS, BUS_BITS + 3, BLOCK_LOG, BLOCK_LOG + 1] {
            let n = 1usize << (variables - BUS_BITS);
            let mut stacked = alloc::vec![0u64; 1usize << variables];
            stacked[3 * n..4 * n].fill(1u64 << OP_XOR);
            for slot in &mut stacked[4 * n..7 * n] {
                *slot = lcg(&mut seed);
            }
            // Put one valid KECCAK instruction at pc = 0 when n >= 2.
            if n >= 2 {
                stacked[3 * n] = 1u64 << OP_KECCAK;
                stacked[KECCAK_BYTECODE_FLAG_SLOT * n] = 1u64 << KECCAK_FLAG_STATE;
            }
            let point: Vec<E> = (0..variables)
                .map(|_| E::new(lcg(&mut seed), lcg(&mut seed), lcg(&mut seed)))
                .collect();
            let words: Vec<K> = stacked.iter().map(|&w| K(w)).collect();
            let bytecode = Bytecode::new(&stacked).ok();
            assert!(bytecode.is_some());
            if let Some(bc) = bytecode {
                let mut trace = LeanVmTrace::counts_only();
                assert_eq!(
                    bc.evaluate(&point, &mut trace),
                    multilinear_eval(&words, &point)
                );
                assert!(trace.stats.e_muls > 0);
            }
        }
    }

    #[test]
    fn rejects_invalid_bytecode() {
        // Non-zero header slot 0 rejected.
        let mut bad = alloc::vec![0u64; 16];
        bad[3] = 1u64 << OP_XOR;
        bad[0] = 1;
        assert_eq!(
            Bytecode::new(&bad).err(),
            Some(VerifierError::BytecodeShape)
        );

        // Invalid KECCAK flag (two write modes simultaneously) rejected.
        let mut bad_keccak = alloc::vec![0u64; 16];
        bad_keccak[3] = 1u64 << OP_KECCAK;
        bad_keccak[KECCAK_BYTECODE_FLAG_SLOT] =
            (1u64 << KECCAK_FLAG_STATE) | (1u64 << KECCAK_FLAG_TWO);
        assert_eq!(
            Bytecode::new(&bad_keccak).err(),
            Some(VerifierError::BytecodeShape)
        );
    }
}
