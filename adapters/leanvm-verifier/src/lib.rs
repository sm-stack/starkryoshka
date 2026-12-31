//! Verifier for leanVM (Poseidon2 outer) aggregate proofs.
//!
//! A port of the `verifier` crate of [leanVM](https://github.com/leanEthereum/leanVM) at `521e2b2`, and of what its
//! `claims` and `aggregation` crates check, to `no_std`. Copyright (c) 2026 leanEthereum, MIT or Apache-2.0
//! (`LICENSE-MIT`, `LICENSE-APACHE`). The protocol modules keep upstream's functions, names and order, so that the two
//! read side by side. Differences:
//!
//! - The outer Merkle tree and the Fiat-Shamir sponge are Goldilocks Poseidon2 ([`sponge`]). Everything inside the
//!   virtual machine is still Keccak-256.
//! - A digest with a noncanonical lane is rejected.
//! - The walk that checks nothing and the record of a proof are gone.
//! - The claim on the program's bytecode can be returned instead of checked ([`AggregateProof::reduce`]).
//! - A malformed proof is an error, never a panic: no `unwrap` or `expect`, and the size and index arithmetic on what
//!   a proof announces is checked.
//!
//! This verifies proofs of OUR PATCHED leanVM: `patches/leanvm-521e2b2-poseidon2-outer.patch` built with its
//! `poseidon2-outer` feature. Vanilla upstream's outer Merkle tree and Fiat-Shamir sponge are Keccak, so its proofs
//! do not verify here. The fixtures in `fixtures/` were exported from the patched build (`patches/README.md`).
#![no_std]
#![allow(
    missing_docs,
    clippy::unreadable_literal,
    clippy::must_use_candidate,
    reason = "stylistic only, kept close to upstream; nothing here hides a panic or an overflow"
)]

extern crate alloc;
#[cfg(any(test, feature = "count"))]
extern crate std;

pub mod aggregate;
mod bus;
mod bytecode;
#[cfg(feature = "count")]
pub mod count;
#[cfg(not(feature = "count"))]
mod count;
pub mod da;
mod field;
mod hash;
#[cfg(feature = "witness")]
pub use hash::{KECCAK_PI, KECCAK_RC, KECCAK_RHO, keccak_hash};
pub mod keccak;
pub mod layout;
mod multilinear;
#[cfg(feature = "witness")]
pub mod opening;
#[cfg(test)]
mod oracle;
mod ring_switch;
#[cfg(feature = "leanpcs")]
pub use ring_switch::ring_switch_challenges;
pub mod sponge;
mod transcript;
#[cfg(feature = "test-vectors")]
pub mod vectors;
mod whir;
#[cfg(feature = "leanpcs")]
pub mod pcs {
    pub use crate::field::{full_rank, powers};
    pub use crate::hash::{KECCAK_PI, KECCAK_RC, KECCAK_RHO, ROUNDS, STATE_LANES};
    pub use crate::multilinear::{dot, eq_eval, eq_kernel, multilinear_eval};
    pub use crate::transcript::Transcript;
    pub use crate::whir::{Shape, derive_config_with, verify_config, verify_roots};
}
#[cfg(feature = "witness")]
pub mod witness;

pub use aggregate::{AggregateClaims, AggregateProof, verify_aggregate};
pub use bytecode::{Bytecode, KECCAK_BYTECODE_FLAG_SLOT, keccak_flags_are_valid};
pub use field::{E, K, clmul};
pub use layout::{
    MAX_LOG_BYTECODE, MAX_LOG_MEMORY, MAX_STACKED_LOG, MAX_TABLE_LOG, MIN_LOG_MEMORY, MIN_STACKED_LOG, TAG,
    min_execution_stacked_log,
};
pub use transcript::SECURITY_BITS;
pub use whir::{
    INITIAL_FOLDING_FACTOR, MAX_LOG_INV_RATE, MIN_LOG_INV_RATE, QUERY_GRINDING_BITS, RESIDUAL_MAX_LOG,
    RS_DOMAIN_INITIAL_REDUCTION_FACTOR, RS_DOMAIN_SUBSEQUENT_REDUCTION_FACTOR, SUBSEQUENT_FOLDING_FACTOR, whir_queries,
};

// What the prover and the aggregation's guest constants and witness read of the protocol.
pub use bus::N_TREES as N_BUS_TREES;
pub use hash::Digest;
pub use multilinear::{Placement, stack_offsets};
pub use whir::{Subspace, WhirConfig, derive_config, subspace_roots};

use alloc::{boxed::Box, vec, vec::Vec};
use bus::{ColumnClaim, table_sumcheck, verify_bus_balance};
use field::powers;
use keccak::{INPUT_WORDS, OUTPUT_WORDS, verify_keccak};
use layout::{
    GLOBAL_COLUMN_BASES, KECCAK_INW, KECCAK_OUT, MEMORY_0, MEMORY_1, MEMORY_2, N_TABLES, OP_KECCAK, QKECCAK,
    build_layout,
};
use multilinear::{dot, eq_eval, multilinear_eval};
use ring_switch::ring_switch;
use sponge::OuterDigest;
use transcript::Transcript;
use whir::verify_whir;

/// Why a proof was rejected.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum VerifierError {
    MultilinearSize,
    NotPowerOfTwo,
    ProofExhausted,
    GrindingNonce,
    MerkleRootMismatch,
    ProofNotConsumed,
    /// The GKR layer whose children do not match its sumcheck.
    GkrLayer(usize),
    BusCountZero,
    BytecodeValue,
    TableSumcheckTerminal,
    AnnouncedTableSizes,
    WhirShape,
    QueryCountLadder,
    WhirFinalQuery,
    WhirTerminal,
    WhirNoTerminalLevel,
    KeccakProduct,
    KeccakLayer,
    KeccakOpening,
    AnnouncedHighLimb,
    PcsInverseRate,
    CommittedSize,
    StackedClaims,
    BytecodeShape,
    /// A digest of the outer tree has a lane that is not canonical.
    DigestEncoding,
    /// A list of claims is not strictly sorted.
    UnsortedClaims,
    /// A Merkle opening of no query, which would authenticate nothing.
    EmptyOpening,
    /// Two operands that must have the same length do not.
    LengthMismatch,
    /// Size or index arithmetic out of range.
    ArithmeticOverflow,
    /// A column the protocol opens has no place in the stack.
    UncommittedColumn,
    /// Unsupported circuit dimensions.
    InvalidCircuitShape,
    /// Wrong number of public words.
    PublicInputCount,
    /// Claim digest does not match the statement.
    StatementMismatch,
    /// A required challenge or evaluation is zero.
    ZeroChallenge,
    /// Masking rank check failed.
    MaskRank,
    /// Serialized bytes of another type or version.
    EncodingVersion,
}

impl core::fmt::Display for VerifierError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        let message = match self {
            Self::MultilinearSize => "multilinear table has the wrong size",
            Self::NotPowerOfTwo => "expected a power of two",
            Self::ProofExhausted => "proof too short",
            Self::GrindingNonce => "invalid grinding nonce",
            Self::MerkleRootMismatch => "Merkle root mismatch",
            Self::ProofNotConsumed => "proof longer than the protocol reads",
            Self::GkrLayer(layer) => return write!(f, "GKR layer {layer}: children do not match the sumcheck"),
            Self::BusCountZero => "a bus count is zero",
            Self::BytecodeValue => "bytecode evaluation mismatch",
            Self::TableSumcheckTerminal => "table sumcheck terminal mismatch",
            Self::AnnouncedTableSizes => "invalid announced table sizes",
            Self::WhirShape => "invalid WHIR shape",
            Self::QueryCountLadder => "tabulated query count does not match the ladder",
            Self::WhirFinalQuery => "WHIR final query does not match the final polynomial",
            Self::WhirTerminal => "WHIR terminal check failed",
            Self::WhirNoTerminalLevel => "WHIR verification ended without a terminal level",
            Self::KeccakProduct => "Keccak product polynomial does not carry the claim",
            Self::KeccakLayer => "Keccak layer evaluations do not match the sumcheck",
            Self::KeccakOpening => "Keccak opening ends on the wrong value",
            Self::AnnouncedHighLimb => "announced size has a nonzero high limb",
            Self::PcsInverseRate => "invalid PCS inverse rate",
            Self::CommittedSize => "committed size outside the PCS window",
            Self::StackedClaims => "invalid number of stacked claims",
            Self::BytecodeShape => "bytecode is not the encoding of a program",
            Self::DigestEncoding => "noncanonical digest",
            Self::UnsortedClaims => "a list of claims is not strictly sorted",
            Self::EmptyOpening => "Merkle opening of no query",
            Self::LengthMismatch => "operands of mismatched lengths",
            Self::ArithmeticOverflow => "size or index arithmetic out of range",
            Self::InvalidCircuitShape => "unsupported circuit dimensions",
            Self::PublicInputCount => "wrong number of public words",
            Self::StatementMismatch => "claim digest does not match the statement",
            Self::ZeroChallenge => "a required challenge or evaluation is zero",
            Self::MaskRank => "masking rank check failed",
            Self::EncodingVersion => "unsupported encoding type or version",
            Self::UncommittedColumn => "an opened column is not committed",
        };
        f.write_str(message)
    }
}

impl core::error::Error for VerifierError {}

fn require(condition: bool, error: VerifierError) -> Result<(), VerifierError> {
    #[cfg(feature = "witness")]
    witness::native_check(error);
    if condition { Ok(()) } else { Err(error) }
}

/// The stacked opening's batching is accounted for up to this many claims, the ring-switched one included. The count
/// follows from the announced shape, so a replay checks it too, like the committed size.
pub const MAX_STACKED_CLAIMS: usize = 512;

/// The weight a claim puts on the stack, and the value it claims for it.
type StackClaim<'a> = (Box<dyn Fn(&[E]) -> Result<E, VerifierError> + 'a>, E);

/// Discharge every claim on the committed stack in one opening: the same powers of one challenge
/// batch the values into the target, and the weights into the basis WHIR evaluates at its terminal point.
fn verify_stacked_opening(
    transcript: &mut Transcript,
    root: OuterDigest,
    stack_log: usize,
    lanes: usize,
    log_inv_rate: usize,
    claims: &[StackClaim],
) -> Result<(), VerifierError> {
    let values: Vec<E> = claims.iter().map(|(_, value)| *value).collect();
    require(claims.len() <= MAX_STACKED_CLAIMS, VerifierError::StackedClaims)?;
    let scales = powers(transcript.sample(), claims.len());
    let evaluate_basis = |point: &[E]| {
        let weights = claims
            .iter()
            .map(|(weight, _)| weight(point))
            .collect::<Result<Vec<E>, _>>()?;
        dot(&scales, &weights)
    };
    let target = dot(&scales, &values)?;
    verify_whir(
        transcript,
        stack_log,
        lanes,
        log_inv_rate,
        target,
        root,
        &evaluate_basis,
    )
}

/// The OOD sample read right after the root commitment, which makes the PCS binding: a point `z` of the committed
/// variables, then the committed multilinear at `z`. Its claim follows every other stacked claim. Two candidates of
/// the list agree at a random `z` with probability at most `mu / |E|`, so it takes no grind.
fn read_ood(transcript: &mut Transcript, vars: usize) -> Result<StackClaim<'static>, VerifierError> {
    let z = transcript.samples(vars);
    let value = transcript.next_scalar()?;
    Ok((Box::new(move |x| eq_eval(&z, x)), value))
}

/// A claim on the stacked bytecode of a program: its multilinear extension at `point`, least significant bit first.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BytecodeClaim {
    pub point: Vec<E>,
    pub value: E,
}

/// Verify that `proof` shows an execution of `bytecode` (the stacked bytecode multilinear) on the 256-bit `public_input`.
///
/// # Errors
/// Rejects any proof that is not a valid execution proof of `bytecode` on `public_input`.
pub fn verify_execution(bytecode: &Bytecode, public_input: &[u8; 32], proof: &[u8]) -> Result<(), VerifierError> {
    let claim = reduce_execution(&bytecode.fiat_shamir_iv(), bytecode.variables(), public_input, proof)?;
    // 8] The bus's bytecode claim, last: a pass over the bytecode.
    bytecode.check(&claim)
}

/// The KECCAK table's claims at its point on the output words, `out`, and the input words, `input`, as one claim on the
/// output words and one on the input words, batched by the powers of one challenge `r_word`, output word `w`
/// weighing `r_word^w` and input word `v` weighing `r_word^(OUTPUT_WORDS + v)` (§sec:e2e-keccak): what the Keccak
/// reduction takes. Each is its weights, per word, and its value.
fn keccak_claims(transcript: &mut Transcript, out: &[E], input: &[E]) -> Result<[(Vec<E>, E); 2], VerifierError> {
    let weights = powers(transcript.sample(), OUTPUT_WORDS + INPUT_WORDS);
    let (w_out, w_in) = weights.split_at(OUTPUT_WORDS);
    Ok([(w_out.to_vec(), dot(w_out, out)?), (w_in.to_vec(), dot(w_in, input)?)])
}

/// [`verify_execution`] up to its claim on the bytecode, whose stacked multilinear has `variables` variables and gives
/// the Fiat-Shamir IV `iv`. The proof is valid only if the claim holds.
///
/// # Errors
/// Rejects any proof whose transcript does not reduce to a claim on the bytecode.
#[expect(
    clippy::too_many_lines,
    reason = "upstream's steps in order, with the ends of the count phases"
)]
pub fn reduce_execution(
    iv: &[u8; 32],
    variables: usize,
    public_input: &[u8; 32],
    proof: &[u8],
) -> Result<BytecodeClaim, VerifierError> {
    let public_input = Digest(*public_input);
    let mut transcript = Transcript::new(proof, Digest(*iv), public_input);

    // 1] memory log-size, table row counts, and log-inv-rate in WHIR
    let announced = transcript.next_scalars(2 + N_TABLES)?;
    #[cfg(feature = "witness")]
    let announced: Vec<_> = announced
        .into_iter()
        .enumerate()
        .map(|(i, value)| witness::announcement(value, i))
        .collect();
    #[cfg(not(feature = "witness"))]
    let announced: Vec<_> = announced.into_iter().map(E::limbs).collect();
    require(
        announced.iter().all(|value| value[1..] == [0; 2]),
        VerifierError::AnnouncedHighLimb,
    )?;
    let (log_memory, rest) = announced.split_first().ok_or(VerifierError::ProofExhausted)?;
    let (log_inverse_rate, table_rows) = rest.split_last().ok_or(VerifierError::ProofExhausted)?;
    let table_rows: Vec<u64> = table_rows.iter().map(|value| value[0]).collect();
    let log_inverse_rate = usize::try_from(log_inverse_rate[0]).map_err(|_| VerifierError::PcsInverseRate)?;
    require(
        (MIN_LOG_INV_RATE..=MAX_LOG_INV_RATE).contains(&log_inverse_rate),
        VerifierError::PcsInverseRate,
    )?;
    let layout = build_layout(variables, log_memory[0], &table_rows)?;
    require(
        (MIN_STACKED_LOG..=MAX_STACKED_LOG).contains(&layout.stack_log),
        VerifierError::CommittedSize,
    )?;

    // 2] parse WHIR commitment: one Merkle root, then its OOD sample, which binds the commitment to one polynomial.
    let root = transcript.next_digest()?;
    let ood = read_ood(&mut transcript, layout.stack_log)?;
    count::end(count::Phase::Setup);

    // 3] Bus: one batched GKR over the push, pull and count trees, then the leaf decomposition, which leaves each table
    // a degree-2 claim per tree.
    let bus = verify_bus_balance(&layout, &mut transcript)?;
    count::end(count::Phase::Bus);

    // 4] One batched (back-loaded) "table sumcheck" over every table, at the bus point, proving the target the
    // trees' leaf claims derive. Each bus tree takes one power of xi, shared by every table.
    let xi = transcript.sample();
    let form_powers = powers(xi, N_BUS_TREES);
    let target = dot(&form_powers, &bus.totals)?;
    let evaluations = table_sumcheck(
        &layout.tables,
        &layout.table_log_heights,
        &bus.forms,
        &form_powers,
        &bus.point,
        target,
        &mut transcript,
    )?;
    let mut claims = bus.claims;
    for (base, (point, values)) in GLOBAL_COLUMN_BASES.into_iter().zip(&evaluations) {
        claims.extend(values.iter().enumerate().map(|(local, &value)| ColumnClaim {
            column: base + local,
            point: point.clone(),
            value,
        }));
    }

    // 5] binding the public input: each memory limb's claim is that limb's public line at the challenge, which the
    // verifier evaluates itself, so the prover sends nothing. The public input's words are 128-bit, so the top limb's
    // claim is zero.
    let public_challenge = transcript.sample();
    let (first, second) = public_input.halves();
    let memory = layout.placements[MEMORY_0].ok_or(VerifierError::UncommittedColumn)?;
    let mut public_point = vec![E::ZERO; memory.variables];
    *public_point.first_mut().ok_or(VerifierError::AnnouncedTableSizes)? = public_challenge;
    let public_pairs = first.limbs().into_iter().zip(second.limbs());
    for (column, (low, high)) in [MEMORY_0, MEMORY_1, MEMORY_2].into_iter().zip(public_pairs) {
        #[cfg(feature = "witness")]
        let words = [low, high].map(|x| witness::source(K(x), witness::Input::Public));
        #[cfg(not(feature = "witness"))]
        let words = [K(low), K(high)];
        claims.push(ColumnClaim {
            column,
            point: public_point.clone(),
            value: multilinear_eval(&words, &[public_challenge])?,
        });
    }

    count::end(count::Phase::Tables);

    // 6] KECCAK validity. The table's claims on its output and input words become a claim on the output and one on the
    // input words at the table's point (`keccak_claims`), which the reduction takes: they leave the batch, their columns
    // having no placement.
    let (point, values) = evaluations.get(OP_KECCAK).ok_or(VerifierError::LengthMismatch)?;
    let words = |at: usize, len: usize| values.get(at..at + len).ok_or(VerifierError::LengthMismatch);
    let [output, inputs] = keccak_claims(
        &mut transcript,
        words(KECCAK_OUT, OUTPUT_WORDS)?,
        words(KECCAK_INW, INPUT_WORDS)?,
    )?;
    let (opening, slices) = verify_keccak(
        &mut transcript,
        layout.keccak,
        point,
        (&output.0, output.1),
        (&inputs.0, inputs.1),
    )?;

    count::end(count::Phase::Keccak);

    // 7] Ring-switching: the opening's slices. Its claim is supported on q_keccak's region of the stack, so its weight
    // carries the placement's selector, and it leads the batch, taking the first power.
    let qkeccak = layout.placements[QKECCAK].ok_or(VerifierError::UncommittedColumn)?;
    let (target, weight) = ring_switch(opening, &slices, &mut transcript);
    count::end(count::Phase::RingSwitch);
    let mut stack_claims: Vec<StackClaim> = vec![(
        Box::new(move |x| {
            let low = x.get(..qkeccak.variables).ok_or(VerifierError::LengthMismatch)?;
            Ok(qkeccak.eq_above(x)? * weight(low)?)
        }),
        target,
    )];
    for claim in &claims {
        stack_claims.extend(claim.on_stack(&layout)?);
    }
    stack_claims.push(ood);
    verify_stacked_opening(
        &mut transcript,
        root,
        layout.stack_log,
        layout.stack_lanes,
        log_inverse_rate,
        &stack_claims,
    )?;
    count::end(count::Phase::Opening);

    transcript.finish()?;
    Ok(BytecodeClaim {
        point: bus.bytecode_point,
        value: bus.bytecode_value,
    })
}

#[cfg(test)]
#[allow(clippy::expect_used, clippy::cast_possible_truncation, reason = "tests")]
mod tests;
