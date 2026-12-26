//! The `leanVM` Stage A relation does not mention a `leanVM` proof.
//!
//! Its constraints only say that every query cell lies in one of two public
//! tables. The carry identities of the binary-field chip are checked by the
//! trace compiler, never by the verifier, and no cell is tied to the public
//! inputs. This test proves an arbitrary statement from an empty trace. It
//! documents the gap: nothing may treat this proof as evidence of a `leanVM`
//! execution, and the recursion VM must not wrap it.
#![cfg(feature = "prover")]

use starkryoshka_adapter_leanvm::public_inputs;
use starkryoshka_circuit_dsl::leanvm::{
    air_logup::prover::QueryRow,
    binary_chip::prover::{CompiledLeanVmTrace, CompiledStats},
};
use starkryoshka_field::Fp;
use starkryoshka_wrapper_core::leanvm::{Policy, prove, verify};

#[test]
fn an_empty_trace_proves_any_statement() -> Result<(), Box<dyn std::error::Error>> {
    let rows = 1 << 16;
    let empty = CompiledLeanVmTrace {
        query_rows: vec![QueryRow::default(); rows],
        perm_count: 0,
        stats: CompiledStats {
            u16_lookups: 0,
            triple5_lookups: 0,
            binary_rows: 0,
            poseidon2_rows: 0,
            total_rows: rows,
            row_log: 16,
        },
    };
    // No program has this key, and nobody computed this output.
    let public = public_inputs([0xdead; 4].map(Fp::from_u64), [0xbeef; 4].map(Fp::from_u64));
    let policy = Policy::test_only(16);
    let proof = prove(policy, public, &empty)?;
    verify(policy, public, &proof)?;
    Ok(())
}
