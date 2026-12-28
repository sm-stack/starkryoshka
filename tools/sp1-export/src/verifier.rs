//! Compile and execute the shard verifier before lowering any instructions.
use super::{EF, F, GC, InnerConfig, Machine, Proof, Result, plan};
use slop_algebra::AbstractField;
use sp1_hypercube::inner_perm;
use sp1_primitives::fri_params::shrink_fri_config;
use sp1_recursion_circuit::{
    SP1FieldConfigVariable, challenger::CanObserveVariable, hash::Poseidon2SP1FieldHasherVariable,
};
use sp1_recursion_circuit::{
    basefold::{
        RecursiveBasefoldVerifier, stacked::RecursiveStackedPcsVerifier,
        tcs::RecursiveMerkleTreeTcs,
    },
    jagged::{RecursiveJaggedEvalSumcheckConfig, RecursiveJaggedPcsVerifier},
    shard::RecursiveShardVerifier,
    witness::Witnessable,
};
use sp1_recursion_compiler::ir::Felt;
use sp1_recursion_compiler::{circuit::AsmCompiler, ir::Builder};
use sp1_recursion_executor::NUM_PV_ELMS_TO_HASH;
use sp1_recursion_executor::{Executor, RecursionPublicValues};
use sp1_verifier::VerifierRecursionVks;
use std::{borrow::Borrow, marker::PhantomData, sync::Arc};

pub(super) fn export(input: &Proof) -> Result<()> {
    let verifier = RecursiveShardVerifier::<GC, Machine, InnerConfig> {
        machine: Machine::shrink_machine(),
        pcs_verifier: RecursiveJaggedPcsVerifier {
            stacked_pcs_verifier: RecursiveStackedPcsVerifier::new(
                RecursiveBasefoldVerifier {
                    fri_config: shrink_fri_config(),
                    tcs: RecursiveMerkleTreeTcs::<InnerConfig, GC>(PhantomData),
                },
                18,
            ),
            max_log_row_count: 19,
            jagged_evaluator: RecursiveJaggedEvalSumcheckConfig::<GC>(PhantomData),
        },
        _phantom: PhantomData,
    };
    let mut builder = Builder::<InnerConfig>::default();
    let b = &mut builder;
    let vk = input.vk.read(b);
    let proof = input.proof.read(b);
    let mut chal = <GC as SP1FieldConfigVariable<InnerConfig>>::challenger_variable(b);
    chal.observe(b, vk.preprocessed_commit);
    chal.observe_slice(b, vk.pc_start);
    chal.observe_slice(b, vk.initial_global_cumulative_sum.0.x.0);
    chal.observe_slice(b, vk.initial_global_cumulative_sum.0.y.0);
    chal.observe(b, vk.untrusted_config.enable_untrusted_programs);
    let zero: Felt<F> = b.eval(F::zero());
    for _ in 0..6 {
        chal.observe(b, zero);
    }
    verifier.verify_shard(b, &vk, &proof, &mut chal);
    let public: &RecursionPublicValues<Felt<F>> = proof.public_values.as_slice().borrow();
    b.assert_felt_eq(public.is_complete, F::one());
    b.assert_felt_eq(public.exit_code, F::zero());
    for (expected, x) in VerifierRecursionVks::default()
        .root()
        .into_iter()
        .zip(public.vk_root)
    {
        b.assert_felt_eq(x, expected);
    }
    let digest = GC::poseidon2_hash(b, &proof.public_values[..NUM_PV_ELMS_TO_HASH]);
    for (d, x) in digest.into_iter().zip(public.digest) {
        b.assert_felt_eq(d, x);
    }
    GC::commit_recursion_public_values(b, *public);
    let program = Arc::new(
        AsmCompiler::default()
            .compile_inner(builder.into_root_block())
            .validate()
            .map_err(|_| "verifier compile error")?,
    );
    println!(
        "shrink verification uses {} cells, {:?}",
        program.total_memory, program.event_counts
    );
    let mut stream = Vec::new();
    Witnessable::<InnerConfig>::write(&input.vk, &mut stream);
    Witnessable::<InnerConfig>::write(&input.proof, &mut stream);
    let mut executor = Executor::<F, EF, _>::new(Arc::clone(&program), inner_perm());
    executor.witness_stream = stream.into();
    executor.run().map_err(|_| "shrink verification failed")?;
    assert!(executor.witness_stream.is_empty());
    plan::export(input, &program)
}
