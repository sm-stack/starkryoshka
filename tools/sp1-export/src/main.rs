//! Export a genuine shrink STARK from the SP1 6.10.0 recorded recursion input.
#![forbid(unsafe_code)]
use slop_algebra::PrimeField32;
use sp1_hypercube::{
    HashableKey, SP1PcsProofInner, SP1RecursionProof, ShardVerifier, inner_perm,
    prover::simple_prover,
};
use sp1_primitives::{
    SP1ExtensionField as EF, SP1Field as F, SP1GlobalContext as GC,
    fri_params::{recursion_fri_config, shrink_fri_config},
};
use sp1_recursion_circuit::{
    basefold::{
        RecursiveBasefoldVerifier, merkle_tree::MerkleTree, stacked::RecursiveStackedPcsVerifier,
        tcs::RecursiveMerkleTreeTcs,
    },
    jagged::{RecursiveJaggedEvalSumcheckConfig, RecursiveJaggedPcsVerifier},
    machine::{
        PublicValuesOutputDigest, SP1CompressRootVerifierWithVKey, SP1CompressWithVKeyWitnessValues,
    },
    shard::RecursiveShardVerifier,
    witness::Witnessable,
};
use sp1_recursion_compiler::{circuit::AsmCompiler, config::InnerConfig, ir::Builder};
use sp1_recursion_executor::{Executor, RecursionPublicValues};
use sp1_recursion_machine::RecursionAir;
use sp1_verifier::{VerifierRecursionVks, compressed::SP1CompressedVerifier};
use std::{borrow::Borrow, collections::BTreeMap, fs, marker::PhantomData, sync::Arc};

type Machine = RecursionAir<F, 3, 2>;
type Proof = SP1RecursionProof<GC, SP1PcsProofInner>;
type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

const SHRINK_KEY: [u32; 8] = [
    1_843_197_303,
    1_189_877_595,
    323_121_421,
    879_073_421,
    1_108_714_432,
    1_560_759_808,
    795_257_326,
    276_992_684,
];
mod plan;
mod verifier;

fn input() -> Result<SP1CompressWithVKeyWitnessValues<SP1PcsProofInner>> {
    let raw = fs::read("shrink_input.bin")?;
    let input: SP1CompressWithVKeyWitnessValues<SP1PcsProofInner> = bincode::deserialize(&raw)?;
    assert_eq!(bincode::serialize(&input)?, raw);
    assert_eq!(input.compress_val.vks_and_proofs.len(), 1);
    assert!(input.compress_val.is_complete);
    assert_eq!(input.merkle_val.vk_merkle_proofs.len(), 1);
    let (vk, proof) = input.compress_val.vks_and_proofs[0].clone();
    let public: &RecursionPublicValues<F> = proof.public_values.as_slice().borrow();
    let program_hash = public.sp1_vk_digest;
    println!(
        "program {:?}, digest {:?}",
        program_hash.map(|x| x.as_canonical_u32()),
        public
            .committed_value_digest
            .as_flattened()
            .iter()
            .map(PrimeField32::as_canonical_u32)
            .collect::<Vec<_>>()
    );
    let original = SP1RecursionProof {
        vk,
        proof,
        vk_merkle_proof: input.merkle_val.vk_merkle_proofs[0].clone(),
    };
    SP1CompressedVerifier::new().verify_compressed(&original, &program_hash)?;
    println!("verified compress input");
    Ok(input)
}

// Equivalent to shrink_program_from_input, using the checked compiler entry.
#[tokio::main(flavor = "current_thread")]
async fn main() -> Result<()> {
    let input = input()?;
    let verifier = RecursiveShardVerifier::<GC, Machine, InnerConfig> {
        machine: Machine::compress_machine(),
        pcs_verifier: RecursiveJaggedPcsVerifier {
            stacked_pcs_verifier: RecursiveStackedPcsVerifier::new(
                RecursiveBasefoldVerifier {
                    fri_config: recursion_fri_config(),
                    tcs: RecursiveMerkleTreeTcs::<InnerConfig, GC>(PhantomData),
                },
                20,
            ),
            max_log_row_count: 21,
            jagged_evaluator: RecursiveJaggedEvalSumcheckConfig::<GC>(PhantomData),
        },
        _phantom: PhantomData,
    };
    let mut builder = Builder::<InnerConfig>::default();
    let value = input.read(&mut builder);
    SP1CompressRootVerifierWithVKey::verify(
        &mut builder,
        &verifier,
        value,
        true,
        PublicValuesOutputDigest::Reduce,
    );
    let program = Arc::new(
        AsmCompiler::default()
            .compile_inner(builder.into_root_block())
            .validate()
            .map_err(|_| "invalid recursion program")?,
    );
    let mut stream = Vec::new();
    Witnessable::<InnerConfig>::write(&input, &mut stream);
    let mut executor = Executor::<F, EF, _>::new(Arc::clone(&program), inner_perm());
    executor.witness_stream = stream.into();
    executor.run().map_err(|_| "execution failed")?;
    println!("executed shrink program");
    let prover = simple_prover(ShardVerifier::from_basefold_parameters(
        shrink_fri_config(),
        18,
        19,
        Machine::shrink_machine(),
    ));
    let path = std::path::Path::new("shrink.bin");
    let (vk, proof) = if path.exists() {
        let bytes = fs::read(path)?;
        let saved: Proof = bincode::deserialize(&bytes)?;
        assert_eq!(bytes, bincode::serialize(&saved)?);
        let (_, derived) = prover.setup(program).await;
        assert_eq!(saved.vk, derived);
        let keys = VerifierRecursionVks::default();
        assert!(keys.vk_verification() && keys.verify(&saved.vk_merkle_proof, &derived));
        (derived, saved.proof)
    } else {
        prover
            .setup_and_prove_shard(program, None, executor.record)
            .await
    };
    assert_eq!(
        vk.hash_koalabear().map(|x| x.as_canonical_u32()),
        SHRINK_KEY
    );
    let expected: &RecursionPublicValues<F> = input.compress_val.vks_and_proofs[0]
        .1
        .public_values
        .as_slice()
        .borrow();
    let actual: &RecursionPublicValues<F> = proof.public_values.as_slice().borrow();
    assert_eq!(actual.sp1_vk_digest, expected.sp1_vk_digest);
    assert_eq!(
        actual.committed_value_digest,
        expected.committed_value_digest
    );
    let mut challenger = prover.challenger();
    vk.observe_into(&mut challenger);
    prover
        .verifier()
        .verify_shard(&vk, &proof, &mut challenger)
        .map_err(|_| "shrink STARK rejected")?;
    println!(
        "verified shrink STARK, vk {:?}",
        vk.hash_koalabear().map(|x| x.as_canonical_u32())
    );
    let result = with_membership(vk, proof)?;
    verifier::export(&result)?;
    let wire = bincode::serialize(&result)?;
    if path.exists() {
        assert_eq!(fs::read(path)?, wire);
    } else {
        fs::write(path, &wire)?;
    }
    println!("verified vk path and {} proof bytes", wire.len());
    Ok(())
}

fn with_membership(
    vk: sp1_hypercube::MachineVerifyingKey<GC>,
    proof: sp1_hypercube::ShardProof<GC, SP1PcsProofInner>,
) -> Result<Proof> {
    let keys: BTreeMap<[F; 8], usize> = bincode::deserialize(&fs::read("vk_map.bin")?)?;
    let keys: Vec<_> = keys.into_keys().collect();
    let i = keys
        .binary_search(&vk.hash_koalabear())
        .map_err(|_| "missing shrink vk")?;
    let (root, tree) = MerkleTree::<GC>::commit(keys);
    let vk_merkle_proof = tree.open(i).1;
    let trusted = VerifierRecursionVks::default();
    assert_eq!(trusted.root(), root);
    assert!(trusted.vk_verification());
    assert!(trusted.verify(&vk_merkle_proof, &vk));
    Ok(SP1RecursionProof {
        vk,
        proof,
        vk_merkle_proof,
    })
}
