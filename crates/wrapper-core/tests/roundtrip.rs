//! Fresh one-stage proofs under both setup policies.
#![cfg(all(feature = "prover", feature = "test-vectors"))]
use starkryoshka_circuit_dsl::{Trace, encode, hash};
use starkryoshka_field::Fp;
use starkryoshka_transcript::Keccak256Hasher as K;
use starkryoshka_whir::Committed;
use starkryoshka_wrapper_core::{
    PublicInputs, SetupMode, WrapMode, ZkVmId,
    mini::{Fixed, Policy},
    n16,
};

#[test]
fn one_stage() -> Result<(), Box<dyn std::error::Error>> {
    let key = [5, 6, 7, 8].map(Fp::from_u64);
    let public = PublicInputs {
        zkvm_id: ZkVmId::Zisk,
        program_vkey: encode(key),
        public_values_hash: encode(hash(key)),
    };
    for setup in [SetupMode::DirectEval, SetupMode::CommittedTree] {
        for mode in [WrapMode::NonZk, WrapMode::Zk] {
            let policy = Policy::test_only(mode, setup);
            if setup == SetupMode::CommittedTree {
                let zeros = vec![Fp::ZERO; 1 << 16];
                let schedule = setup.schedule(n16(mode, true));
                let oracle = Committed::<K>::new(schedule, &zeros, Some(&Trace::setup()))?;
                assert_eq!(
                    hex::encode(oracle.roots().1),
                    hex::encode(policy.setup_root())
                );
            }
            let proof = policy.prove(public)?;
            let fixed = Fixed {
                root: proof.root,
                frontier: (!proof.frontier.is_empty()).then_some(&proof.frontier),
            };
            policy.verify(public, fixed, &proof.bytes)?;
            for i in [0, 40, 32 + policy.zero_len(), proof.bytes.len() - 1] {
                let mut bad = proof.bytes.clone();
                bad[i] ^= 1;
                assert!(policy.verify(public, fixed, &bad).is_err());
            }
        }
    }
    Ok(())
}
