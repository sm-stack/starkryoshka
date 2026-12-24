use starkryoshka_wrapper_core::{PublicInputs, WrapMode, ZkVmId, stage_b::Policy};

pub fn replay(public: PublicInputs) -> Result<(), Box<dyn std::error::Error>> {
    let plain = Policy::new(WrapMode::NonZk);
    let private = Policy::new(WrapMode::Zk);
    for (policy, other, proof) in [
        (plain, private, &include_bytes!("nonzk.bin")[..]),
        (private, plain, &include_bytes!("zk.bin")[..]),
    ] {
        policy.verify(public, proof)?;
        assert!(other.verify(public, proof).is_err());
        let mut changed = public;
        changed.zkvm_id = ZkVmId::Sp1;
        assert!(policy.verify(changed, proof).is_err());
        changed = public;
        changed.program_vkey[31] ^= 1;
        assert!(policy.verify(changed, proof).is_err());
        changed = public;
        changed.public_values_hash[31] ^= 1;
        assert!(policy.verify(changed, proof).is_err());
        assert!(policy.verify(public, &proof[..proof.len() - 1]).is_err());
        let mut bad = proof.to_vec();
        // Root, publics, row answers, zerocheck, openings, the BEEP body and its end.
        for index in [
            31,
            55,
            32 + 24 * 40 + 7,
            1500,
            3000,
            proof.len() / 2,
            proof.len() - 9,
            proof.len() - 1,
        ] {
            bad[index] ^= 1;
            assert!(policy.verify(public, &bad).is_err(), "accepted {index}");
            bad[index] ^= 1;
        }
        bad.push(0);
        assert!(policy.verify(public, &bad).is_err());
    }
    Ok(())
}
