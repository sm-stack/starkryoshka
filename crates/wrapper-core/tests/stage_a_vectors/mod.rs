use starkryoshka_circuit_dsl::{encode, hash};
use starkryoshka_field::Fp;
use starkryoshka_wrapper_core::{PublicInputs, WrapMode, ZkVmId, stage_a::Policy};

pub fn inputs() -> PublicInputs {
    let v = [1, 2, 3, 4].map(Fp::from_u64);
    PublicInputs {
        zkvm_id: ZkVmId::Zisk,
        program_vkey: encode(v),
        public_values_hash: encode(hash(v)),
    }
}

pub fn replay() -> Result<(), Box<dyn std::error::Error>> {
    let public = inputs();
    for (mode, proof) in [
        (WrapMode::NonZk, &include_bytes!("nonzk.bin")[..]),
        (WrapMode::Zk, &include_bytes!("zk.bin")[..]),
    ] {
        let policy = Policy::new(mode);
        check(policy, public, proof)?;
        assert!(
            Policy::new(if mode == WrapMode::Zk {
                WrapMode::NonZk
            } else {
                WrapMode::Zk
            })
            .verify(public, proof)
            .is_err()
        );
    }
    Ok(())
}

pub fn check(
    policy: Policy,
    public: PublicInputs,
    bytes: &[u8],
) -> Result<(), Box<dyn std::error::Error>> {
    policy.schedule().validate()?;
    policy.verify(public, bytes)?;
    #[cfg(feature = "metrics")]
    {
        let stats = policy.verify_with_stats(public, bytes)?;
        println!("{stats:?}, permutations {}", stats.permutations());
    }
    let mut changed = public;
    changed.zkvm_id = ZkVmId::Sp1;
    assert!(policy.verify(changed, bytes).is_err());
    changed = public;
    changed.program_vkey[31] ^= 1;
    assert!(policy.verify(changed, bytes).is_err());
    changed = public;
    changed.public_values_hash[31] ^= 1;
    assert!(policy.verify(changed, bytes).is_err());
    let mut bad = bytes.to_vec();
    for start in [0, 24, 32, bytes.len() - 32] {
        bad[start..start + 8].copy_from_slice(&starkryoshka_field::MODULUS_BE_BYTES);
        assert!(policy.verify(public, &bad).is_err());
        bad.copy_from_slice(bytes);
    }
    let params = policy.schedule();
    let zk = params.wrap_mode == WrapMode::Zk;
    let pcs = 32 + 24 * (12 * 8 + 8 + 2 * usize::from(zk));
    let nonce = pcs + 48 * usize::from(params.folding_factors[0]) + 32 + 24;
    for i in [
        0,
        24,
        32,
        pcs - 1,
        pcs,
        nonce - 56,
        nonce - 24,
        nonce,
        nonce + 8,
        bytes.len() - 1,
    ] {
        bad[i] ^= 1;
        assert!(policy.verify(public, &bad).is_err());
        bad[i] ^= 1;
    }
    assert!(policy.verify(public, &bytes[..bytes.len() - 1]).is_err());
    bad.push(0);
    assert!(policy.verify(public, &bad).is_err());
    Ok(())
}
