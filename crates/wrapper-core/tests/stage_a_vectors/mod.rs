use starkryoshka_circuit_dsl::{encode, permute};
use starkryoshka_wrapper_core::{PublicInputs, WrapMode, ZkVmId, stage_a::Policy};

pub fn inputs() -> PublicInputs {
    let v = [1, 2, 3, 4];
    PublicInputs {
        zkvm_id: ZkVmId::Zisk,
        program_vkey: encode(v),
        public_values_hash: encode(permute(v)),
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
        #[cfg(feature = "metrics")]
        {
            let stats = policy.verify_with_stats(public, proof)?;
            let expected = match mode {
                WrapMode::NonZk => (72664, 211, 144, 303, 4279, 44843),
                WrapMode::Zk => (78904, 264, 150, 315, 4914, 57339),
            };
            assert_eq!(
                (
                    proof.len(),
                    stats.transcript,
                    stats.leaves,
                    stats.parents,
                    stats.gkr_products,
                    stats.whir_products
                ),
                expected
            );
        }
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
        println!(
            "{stats:?}, permutations {}, fifth powers {}, direct cells {}, fits n14 {}",
            stats.permutations(),
            stats.sbox_cells(),
            stats.arithmetic_cells(),
            stats.fits_n14()
        );
        assert!(stats.sbox_cells() > 16384);
        assert!(!stats.fits_n14());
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
    for start in [0, 24, bytes.len() - 24] {
        bad[start..start + 24].copy_from_slice(&starkryoshka_field::MODULUS_BE_BYTES);
        assert!(policy.verify(public, &bad).is_err());
        bad.copy_from_slice(bytes);
    }
    let params = policy.schedule();
    let zk = params.wrap_mode == WrapMode::Zk;
    let zero_end = 48 + if zk { 1584 } else { 1536 };
    let pcs = zero_end + if zk { 7488 } else { 6912 };
    let nonce = pcs + 48 * usize::from(params.folding_factors[0]) + 48 + 24;
    for i in [
        0,
        24,
        48,
        zero_end,
        pcs,
        nonce - 72,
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
