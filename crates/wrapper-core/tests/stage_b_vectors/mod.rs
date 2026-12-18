use starkryoshka_wrapper_core::{PublicInputs, WrapMode, stage_b::Policy};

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
        changed.program_vkey[31] ^= 1;
        assert!(policy.verify(changed, proof).is_err());
        changed = public;
        changed.public_values_hash[31] ^= 1;
        assert!(policy.verify(changed, proof).is_err());
        assert!(policy.verify(public, &proof[..proof.len() - 1]).is_err());
    }
    Ok(())
}
