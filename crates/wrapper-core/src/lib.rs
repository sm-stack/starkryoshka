//! Shared statement and protocol boundaries for the STARK wrapper.
#![cfg_attr(not(feature = "std"), no_std)]

/// Verified production WHIR schedules.
pub mod generated_params;

pub use starkryoshka_adapter_common::{PublicInputs, ZkVmId};
pub use starkryoshka_transcript::{Digest, Hasher, Transcript};
pub use starkryoshka_whir::WhirVerifier;

#[cfg(feature = "prover")]
pub use starkryoshka_whir::sample_zk_mask;
pub use starkryoshka_whir::{
    BlindingError, WhirParams, WrapMode, ZkBlindingBudget, validate_zk_dof,
};

#[cfg(test)]
mod tests {
    use super::{
        BlindingError, WrapMode, ZkBlindingBudget,
        generated_params::{n14, n16, n18, n20},
    };
    use starkryoshka_transcript::{Keccak256Hasher as K, TranscriptError};

    #[test]
    fn generated_schedules_validate() {
        for mode in [WrapMode::NonZk, WrapMode::Zk] {
            for schedule in [super::n14, super::n16, super::n18, super::n20] {
                for frontier in [false, true] {
                    assert_eq!(schedule(mode, frontier).validate(), Ok(()));
                }
            }
        }
    }

    #[test]
    fn budget_boundary() {
        const CHECK: Result<ZkBlindingBudget, BlindingError> =
            ZkBlindingBudget::new(n16::MIN_BLINDING_DOF, n16::MIN_BLINDING_DOF);
        assert!(CHECK.is_ok());
        for n in [
            n14::MIN_BLINDING_DOF,
            n16::MIN_BLINDING_DOF,
            n18::MIN_BLINDING_DOF,
            n20::MIN_BLINDING_DOF,
        ] {
            assert_eq!(
                ZkBlindingBudget::new(n - 1, n),
                Err(BlindingError::InsufficientDof)
            );
            assert!(ZkBlindingBudget::new(n, n).is_ok());
        }
        assert_eq!(
            ZkBlindingBudget::new(0, 0),
            Err(BlindingError::MissingExposure)
        );
    }

    #[test]
    fn mode_binding() -> Result<(), TranscriptError> {
        let base = [3; 32];
        assert!(matches!(
            super::Transcript::<K>::init_with_mode(0, 0, 2, base, [0; 32], b"s"),
            Err(TranscriptError::InvalidMode)
        ));
        let public = WrapMode::NonZk;
        let private = WrapMode::Zk;
        assert_ne!(
            public.param_digest::<K>(base)?,
            private.param_digest::<K>(base)?
        );
        assert_ne!(
            public.init::<K>(0, 0, base, [0; 32], b"s")?.state(),
            private.init::<K>(0, 0, base, [0; 32], b"s")?.state()
        );
        Ok(())
    }

    #[cfg(feature = "prover")]
    #[test]
    fn os_mask_is_canonical() {
        assert!(
            super::sample_zk_mask()
                .is_ok_and(|v| v.to_be_bytes() < starkryoshka_field::MODULUS_BE_BYTES)
        );
    }
}

macro_rules! schedule {
    ($name:ident) => {
        #[doc = concat!("Build the generated ", stringify!($name), " schedule. Private expansion doubles the final table.")]
        #[must_use]
        pub const fn $name(mode: WrapMode, frontier: bool) -> WhirParams<'static> {
            use generated_params::$name as profile;
            const { assert!(profile::BATCH_SIZE == 2 && profile::CONSTRAINT_DEGREE == 3); }
            WhirParams {
                log_degree: profile::LOG_DEGREE,
                log_inv_rate: profile::LOG_INV_RATE,
                folding_factors: &profile::FOLDING_FACTORS,
                domain_shrink: &profile::DOMAIN_SHRINK,
                num_queries: &profile::NUM_QUERIES,
                grinding_bits_queries: &profile::GRINDING_BITS_QUERIES,
                num_ood_samples: &profile::NUM_OOD_SAMPLES,
                batch_size: 2,
                constraint_degree: 3,
                hash_size_bits: profile::HASH_SIZE_BITS,
                wrap_mode: mode,
                frontier_depth: if frontier { 9 } else { 0 },
                min_zk_blinding_dof: match mode {
                    WrapMode::NonZk => profile::MIN_BLINDING_DOF,
                    WrapMode::Zk => profile::EXPANDED_MIN_BLINDING_DOF,
                },
            }
        }
    };
}
schedule!(n14);
schedule!(n16);
schedule!(n18);
schedule!(n20);

/// Private witness-only WHIR schedule for packed GKR masks.
#[must_use]
pub const fn gkr_mask() -> WhirParams<'static> {
    use generated_params::mask as profile;
    const {
        assert!(profile::BATCH_SIZE == 1 && profile::CONSTRAINT_DEGREE == 3);
    }
    WhirParams {
        log_degree: profile::LOG_DEGREE,
        log_inv_rate: profile::LOG_INV_RATE,
        folding_factors: &profile::FOLDING_FACTORS,
        domain_shrink: &profile::DOMAIN_SHRINK,
        num_queries: &profile::NUM_QUERIES,
        grinding_bits_queries: &profile::GRINDING_BITS_QUERIES,
        num_ood_samples: &profile::NUM_OOD_SAMPLES,
        batch_size: 1,
        constraint_degree: 3,
        hash_size_bits: profile::HASH_SIZE_BITS,
        wrap_mode: WrapMode::Zk,
        frontier_depth: 0,
        min_zk_blinding_dof: profile::EXPANDED_MIN_BLINDING_DOF,
    }
}
