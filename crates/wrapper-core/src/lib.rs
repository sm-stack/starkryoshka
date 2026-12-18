//! Shared statement and protocol boundaries for the STARK wrapper.
#![cfg_attr(not(feature = "std"), no_std)]

/// Verified production WHIR schedules.
pub mod generated_params;
pub mod mini;
pub mod stage_a;
pub mod stage_b;

pub use starkryoshka_adapter_common::{PublicInputs, ZkVmId};
pub use starkryoshka_transcript::{Digest, Hasher, Transcript};
pub use starkryoshka_whir::WhirVerifier;

#[cfg(feature = "prover")]
pub use starkryoshka_whir::sample_zk_mask;
pub use starkryoshka_whir::{
    BlindingError, WhirParams, WrapMode, ZkBlindingBudget, validate_zk_dof,
};

/// Verifier-pinned representation of the fixed circuit data.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum SetupMode {
    /// Compute fixed evaluations from the circuit description.
    DirectEval = 0,
    /// Authenticate fixed evaluations against a separate setup tree.
    CommittedTree = 1,
}

impl SetupMode {
    /// Select the initial tree count and disable pruning for direct evaluation.
    #[must_use]
    pub const fn schedule(self, mut params: WhirParams<'_>) -> WhirParams<'_> {
        params.batch_size = 1 + self as u8;
        if matches!(self, Self::DirectEval) {
            params.frontier_depth = 0;
        }
        params
    }

    /// Bind the wrapper circuit digest to both verifier policies before GKR.
    ///
    /// # Errors
    /// Propagates hash framing failures.
    pub fn param_digest<H: Hasher>(
        self,
        mode: WrapMode,
        base: Digest,
    ) -> Result<Digest, starkryoshka_transcript::TranscriptError> {
        H::hash(
            starkryoshka_transcript::Domain::Init,
            &[
                b"starkryoshka/params/v2",
                &base,
                &[mode as u8],
                &[self as u8],
            ],
        )
    }
}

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
        use super::SetupMode::{CommittedTree, DirectEval};
        let base = [3; 32];
        assert!(matches!(
            super::Transcript::<K>::init_with_mode(0, 0, 2, base, [0; 32], b"s"),
            Err(TranscriptError::InvalidMode)
        ));
        for mode in [WrapMode::NonZk, WrapMode::Zk] {
            let p = super::n16(mode, true);
            let direct = DirectEval.schedule(p);
            assert_eq!((direct.batch_size, direct.frontier_depth), (1, 0));
            assert_eq!(direct.validate(), Ok(()));
            assert_eq!(CommittedTree.schedule(p).batch_size, 2);
            assert_ne!(
                DirectEval.param_digest::<K>(mode, base)?,
                CommittedTree.param_digest::<K>(mode, base)?
            );
        }
        assert_ne!(
            DirectEval.param_digest::<K>(WrapMode::Zk, base)?,
            DirectEval.param_digest::<K>(WrapMode::NonZk, base)?
        );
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
