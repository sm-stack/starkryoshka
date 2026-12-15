use starkryoshka_transcript::{Digest, Domain, Hasher, Transcript, TranscriptError};
/// Verifier-selected wrapper privacy policy.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
#[repr(u8)]
pub enum WrapMode {
    /// Public validity or an already hiding inner proof.
    NonZk = 0,
    /// Private inner proof. Requires a separately certified masking construction.
    Zk = 1,
}

impl WrapMode {
    /// Domain-separate a pinned circuit and schedule digest by privacy policy.
    ///
    /// # Errors
    /// Returns the hash suite's framing error.
    pub fn param_digest<H: Hasher>(self, base: Digest) -> Result<Digest, TranscriptError> {
        H::hash(
            Domain::Init,
            &[b"starkryoshka/params/v1", &base, &[self as u8]],
        )
    }

    /// Bind the mode both directly and through the parameter digest.
    /// This primitive does not authorize a circuit for private proving.
    ///
    /// # Errors
    /// Returns a framing error on oversized input.
    pub fn init<H: Hasher>(
        self,
        stage: u8,
        suite: u8,
        base: Digest,
        setup: Digest,
        statement: &[u8],
    ) -> Result<Transcript<H>, TranscriptError> {
        Transcript::init_with_mode(
            stage,
            suite,
            self as u8,
            self.param_digest::<H>(base)?,
            setup,
            statement,
        )
    }
}

/// Mask sizing error, independent of the separate joint-rank certificate.
#[derive(Debug, Clone, Copy, Eq, PartialEq)]
pub enum BlindingError {
    /// No exposure analysis was provided.
    MissingExposure,
    /// The proposed independent mask dimension is too small.
    InsufficientDof,
    /// Operating system entropy was unavailable.
    #[cfg(feature = "prover")]
    EntropyUnavailable,
}

impl core::fmt::Display for BlindingError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str(match self {
            Self::MissingExposure => "missing linear exposure bound",
            Self::InsufficientDof => "insufficient independent mask dimensions",
            #[cfg(feature = "prover")]
            Self::EntropyUnavailable => "operating system entropy unavailable",
        })
    }
}

impl core::error::Error for BlindingError {}

/// Check the conservative linear exposure gate for a private wrapper.
///
/// # Errors
/// Rejects a missing analysis or any budget below the calculated minimum.
pub const fn validate_zk_dof(
    blinding_dof: u32,
    exposed_linear_evals: u32,
) -> Result<(), BlindingError> {
    if exposed_linear_evals == 0 {
        Err(BlindingError::MissingExposure)
    } else if blinding_dof < exposed_linear_evals {
        Err(BlindingError::InsufficientDof)
    } else {
        Ok(())
    }
}

/// Independent WHIR masking dimensions, including the PCS sumcheck.
/// The enclosing PIOP needs its own masks. Sizing alone cannot establish hiding.
#[derive(Debug, Clone, Copy, Eq, PartialEq)]
pub struct ZkBlindingBudget {
    blinding_dof: u32,
    exposed_linear_evals: u32,
}

impl ZkBlindingBudget {
    /// Use the trusted schedule's generated minimum as `exposed_linear_evals`.
    ///
    /// # Errors
    /// Fails if [`validate_zk_dof`] rejects the budget.
    pub const fn new(blinding_dof: u32, exposed_linear_evals: u32) -> Result<Self, BlindingError> {
        match validate_zk_dof(blinding_dof, exposed_linear_evals) {
            Ok(()) => Ok(Self {
                blinding_dof,
                exposed_linear_evals,
            }),
            Err(error) => Err(error),
        }
    }

    /// Available independent mask dimensions.
    #[must_use]
    pub const fn blinding_dof(self) -> u32 {
        self.blinding_dof
    }

    /// Upper bound on linear responses charged to the witness.
    #[must_use]
    pub const fn exposed_linear_evals(self) -> u32 {
        self.exposed_linear_evals
    }
}

/// Sample one independent uniform field mask directly from the OS.
/// Neither a seed nor a caller-supplied generator is accepted.
///
/// # Errors
/// Returns [`BlindingError::EntropyUnavailable`] on OS failure. Abort proving.
#[cfg(feature = "prover")]
pub fn sample_zk_mask() -> Result<starkryoshka_field::Fp, BlindingError> {
    loop {
        let mut bytes = [0; 24];
        getrandom::fill(&mut bytes).map_err(|_| BlindingError::EntropyUnavailable)?;
        bytes[0] &= 0x7f;
        if let Some(x) = starkryoshka_field::Fp::from_be_bytes(&bytes) {
            return Ok(x);
        }
    }
}
