//! Shared hash interface for Fiat–Shamir, Merkle trees and WHIR.
#![cfg_attr(not(feature = "std"), no_std)]

#[cfg(feature = "prover")]
pub mod grinding;
mod keccak_fast;
#[cfg(feature = "prover")]
mod pool;
#[cfg(feature = "prover")]
pub use pool::{PHASE_REPORTER, Phase, phase, prover_pool, prover_threads};
pub mod poseidon2;
pub mod protocol;
use core::marker::PhantomData;
use starkryoshka_field::{BASE_BYTES, Ef, Element};
use tiny_keccak::{Hasher as _, Keccak};

/// Full commitment or transcript digest.
pub type Digest = [u8; 32];

/// Single-byte domain separators in the Phase 0 wire format.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
#[repr(u8)]
pub enum Domain {
    /// Protocol version, parameters and public statement.
    Init = 0x01,
    /// Prover message absorbed into the transcript.
    Absorb = 0x02,
    /// Verifier randomness derived from the transcript.
    Challenge = 0x03,
    /// Ordered Merkle leaf payload.
    Leaf = 0x04,
    /// Ordered pair of child digests.
    Node = 0x05,
    /// Proof-of-work nonce check.
    Grind = 0x06,
}

/// A wire limit, sampling limit or proof-of-work check failed.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum TranscriptError {
    /// Unsupported wrapper privacy mode.
    InvalidMode,
    /// A part count or byte length exceeds the u32 framing limit.
    FrameOverflow,
    /// The requested indices do not fit in u64.
    InvalidDomainSize,
    /// A draw count or retry counter would overflow u32.
    CounterOverflow,
    /// A digest contains only 256 bits.
    InvalidDifficulty,
    /// The nonce does not meet the required difficulty.
    InvalidNonce,
    /// The prover tried every u64 nonce.
    #[cfg(feature = "prover")]
    NonceExhausted,
    /// The host could not start the bounded prover workers.
    #[cfg(feature = "prover")]
    WorkerPool,
}

impl core::fmt::Display for TranscriptError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str(match self {
            Self::InvalidMode => "unknown wrap mode",
            Self::FrameOverflow => "frame count or length exceeds u32",
            Self::InvalidDomainSize => "query width exceeds 64 bits",
            Self::CounterOverflow => "draw or retry counter overflow",
            Self::InvalidDifficulty => "grinding difficulty exceeds 256 bits",
            Self::InvalidNonce => "nonce fails the grinding check",
            #[cfg(feature = "prover")]
            Self::NonceExhausted => "no valid u64 nonce",
            #[cfg(feature = "prover")]
            Self::WorkerPool => "failed to start prover workers",
        })
    }
}

impl core::error::Error for TranscriptError {}

/// A streaming hash suite. Default constructs a fresh, empty hash.
/// Splitting a byte string across updates must leave the digest unchanged.
pub trait Hasher: Default {
    /// Whether indexed leaf and parent frames use Ethereum Keccak-256.
    #[cfg(feature = "prover")]
    const KECCAK: bool = false;

    /// Append raw bytes, without padding or framing this chunk.
    fn update(&mut self, bytes: &[u8]);
    /// Finish the stream and return the full digest.
    fn finalize(self) -> Digest;

    /// Hash the domain and the ordered, length-framed parts.
    ///
    /// # Errors
    /// Returns a framing error if the part count or a length exceeds u32.
    fn hash(domain: Domain, parts: &[&[u8]]) -> Result<Digest, TranscriptError> {
        Ok(frame::<Self>(domain, parts, None)?.finalize())
    }

    /// Append a canonical field vector as the final length-framed part.
    /// # Errors
    /// Returns an error on frame length overflow.
    fn hash_fields<T: Element>(
        domain: Domain,
        parts: &[&[u8]],
        values: &[T],
    ) -> Result<Digest, TranscriptError> {
        let len = size(
            values
                .len()
                .checked_mul(T::DEGREE * BASE_BYTES)
                .ok_or(TranscriptError::FrameOverflow)?,
        )?;
        let mut h = frame::<Self>(domain, parts, Some(len))?;
        for value in values {
            for x in value.coefficients() {
                h.update(&x.to_be_bytes());
            }
        }
        Ok(h.finalize())
    }
    /// Hash four Merkle internal nodes (`Domain::Node`) simultaneously.
    ///
    /// # Errors
    /// Returns an error on frame length overflow.
    fn hash_nodes_x4(
        tree_id: u8,
        parent_depth: u32,
        pairs: [(&Digest, &Digest); 4],
    ) -> Result<[Digest; 4], TranscriptError> {
        let depth = parent_depth.to_be_bytes();
        Ok([
            Self::hash(Domain::Node, &[&[tree_id], &depth, pairs[0].0, pairs[0].1])?,
            Self::hash(Domain::Node, &[&[tree_id], &depth, pairs[1].0, pairs[1].1])?,
            Self::hash(Domain::Node, &[&[tree_id], &depth, pairs[2].0, pairs[2].1])?,
            Self::hash(Domain::Node, &[&[tree_id], &depth, pairs[3].0, pairs[3].1])?,
        ])
    }

    /// Hash four equal-length Merkle field leaves (`Domain::Leaf`) simultaneously.
    ///
    /// # Errors
    /// Returns an error on frame length overflow.
    fn hash_field_leaves_x4<T: Element>(
        tree_id: u8,
        indices: [u64; 4],
        values: [&[T]; 4],
    ) -> Result<[Digest; 4], TranscriptError> {
        Ok([
            Self::hash_fields(
                Domain::Leaf,
                &[&[tree_id], &indices[0].to_be_bytes()],
                values[0],
            )?,
            Self::hash_fields(
                Domain::Leaf,
                &[&[tree_id], &indices[1].to_be_bytes()],
                values[1],
            )?,
            Self::hash_fields(
                Domain::Leaf,
                &[&[tree_id], &indices[2].to_be_bytes()],
                values[2],
            )?,
            Self::hash_fields(
                Domain::Leaf,
                &[&[tree_id], &indices[3].to_be_bytes()],
                values[3],
            )?,
        ])
    }

    /// Search for the smallest valid proof-of-work nonce from `first` on.
    ///
    /// # Errors
    /// Rejects difficulty above 256 or exhaustion of the nonce space.
    #[cfg(feature = "prover")]
    fn grind_nonce(
        state: &Digest,
        round: u32,
        pow_bits: u32,
        first: u64,
    ) -> Result<(u64, Digest), TranscriptError> {
        if pow_bits > 256 {
            return Err(TranscriptError::InvalidDifficulty);
        }
        let round_bytes = round.to_be_bytes();
        for nonce in first..=u64::MAX {
            let digest = Self::hash(Domain::Grind, &[state, &round_bytes, &nonce.to_be_bytes()])?;
            let mut leading = 0;
            for byte in digest {
                leading += byte.leading_zeros();
                if byte != 0 {
                    break;
                }
            }
            if leading >= pow_bits {
                return Ok((nonce, digest));
            }
        }
        Err(TranscriptError::NonceExhausted)
    }
}

/// Ethereum Keccak-256 with the original Keccak padding.
pub struct Keccak256Hasher(Keccak);

impl Default for Keccak256Hasher {
    fn default() -> Self {
        Self(Keccak::v256())
    }
}

impl Hasher for Keccak256Hasher {
    #[cfg(feature = "prover")]
    const KECCAK: bool = true;

    fn update(&mut self, bytes: &[u8]) {
        self.0.update(bytes);
    }

    fn finalize(self) -> Digest {
        let mut digest = [0; 32];
        self.0.finalize(&mut digest);
        digest
    }

    fn hash_nodes_x4(
        tree_id: u8,
        parent_depth: u32,
        pairs: [(&Digest, &Digest); 4],
    ) -> Result<[Digest; 4], TranscriptError> {
        Ok(keccak_fast::hash_nodes_x4(tree_id, parent_depth, pairs))
    }

    fn hash_field_leaves_x4<T: Element>(
        tree_id: u8,
        indices: [u64; 4],
        values: [&[T]; 4],
    ) -> Result<[Digest; 4], TranscriptError> {
        keccak_fast::hash_field_leaves_x4(tree_id, indices, values)
    }

    #[cfg(feature = "prover")]
    fn grind_nonce(
        state: &Digest,
        round: u32,
        pow_bits: u32,
        first: u64,
    ) -> Result<(u64, Digest), TranscriptError> {
        keccak_fast::grind_keccak(state, round, pow_bits, first)
    }
}

fn size(n: usize) -> Result<u32, TranscriptError> {
    n.try_into().map_err(|_| TranscriptError::FrameOverflow)
}

// A final part of known length can be streamed without a contiguous buffer.
fn frame<H: Hasher>(
    domain: Domain,
    parts: &[&[u8]],
    tail_len: Option<u32>,
) -> Result<H, TranscriptError> {
    let count = size(parts.len())?
        .checked_add(u32::from(tail_len.is_some()))
        .ok_or(TranscriptError::FrameOverflow)?;
    for part in parts {
        size(part.len())?;
    }
    let mut h = H::default();
    h.update(&[domain as u8]);
    h.update(&count.to_be_bytes());
    for part in parts {
        h.update(&size(part.len())?.to_be_bytes());
        h.update(part);
    }
    if let Some(len) = tail_len {
        h.update(&len.to_be_bytes());
    }
    Ok(h)
}

/// A Fiat–Shamir state bound to one hash suite and public statement.
pub struct Transcript<H: Hasher> {
    state: Digest,
    suite: PhantomData<H>,
}

impl<H: Hasher> Transcript<H> {
    /// Bind the protocol version, suite, schedule, setup and public statement.
    ///
    /// # Errors
    /// Returns a framing error for an oversized statement.
    pub fn init(
        stage_id: u8,
        suite_id: u8,
        param_digest: Digest,
        setup_root: Digest,
        statement: &[u8],
    ) -> Result<Self, TranscriptError> {
        let state = H::hash(
            Domain::Init,
            &[
                b"starkryoshka/v2",
                &[stage_id],
                &[suite_id],
                &param_digest,
                &setup_root,
                statement,
            ],
        )?;
        Ok(Self {
            state,
            suite: PhantomData,
        })
    }

    /// Initialize the seven-part wrapper frame with a mode-bound parameter digest.
    /// The six-part [`Self::init`] is the original primitive vector format.
    ///
    /// # Errors
    /// Rejects unsupported modes or oversized statements.
    pub fn init_with_mode(
        stage_id: u8,
        suite_id: u8,
        mode: u8,
        param_digest: Digest,
        setup_root: Digest,
        statement: &[u8],
    ) -> Result<Self, TranscriptError> {
        if mode > 1 {
            return Err(TranscriptError::InvalidMode);
        }
        let state = H::hash(
            Domain::Init,
            &[
                b"starkryoshka/v2",
                &[stage_id],
                &[suite_id],
                &[mode],
                &param_digest,
                &setup_root,
                statement,
            ],
        )?;
        Ok(Self {
            state,
            suite: PhantomData,
        })
    }

    /// Full digest of the most recent accepted transition.
    #[must_use]
    pub const fn state(&self) -> Digest {
        self.state
    }

    /// Append a single labeled message.
    ///
    /// # Errors
    /// Returns a framing error for an oversized label or message.
    pub fn absorb(
        &mut self,
        label: &[u8],
        round: u32,
        message: &[u8],
    ) -> Result<(), TranscriptError> {
        self.state = H::hash(
            Domain::Absorb,
            &[&self.state, label, &round.to_be_bytes(), message],
        )?;
        Ok(())
    }

    /// Append one canonical field encoding.
    ///
    /// # Errors
    /// Returns a framing error for an oversized label.
    pub fn absorb_field<T: Element>(
        &mut self,
        label: &[u8],
        round: u32,
        value: T,
    ) -> Result<(), TranscriptError> {
        self.absorb_fields(label, round, &[value])
    }

    /// Append concatenated canonical field encodings as one message.
    ///
    /// # Errors
    /// Returns a framing error for an oversized label or encoded message.
    pub fn absorb_fields<T: Element>(
        &mut self,
        label: &[u8],
        round: u32,
        values: &[T],
    ) -> Result<(), TranscriptError> {
        self.state = H::hash_fields(
            Domain::Absorb,
            &[&self.state, label, &round.to_be_bytes()],
            values,
        )?;
        Ok(())
    }

    /// Append one full digest.
    ///
    /// # Errors
    /// Returns a framing error for an oversized label.
    pub fn absorb_digest(
        &mut self,
        label: &[u8],
        round: u32,
        digest: &Digest,
    ) -> Result<(), TranscriptError> {
        self.absorb(label, round, digest)
    }

    fn draw(
        &self,
        label: &[u8],
        round: u32,
        draw: u32,
        retry: u32,
    ) -> Result<Digest, TranscriptError> {
        H::hash(
            Domain::Challenge,
            &[
                &self.state,
                label,
                &round.to_be_bytes(),
                &draw.to_be_bytes(),
                &retry.to_be_bytes(),
            ],
        )
    }

    /// Draw a full digest and advance the state.
    ///
    /// # Errors
    /// Returns a framing error for an oversized label.
    pub fn challenge_bytes(&mut self, label: &[u8], round: u32) -> Result<Digest, TranscriptError> {
        self.state = self.draw(label, round, 0, 0)?;
        Ok(self.state)
    }

    /// Draw an unbiased field element by rejection sampling.
    ///
    /// # Errors
    /// Fails on label or retry overflow.
    pub fn challenge_field(&mut self, label: &[u8], round: u32) -> Result<Ef, TranscriptError> {
        self.challenge_field_with_filter(label, round, |_| true)
    }

    /// Draw from the subset accepted by a deterministic protocol predicate.
    /// Rejections change only the retry counter. The predicate must admit
    /// enough values for rejection sampling to terminate efficiently.
    ///
    /// # Errors
    /// Fails on label or retry overflow.
    pub fn challenge_field_with_filter<F: Fn(Ef) -> bool>(
        &mut self,
        label: &[u8],
        round: u32,
        accept: F,
    ) -> Result<Ef, TranscriptError> {
        let mut retry = 0_u32;
        loop {
            let digest = self.draw(label, round, 0, retry)?;
            if let Some(x) = Ef::from_transcript_sample(&digest).filter(|&x| accept(x)) {
                self.state = digest;
                return Ok(x);
            }
            retry = retry
                .checked_add(1)
                .ok_or(TranscriptError::CounterOverflow)?;
        }
    }

    /// Draw with replacement, taking the high bits of each successive digest.
    /// Each output advances the state, even for a singleton domain.
    ///
    /// # Errors
    /// Rejects widths above 64, counts above u32 and oversized labels.
    pub fn challenge_indices(
        &mut self,
        label: &[u8],
        round: u32,
        log_domain_size: u32,
        out: &mut [u64],
    ) -> Result<(), TranscriptError> {
        if log_domain_size > 64 {
            return Err(TranscriptError::InvalidDomainSize);
        }
        size(label.len())?;
        let count = u32::try_from(out.len()).map_err(|_| TranscriptError::CounterOverflow)?;
        for (draw, index) in (0..count).zip(out) {
            self.state = self.draw(label, round, draw, 0)?;
            let mut high = [0; 8];
            high.copy_from_slice(&self.state[..8]);
            *index = u64::from_be_bytes(high).unbounded_shr(64 - log_domain_size);
        }
        Ok(())
    }

    /// Check the leading zero bits and bind the accepted nonce before queries.
    ///
    /// # Errors
    /// Rejects difficulty above 256 or an invalid nonce without advancing.
    pub fn verify_grinding(
        &mut self,
        round: u32,
        pow_bits: u32,
        nonce: u64,
    ) -> Result<(), TranscriptError> {
        if pow_bits > 256 {
            return Err(TranscriptError::InvalidDifficulty);
        }
        let digest = H::hash(
            Domain::Grind,
            &[&self.state, &round.to_be_bytes(), &nonce.to_be_bytes()],
        )?;
        let mut leading = 0;
        for byte in digest {
            leading += byte.leading_zeros();
            if byte != 0 {
                break;
            }
        }
        if leading < pow_bits {
            return Err(TranscriptError::InvalidNonce);
        }
        self.state = digest;
        Ok(())
    }

    /// Search in ascending nonce order and advance exactly as the verifier does.
    ///
    /// # Errors
    /// Rejects difficulty above 256 or exhaustion of the nonce space.
    #[cfg(feature = "prover")]
    pub fn grind(&mut self, round: u32, pow_bits: u32) -> Result<u64, TranscriptError> {
        self.grind_from(round, pow_bits, 0)
    }

    /// [`Self::grind`] from the nonce `first` on, for a prover that wants
    /// another valid nonce.
    ///
    /// # Errors
    /// Rejects difficulty above 256 or exhaustion of the nonce space.
    #[cfg(feature = "prover")]
    pub fn grind_from(
        &mut self,
        round: u32,
        pow_bits: u32,
        first: u64,
    ) -> Result<u64, TranscriptError> {
        let (nonce, digest) = H::grind_nonce(&self.state, round, pow_bits, first)?;
        self.state = digest;
        Ok(nonce)
    }

    /// A copy of the state, to try several continuations.
    #[cfg(feature = "prover")]
    #[must_use]
    pub const fn fork(&self) -> Self {
        Self {
            state: self.state,
            suite: PhantomData,
        }
    }
}

#[cfg(test)]
mod tests;
