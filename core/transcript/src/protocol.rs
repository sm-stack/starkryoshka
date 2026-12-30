//! Shared protocol operations. The suite fixes both the channel and digest width.
use crate::{Digest, Hasher, Transcript, TranscriptError};
use starkryoshka_field::Ef;
type Result<T> = core::result::Result<T, TranscriptError>;

/// A protocol suite with a fixed transcript representation.
pub trait Suite: Sized {
    /// Stage A v2 batches independent coins and binds fixed gate tables by digest.
    const COMPACT: bool = false;
    /// Full commitment and context.
    type Digest: Copy + Default + Eq;
    /// Fiat–Shamir implementation.
    type Channel: Coins<Digest = Self::Digest>;
    /// Bind a mode, enclosing context and relation name.
    /// # Errors
    /// Returns a framing error for invalid inputs.
    fn session(mode: u8, base: Self::Digest, kind: &[u8]) -> Result<Self::Channel>;
    /// Bind verifier-fixed parameters too. Algebraic suites place them ahead
    /// of the context, which leaves a constant sponge prefix.
    /// # Errors
    /// Returns a framing error for invalid inputs.
    fn session_with(
        mode: u8,
        base: Self::Digest,
        kind: &[u8],
        params: &[u8],
    ) -> Result<Self::Channel> {
        let mut t = Self::session(mode, base, kind)?;
        t.absorb(b"shape", 0, params)?;
        Ok(t)
    }
}
impl<H: Hasher> Suite for H {
    type Digest = Digest;
    type Channel = Transcript<H>;
    fn session(mode: u8, base: Digest, kind: &[u8]) -> Result<Self::Channel> {
        let param = H::hash(
            crate::Domain::Init,
            &[b"starkryoshka/params/v2", &base, &[mode]],
        )?;
        Transcript::init_with_mode(0, 0, mode, param, [0; 32], kind)
    }
}

/// Operations on a protocol transcript.
pub trait Coins {
    /// Complete context.
    type Digest;
    /// Commit to the current prefix.
    fn state(&self) -> Self::Digest;
    /// Bind bytes.
    /// # Errors
    /// Rejects oversized frames.
    fn absorb(&mut self, label: &[u8], round: u32, bytes: &[u8]) -> Result<()>;
    /// Bind a commitment.
    /// # Errors
    /// Rejects oversized frames.
    fn absorb_digest(&mut self, label: &[u8], round: u32, d: &Self::Digest) -> Result<()>;
    /// Bind a field vector.
    /// # Errors
    /// Rejects oversized frames.
    fn absorb_fields(&mut self, label: &[u8], round: u32, values: &[Ef]) -> Result<()>;
    /// Bind a scalar.
    /// # Errors
    /// Rejects oversized frames.
    fn absorb_field(&mut self, label: &[u8], round: u32, value: Ef) -> Result<()> {
        self.absorb_fields(label, round, &[value])
    }
    /// Draw a scalar.
    /// # Errors
    /// Rejects framing or retry overflow.
    fn challenge_field(&mut self, label: &[u8], round: u32) -> Result<Ef> {
        self.challenge_field_with_filter(label, round, |_| true)
    }
    /// Draw a vector starting at a given round.
    /// # Errors
    /// Rejects framing or counter overflow.
    fn challenge_fields(&mut self, label: &[u8], round: u32, out: &mut [Ef]) -> Result<()>;
    /// Draw from an accepted subset.
    /// # Errors
    /// Rejects framing or retry overflow.
    fn challenge_field_with_filter<F: Fn(Ef) -> bool>(
        &mut self,
        label: &[u8],
        round: u32,
        accept: F,
    ) -> Result<Ef>;
    /// Draw indices with replacement.
    /// # Errors
    /// Rejects invalid widths or counter overflow.
    fn challenge_indices(
        &mut self,
        label: &[u8],
        round: u32,
        width: u32,
        out: &mut [u64],
    ) -> Result<()>;
    /// Bind a valid nonce.
    /// # Errors
    /// Rejects invalid work.
    fn verify_grinding(&mut self, round: u32, bits: u32, nonce: u64) -> Result<()>;
    /// Find and bind a nonce.
    /// # Errors
    /// Rejects invalid difficulty or nonce exhaustion.
    #[cfg(feature = "prover")]
    fn grind(&mut self, round: u32, bits: u32) -> Result<u64>;
}

impl<H: Hasher> Coins for Transcript<H> {
    type Digest = Digest;
    fn state(&self) -> Digest {
        self.state()
    }
    fn absorb(&mut self, l: &[u8], r: u32, b: &[u8]) -> Result<()> {
        self.absorb(l, r, b)
    }
    fn absorb_fields(&mut self, l: &[u8], r: u32, v: &[Ef]) -> Result<()> {
        self.absorb_fields(l, r, v)
    }
    fn absorb_digest(&mut self, l: &[u8], r: u32, d: &Digest) -> Result<()> {
        self.absorb_digest(l, r, d)
    }
    fn challenge_fields(&mut self, l: &[u8], r: u32, out: &mut [Ef]) -> Result<()> {
        for (i, x) in out.iter_mut().enumerate() {
            *x = self.challenge_field(
                l,
                r.checked_add(crate::size(i)?)
                    .ok_or(TranscriptError::CounterOverflow)?,
            )?;
        }
        Ok(())
    }
    fn challenge_field_with_filter<F: Fn(Ef) -> bool>(
        &mut self,
        l: &[u8],
        r: u32,
        f: F,
    ) -> Result<Ef> {
        self.challenge_field_with_filter(l, r, f)
    }
    fn challenge_indices(&mut self, l: &[u8], r: u32, w: u32, out: &mut [u64]) -> Result<()> {
        self.challenge_indices(l, r, w, out)
    }
    fn verify_grinding(&mut self, r: u32, b: u32, n: u64) -> Result<()> {
        self.verify_grinding(r, b, n)
    }
    #[cfg(feature = "prover")]
    fn grind(&mut self, r: u32, b: u32) -> Result<u64> {
        self.grind(r, b)
    }
}
