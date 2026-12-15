//! Conversion at the boundary between canonical integers and Montgomery residues.

use crate::arithmetic::{multiply, reduce, subtract};
use crate::{FIELD_BYTES, MODULUS_LIMBS, Proth191, R2};

// R³ mod p, used after the first REDC of a full 256-bit word.
const R3: [u64; 3] = [
    0xc71c_71c7_1c71_c70a,
    0x1c71_c71c_71c7_1c71,
    0x31c7_1c71_c71c_71c7,
];

impl Proth191 {
    /// Convert an unsigned 64-bit integer without loss.
    pub fn from_u64(v: u64) -> Self {
        Self(multiply([v, 0, 0], R2))
    }

    /// Convert an unsigned 128-bit integer without loss.
    pub fn from_u128(v: u128) -> Self {
        let bytes = v.to_le_bytes();
        let (words, _) = bytes.as_chunks::<8>();
        Self(multiply(
            [
                u64::from_le_bytes(words[0]),
                u64::from_le_bytes(words[1]),
                0,
            ],
            R2,
        ))
    }

    /// Decode least-significant-first limbs, rejecting all values at or above p.
    #[must_use]
    pub fn from_canonical_limbs(limbs: [u64; 3]) -> Option<Self> {
        let (_, below) = subtract(limbs, MODULUS_LIMBS);
        below.then(|| Self(multiply(limbs, R2)))
    }

    /// Return the least nonnegative representative in little-endian limbs.
    #[must_use]
    pub fn to_canonical_limbs(&self) -> [u64; 3] {
        let [a, b, c] = self.0;
        reduce([a, b, c, 0, 0, 0])
    }

    /// Encode the least nonnegative representative in exactly 24 big-endian bytes.
    #[must_use]
    pub fn to_be_bytes(&self) -> [u8; FIELD_BYTES] {
        let mut bytes = [0; FIELD_BYTES];
        for (chunk, limb) in bytes
            .as_chunks_mut::<8>()
            .0
            .iter_mut()
            .zip(self.to_canonical_limbs().into_iter().rev())
        {
            chunk.copy_from_slice(&limb.to_be_bytes());
        }
        bytes
    }

    /// Decode a canonical field element. Return `None` for any integer ≥ p.
    #[must_use]
    pub fn from_be_bytes(bytes: &[u8; FIELD_BYTES]) -> Option<Self> {
        let (words, _) = bytes.as_chunks::<8>();
        Self::from_canonical_limbs(core::array::from_fn(|i| u64::from_be_bytes(words[2 - i])))
    }

    /// Sample from the first 24 bytes of the digest after clearing bit 191.
    /// On `None` the transcript must advance its retry counter and draw again.
    #[must_use]
    pub fn from_transcript_sample(digest: &[u8; 32]) -> Option<Self> {
        let mut candidate = [0; FIELD_BYTES];
        candidate.copy_from_slice(&digest[..FIELD_BYTES]);
        candidate[0] &= 0x7f;
        Self::from_be_bytes(&candidate)
    }

    /// Reduce a full EVM word as `mod(x, P)`. Use
    /// [`Self::from_transcript_sample`] for unbiased challenges.
    pub fn from_be_bytes_mod_order(bytes: &[u8; 32]) -> Self {
        let (words, _) = bytes.as_chunks::<8>();
        let [a, b, c, d] = core::array::from_fn(|i| u64::from_be_bytes(words[3 - i]));
        // x < 2^256 < pR. REDC(x) = x/R, then REDC((x/R) R³) = xR.
        Self(multiply(reduce([a, b, c, d, 0, 0]), R3))
    }
}

impl From<u64> for Proth191 {
    fn from(value: u64) -> Self {
        Self::from_u64(value)
    }
}
impl From<u128> for Proth191 {
    fn from(value: u128) -> Self {
        Self::from_u128(value)
    }
}
