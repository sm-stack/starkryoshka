use super::{BASE_BYTES, EXT_BYTES, Ef, Fp, MODULUS};

mod sealed {
    pub trait Sealed {}
    impl Sealed for super::Fp {}
    impl Sealed for super::Ef {}
}

/// Canonical wire encoding and coefficient access.
pub trait Element: Copy + sealed::Sealed {
    /// Number of base coefficients.
    const DEGREE: usize;
    /// Coefficients in wire order.
    fn coefficients(&self) -> &[Fp];
}
impl Element for Fp {
    const DEGREE: usize = 1;
    fn coefficients(&self) -> &[Fp] {
        core::slice::from_ref(self)
    }
}
impl Element for Ef {
    const DEGREE: usize = 3;
    fn coefficients(&self) -> &[Fp] {
        &self.0
    }
}
impl Fp {
    /// Canonical big-endian encoding.
    #[must_use]
    pub const fn to_be_bytes(self) -> [u8; BASE_BYTES] {
        self.0.to_be_bytes()
    }
    /// Reject noncanonical encodings.
    #[must_use]
    pub fn from_be_bytes(bytes: &[u8; BASE_BYTES]) -> Option<Self> {
        let x = u64::from_be_bytes(*bytes);
        (x < MODULUS).then_some(Self(x))
    }
}
impl Ef {
    /// Encode c0, c1, c2 in order.
    #[must_use]
    pub fn to_be_bytes(self) -> [u8; EXT_BYTES] {
        let mut bytes = [0; EXT_BYTES];
        for (dst, x) in bytes.as_chunks_mut::<8>().0.iter_mut().zip(self.0) {
            *dst = x.to_be_bytes();
        }
        bytes
    }
    /// Reject any noncanonical coefficient.
    #[must_use]
    pub fn from_be_bytes(bytes: &[u8; EXT_BYTES]) -> Option<Self> {
        let mut out = Self::ZERO;
        for (x, src) in out.0.iter_mut().zip(bytes.as_chunks::<8>().0) {
            *x = Fp::from_be_bytes(src)?;
        }
        Some(out)
    }
    /// Rejection sample from the first 24 digest bytes.
    #[must_use]
    pub fn from_transcript_sample(bytes: &[u8; 32]) -> Option<Self> {
        Self::from_be_bytes(bytes.first_chunk()?)
    }
}
