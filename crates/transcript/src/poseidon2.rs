//! Stage A permutation and field-native Fiat–Shamir duplex.
use crate::{
    TranscriptError,
    protocol::{Coins, Suite},
};
use starkryoshka_field::{Fp, poseidon2_keys::ROUND_KEYS};

/// Two full field elements, serialized as two canonical 24-byte words.
pub type Digest = [Fp; 2];
/// Width-eight Poseidon2 with four full rounds on each side.
pub struct Poseidon2;
/// Number of partial rounds after the security margin.
pub const PARTIAL: usize = 57;
/// Degree-five gates per permutation.
pub const SBOXES: usize = 64 + PARTIAL;

fn fifth(x: Fp) -> Fp {
    x.square().square() * x
}

trait Double: Copy + core::ops::Add<Output = Self> {
    fn double(self) -> Self {
        self + self
    }
}
impl<T: Copy + core::ops::Add<Output = T>> Double for T {}
fn external<T: Copy + core::ops::Add<Output = T>>(state: &mut [T; 8]) {
    for block in state.as_chunks_mut::<4>().0 {
        let [x, y, z, w] = *block;
        let xy = x + y;
        let zw = z + w;
        let lane1 = xy.double().double() + zw + y.double();
        let lane3 = zw.double().double() + xy + w.double();
        *block = [
            lane1 + xy + w.double(),
            lane1,
            lane3 + zw + y.double(),
            lane3,
        ];
    }
    for j in 0..4 {
        let sum = state[j] + state[j + 4];
        state[j] = state[j] + sum;
        state[j + 4] = state[j + 4] + sum;
    }
}

fn internal<T: Copy + core::ops::Add<Output = T>>(s: &mut [T; 8]) {
    let sum = s[1..].iter().fold(s[0], |x, &y| x + y);
    let [lane0, lane1, lane2, lane3, lane4, lane5, lane6, lane7] = *s;
    *s = [
        lane0 + sum,
        lane1.double() + sum,
        lane2.double() + lane2 + sum,
        lane3.double().double() + sum,
        lane4.double().double() + lane4 + sum,
        (lane5.double() + lane5).double() + sum,
        lane6.double().double().double() + sum,
        lane7.double().double().double().double() + sum,
    ];
}

impl Poseidon2 {
    /// Apply the initial diffusion and all 65 rounds in place.
    pub fn permute(s: &mut [Fp; 8]) {
        #[cfg(feature = "metrics")]
        PERMUTATIONS.set(PERMUTATIONS.get().wrapping_add(1));
        Self::rounds(s, |x, k| fifth(x + k));
    }
    /// Apply the same diffusion and round constants to native or circuit wires.
    /// The callback must compute the fifth power of the sum of its inputs.
    pub fn rounds<T: Copy + core::ops::Add<Output = T>>(
        s: &mut [T; 8],
        mut sbox: impl FnMut(T, Fp) -> T,
    ) {
        external(s);
        for (i, keys) in [&ROUND_KEYS[..32], &ROUND_KEYS[32 + PARTIAL..]]
            .into_iter()
            .enumerate()
        {
            if i == 1 {
                for &k in &ROUND_KEYS[32..32 + PARTIAL] {
                    s[0] = sbox(s[0], k);
                    internal(s);
                }
            }
            for row in keys.as_chunks::<8>().0 {
                for (x, &k) in s.iter_mut().zip(row) {
                    *x = sbox(*x, k);
                }
                external(s);
            }
        }
    }
}

/// Encode a full Stage A commitment.
#[must_use]
pub fn encode(root: Digest) -> [u8; 48] {
    let mut out = [0; 48];
    for (part, x) in out.as_chunks_mut::<24>().0.iter_mut().zip(root) {
        *part = x.to_be_bytes();
    }
    out
}
/// Reject a noncanonical word in either lane.
#[must_use]
pub fn decode(bytes: &[u8; 48]) -> Option<Digest> {
    let parts = bytes.as_chunks::<24>().0;
    Some([Fp::from_be_bytes(&parts[0])?, Fp::from_be_bytes(&parts[1])?])
}

#[cfg(feature = "metrics")]
std::thread_local! { static PERMUTATIONS: core::cell::Cell<u64> = const {core::cell::Cell::new(0)}; }

/// Thread-local count of permutations.
#[cfg(feature = "metrics")]
#[must_use]
pub fn permutations() -> u64 {
    PERMUTATIONS.get()
}
type Result<T> = core::result::Result<T, TranscriptError>;

/// Duplex state. Lanes six and seven are reserved for capacity.
#[derive(Clone)]
pub struct StageATranscript {
    state: [Fp; 8],
    cursor: usize,
}

fn packed(bytes: &[u8]) -> Fp {
    let mut word = [0; 16];
    word[..bytes.len()].copy_from_slice(bytes);
    Fp::from_u128(u128::from_be_bytes(word))
}

// For 1..=63 bits the threshold floor(p / 2^bits) is a multiple
// of 2^64. Compare the top two limbs, including across the limb boundary.
fn meets_work(x: Fp, bits: u32) -> bool {
    let [_, mid, hi] = x.to_canonical_limbs();
    let top = (u128::from(hi) << 64) | u128::from(mid);
    bits == 0 || top < (3u128 << (125 - bits))
}

impl StageATranscript {
    /// Start a new Stage A session with a protocol-specific domain.
    #[must_use]
    pub fn new(domain: u64) -> Self {
        let mut state = [Fp::ZERO; 8];
        state[6] = Fp::from_u64(0x5354_4147_4541_0001);
        state[7] = Fp::from_u64(domain);
        Self { state, cursor: 0 }
    }
    fn flush(&mut self) {
        Poseidon2::permute(&mut self.state);
        self.cursor = 0;
    }
    fn push(&mut self, x: Fp) {
        if self.cursor == 6 {
            self.flush();
        }
        self.state[self.cursor] += x;
        self.cursor += 1;
    }
    // All protocol labels are at most 15 bytes. Include their lengths, the
    // operation, message length and round in one injective 191-bit header.
    fn frame(&mut self, op: u8, label: &[u8], round: u32, len: usize) -> Result<()> {
        self.push(Self::header(op, label, round, len)?);
        Ok(())
    }
    /// Encode an injective framing word for the circuit and native transcript.
    /// # Errors
    /// Rejects a label or length that exceeds its slot.
    pub fn header(op: u8, label: &[u8], round: u32, len: usize) -> Result<Fp> {
        if label.len() > 15 {
            return Err(TranscriptError::FrameOverflow);
        }
        let mut word = [0; 24];
        word[0] = op;
        word[1..5].copy_from_slice(&round.to_be_bytes());
        word[5..9].copy_from_slice(&crate::size(len)?.to_be_bytes());
        word[9..9 + label.len()].copy_from_slice(label);
        word[0] |= u8::try_from(label.len()).map_err(|_| TranscriptError::FrameOverflow)?;
        Fp::from_be_bytes(&word).ok_or(TranscriptError::FrameOverflow)
    }
    fn squeeze(&mut self) {
        self.state[6] += Fp::from_u64(self.cursor as u64 + 1);
        self.flush();
    }
    fn trial(&self, nonce: u64, bits: u32) -> Option<Self> {
        let mut t = self.clone();
        t.push(Fp::from_u64(nonce));
        t.squeeze();
        meets_work(t.state[0], bits).then_some(t)
    }
    fn prepare(&self, round: u32, bits: u32) -> Result<Self> {
        if bits > 63 {
            return Err(TranscriptError::InvalidDifficulty);
        }
        let mut t = self.clone();
        t.frame(0x40, b"grind", round, bits as usize)?;
        if t.cursor == 6 {
            t.flush();
        }
        Ok(t)
    }
}

impl Suite for Poseidon2 {
    type Digest = Digest;
    type Channel = StageATranscript;
    fn session(mode: u8, base: Digest, kind: &[u8]) -> Result<StageATranscript> {
        let mut t = StageATranscript::new(1);
        t.absorb(kind, 0, &[mode])?;
        t.absorb_digest(b"context", 0, &base)?;
        Ok(t)
    }
}

impl Coins for StageATranscript {
    type Digest = Digest;
    fn state(&self) -> Digest {
        let mut t = self.clone();
        t.state[7] += Fp::ONE;
        t.squeeze();
        [t.state[0], t.state[1]]
    }
    fn absorb(&mut self, label: &[u8], round: u32, bytes: &[u8]) -> Result<()> {
        self.frame(0x10, label, round, bytes.len())?;
        for part in bytes.chunks(16) {
            self.push(packed(part));
        }
        Ok(())
    }
    fn absorb_fields(&mut self, label: &[u8], round: u32, values: &[Fp]) -> Result<()> {
        self.frame(0x20, label, round, values.len())?;
        for &x in values {
            self.push(x);
        }
        Ok(())
    }
    fn absorb_digest(&mut self, label: &[u8], round: u32, d: &Digest) -> Result<()> {
        self.absorb_fields(label, round, d)
    }
    fn challenge_fields(&mut self, label: &[u8], round: u32, out: &mut [Fp]) -> Result<()> {
        self.frame(0x30, label, round, out.len())?;
        for part in out.chunks_mut(6) {
            self.squeeze();
            part.copy_from_slice(&self.state[..part.len()]);
        }
        Ok(())
    }
    fn challenge_field_with_filter<F: Fn(Fp) -> bool>(
        &mut self,
        label: &[u8],
        round: u32,
        accept: F,
    ) -> Result<Fp> {
        for _ in 0..=u32::MAX {
            let mut out = [Fp::ZERO];
            self.challenge_fields(label, round, &mut out)?;
            if accept(out[0]) {
                return Ok(out[0]);
            }
        }
        Err(TranscriptError::CounterOverflow)
    }
    fn challenge_indices(
        &mut self,
        label: &[u8],
        round: u32,
        width: u32,
        out: &mut [u64],
    ) -> Result<()> {
        if width > 32 {
            return Err(TranscriptError::InvalidDomainSize);
        }
        self.frame(0x50, label, round, out.len())?;
        self.push(Fp::from_u64(width.into()));
        let count = 189 / width.max(1);
        for chunk in out.chunks_mut(count as usize) {
            let sample =
                self.challenge_field_with_filter(b"bits", round, |x| x != Fp::MINUS_ONE)?;
            let mut limbs = sample.to_canonical_limbs();
            for v in chunk {
                *v = limbs[0] & ((1 << width) - 1);
                if width > 0 {
                    for j in 0..2 {
                        limbs[j] = (limbs[j] >> width) | (limbs[j + 1] << (64 - width));
                    }
                    limbs[2] >>= width;
                }
            }
        }
        Ok(())
    }
    fn verify_grinding(&mut self, round: u32, bits: u32, nonce: u64) -> Result<()> {
        *self = self
            .prepare(round, bits)?
            .trial(nonce, bits)
            .ok_or(TranscriptError::InvalidNonce)?;
        Ok(())
    }
    #[cfg(feature = "prover")]
    fn grind(&mut self, round: u32, bits: u32) -> Result<u64> {
        use rayon::prelude::*;
        let t = self.prepare(round, bits)?;
        let mut lo = 0u64;
        loop {
            let hi = lo.saturating_add(262_143);
            if let Some((n, state)) = (lo..=hi)
                .into_par_iter()
                .find_map_any(|n| t.trial(n, bits).map(|s| (n, s)))
            {
                *self = state;
                return Ok(n);
            }
            lo = hi.checked_add(1).ok_or(TranscriptError::NonceExhausted)?;
        }
    }
}
#[cfg(test)]
mod tests {
    use super::*;
    use hex_literal::hex;
    #[test]
    fn grain_vector() {
        let mut v = core::array::from_fn(|i| Fp::from_u64(i as u64));
        Poseidon2::permute(&mut v);
        let expected = hex!(
            "327666d02b7cf10d4fc27d7cad687ff3164c7e17f57f0d66
        22e93a629a0f0522a3e103b343fea929b3dd30fb359f8bf9
        56550c42e770a24e0953472fb06eb955cfffd91118570822
        19c756405e3a77439661f2e55e0e39c003766bf6b26682ff
        5f8281542d532e13e6f529c3a73ad738a72ad7515d98d70f
        21749fac976bb65167d68582ee9b98f1145a9976d0310e54
        3b34c4b211128c49b189a555de5b5e9648ff03741e18be57
        4eade4fef668d61cf771587afed621ba13881b7781f3d2e4"
        );
        assert_eq!(v.map(|x| x.to_be_bytes()).as_flattened(), expected);
    }

    #[test]
    fn inverse_exponent() {
        let inverse = [
            0xcccc_cccc_cccc_cccd,
            0xcccc_cccc_cccc_cccc,
            0x4ccc_cccc_cccc_cccc,
        ];
        for x in [
            Fp::ZERO,
            Fp::ONE,
            Fp::MINUS_ONE,
            Fp::from_u64(42),
            ROUND_KEYS[0],
        ] {
            assert_eq!(fifth(x).pow_limbs(&inverse), x);
        }
    }

    #[test]
    fn work_boundary() {
        assert!(meets_work(Fp::MINUS_ONE, 0));
        let mut threshold = Fp::MINUS_ONE;
        let half = Fp::TWO.inv().unwrap_or_default();
        for bits in 1..=63 {
            threshold *= half;
            assert!(!meets_work(threshold, bits));
            assert!(meets_work(threshold - Fp::ONE, bits));
        }
    }

    #[test]
    fn framing() -> Result<()> {
        let mut t = StageATranscript::new(4);
        t.absorb_fields(b"message", 7, &[Fp::ONE; 6])?;
        let digest = t.state();
        for (domain, label, round, len) in [
            (3, b"message", 7, 6),
            (4, b"message", 8, 6),
            (4, b"messagE", 7, 6),
            (4, b"message", 7, 5),
        ] {
            let mut other = StageATranscript::new(domain);
            other.absorb_fields(label, round, &[Fp::ONE; 6][..len])?;
            assert_ne!(digest, other.state());
        }
        let mut indices = [0; 18];
        t.challenge_indices(b"query", 0, 24, &mut indices)?;
        assert!(indices.iter().all(|&i| i < 1 << 24));
        let state = t.state();
        assert_eq!(
            t.verify_grinding(0, 64, 0),
            Err(TranscriptError::InvalidDifficulty)
        );
        assert_eq!(state, t.state());
        assert_eq!(
            t.challenge_indices(b"query", 0, 33, &mut indices),
            Err(TranscriptError::InvalidDomainSize)
        );
        Ok(())
    }
}
