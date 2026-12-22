//! Stage A permutation and field-native Fiat–Shamir duplex.
use crate::{
    TranscriptError,
    protocol::{Coins, Suite},
};
use starkryoshka_field::{
    Ef, Fp, MODULUS,
    poseidon2_keys::{DIAG_12, DIAG_16, KEYS_12, KEYS_16},
};

/// Four canonical base elements.
pub type Digest = [Fp; 4];
/// Goldilocks Poseidon2.
pub struct Poseidon2;
/// Number of partial rounds.
pub const PARTIAL: usize = 22;
/// Seventh powers per width-16 permutation.
pub const SBOXES: usize = 128 + PARTIAL;
/// Number of rate lanes.
pub const RATE: usize = 12;

fn external<T: Copy + core::ops::Add<Output = T>, const N: usize>(state: &mut [T; N]) {
    for block in state.as_chunks_mut::<4>().0 {
        let [a, b, c, d] = *block;
        let ab = a + b;
        let cd = c + d;
        let sum = ab + cd;
        *block = [sum + b + ab, sum + b + c + c, sum + d + cd, sum + d + a + a];
    }
    for j in 0..4 {
        let sum = state[j + 4..]
            .iter()
            .step_by(4)
            .fold(state[j], |x, &y| x + y);
        for x in state[j..].iter_mut().step_by(4) {
            *x = *x + sum;
        }
    }
}
fn rounds<T: Copy + core::ops::Add<Output = T> + core::ops::Mul<Fp, Output = T>, const N: usize>(
    s: &mut [T; N],
    keys: &[Fp],
    diag: &[Fp; N],
    mut sbox: impl FnMut(T, Fp) -> T,
) {
    external(s);
    for (i, &key) in keys.iter().enumerate() {
        if (4 * N..4 * N + PARTIAL).contains(&i) {
            s[0] = sbox(s[0], key);
            let sum = s[1..].iter().fold(s[0], |x, &y| x + y);
            for (x, &d) in s.iter_mut().zip(diag) {
                *x = sum + *x * d;
            }
        } else {
            let j = if i < 4 * N { i } else { i - PARTIAL } % N;
            s[j] = sbox(s[j], key);
            if j == N - 1 {
                external(s);
            }
        }
    }
}
fn seventh(x: Fp, k: Fp) -> Fp {
    let a = x + k;
    let b = a.square();
    b.square() * b * a
}
impl Poseidon2 {
    /// Stage A permutation.
    pub fn permute(s: &mut [Fp; 16]) {
        #[cfg(feature = "metrics")]
        PERMUTATIONS.set(PERMUTATIONS.get().wrapping_add(1));
        Self::rounds(s, seventh);
    }
    /// Application permutation with eight rate lanes.
    pub fn permute12(s: &mut [Fp; 12]) {
        rounds(s, &KEYS_12, &DIAG_12, seventh);
    }
    /// Apply linear layers to circuit wires, delegating (x+k)^7 to the caller.
    pub fn rounds<T: Copy + core::ops::Add<Output = T> + core::ops::Mul<Fp, Output = T>>(
        s: &mut [T; 16],
        sbox: impl FnMut(T, Fp) -> T,
    ) {
        rounds(s, &KEYS_16, &DIAG_16, sbox);
    }
}

/// Encode a full Stage A commitment.
#[must_use]
pub fn encode(root: Digest) -> [u8; 32] {
    let mut out = [0; 32];
    for (part, x) in out.as_chunks_mut::<8>().0.iter_mut().zip(root) {
        *part = x.to_be_bytes();
    }
    out
}
/// Reject a noncanonical word in any lane.
#[must_use]
pub fn decode(bytes: &[u8; 32]) -> Option<Digest> {
    let parts = bytes.as_chunks::<8>().0;
    let mut d = [Fp::ZERO; 4];
    for (x, p) in d.iter_mut().zip(parts) {
        *x = Fp::from_be_bytes(p)?;
    }
    Some(d)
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

/// Duplex state. Lanes 12 through 15 are reserved for capacity.
#[derive(Clone)]
pub struct StageATranscript {
    state: [Fp; 16],
    cursor: usize,
}

fn packed(bytes: &[u8]) -> Fp {
    let mut word = [0; 8];
    word[1..=bytes.len()].copy_from_slice(bytes);
    Fp::from_u64(u64::from_be_bytes(word))
}

fn meets_work(x: Fp, bits: u32) -> bool {
    x.as_u64() < (MODULUS >> bits)
}

impl StageATranscript {
    /// Start a new Stage A session with a protocol-specific domain.
    #[must_use]
    pub fn new(domain: u64) -> Self {
        let mut state = [Fp::ZERO; 16];
        state[12] = Fp::from_u64(0x5354_4147_4541_0002);
        state[13] = Fp::from_u64(domain >> 32);
        state[14] = Fp::from_u64(domain & 0xffff_ffff);
        Self { state, cursor: 0 }
    }
    /// Bind an explicit vector of base elements.
    /// # Errors
    /// Rejects oversized frames.
    pub fn absorb_base_fields(&mut self, label: &[u8], round: u32, values: &[Fp]) -> Result<()> {
        self.frame(0x22, label, round, values.len())?;
        for &x in values {
            self.push(x);
        }
        Ok(())
    }
    fn flush(&mut self) {
        Poseidon2::permute(&mut self.state);
        self.cursor = 0;
    }
    fn push(&mut self, x: Fp) {
        if self.cursor == RATE {
            self.flush();
        }
        self.state[self.cursor] += x;
        self.cursor += 1;
    }
    // The first word binds operation, label length and round. The second binds length.
    fn frame(&mut self, op: u8, label: &[u8], round: u32, len: usize) -> Result<()> {
        if label.len() > 15 {
            return Err(TranscriptError::FrameOverflow);
        }
        let len = crate::size(len)?;
        self.push(Fp::from_u64(
            (u64::from(op) << 40) | ((label.len() as u64) << 32) | u64::from(round),
        ));
        self.push(Fp::from_u64(len.into()));
        for part in label.chunks(7) {
            self.push(packed(part));
        }
        Ok(())
    }
    fn squeeze(&mut self) {
        self.state[12] += Fp::from_u64(self.cursor as u64 + 1);
        self.flush();
    }
    fn trial(&self, nonce: u64, bits: u32) -> Option<Self> {
        let mut t = self.clone();
        t.push(Fp::from_u64(nonce >> 32));
        t.push(Fp::from_u64(nonce & 0xffff_ffff));
        t.squeeze();
        meets_work(t.state[0], bits).then_some(t)
    }
    fn prepare(&self, round: u32, bits: u32) -> Result<Self> {
        if bits > 63 {
            return Err(TranscriptError::InvalidDifficulty);
        }
        let mut t = self.clone();
        t.frame(0x40, b"grind", round, bits as usize)?;
        if t.cursor == RATE {
            t.flush();
        }
        Ok(t)
    }
}

impl Suite for Poseidon2 {
    const COMPACT: bool = true;
    type Digest = Digest;
    type Channel = StageATranscript;
    fn session(mode: u8, base: Digest, kind: &[u8]) -> Result<StageATranscript> {
        Self::session_with(mode, base, kind, &[])
    }
    fn session_with(
        mode: u8,
        base: Digest,
        kind: &[u8],
        params: &[u8],
    ) -> Result<StageATranscript> {
        if mode > 1 {
            return Err(TranscriptError::InvalidMode);
        }
        let mut t = StageATranscript::new(1);
        t.absorb(kind, u32::from(mode), params)?;
        t.absorb_digest(b"context", 0, &base)?;
        Ok(t)
    }
}

impl Coins for StageATranscript {
    type Digest = Digest;
    fn state(&self) -> Digest {
        let mut t = self.clone();
        t.state[15] += Fp::ONE;
        t.squeeze();
        core::array::from_fn(|i| t.state[i])
    }
    fn absorb(&mut self, label: &[u8], round: u32, bytes: &[u8]) -> Result<()> {
        self.frame(0x10, label, round, bytes.len())?;
        for part in bytes.chunks(7) {
            self.push(packed(part));
        }
        Ok(())
    }
    fn absorb_fields(&mut self, label: &[u8], round: u32, values: &[Ef]) -> Result<()> {
        self.frame(0x21, label, round, values.len())?;
        for x in values {
            for c in x.0 {
                self.push(c);
            }
        }
        Ok(())
    }
    fn absorb_digest(&mut self, label: &[u8], round: u32, values: &Digest) -> Result<()> {
        self.frame(0x20, label, round, values.len())?;
        for &x in values {
            self.push(x);
        }
        Ok(())
    }
    fn challenge_fields(&mut self, label: &[u8], round: u32, out: &mut [Ef]) -> Result<()> {
        self.frame(0x30, label, round, out.len())?;
        for part in out.chunks_mut(4) {
            self.squeeze();
            for (x, cs) in part.iter_mut().zip(self.state.as_chunks::<3>().0) {
                *x = Ef(*cs);
            }
        }
        Ok(())
    }
    fn challenge_field_with_filter<F: Fn(Ef) -> bool>(
        &mut self,
        label: &[u8],
        round: u32,
        accept: F,
    ) -> Result<Ef> {
        for _ in 0..=u32::MAX {
            let mut out = [Ef::ZERO];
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
        // p-1 is a multiple of every supported domain size.
        for chunk in out.chunks_mut(RATE) {
            self.squeeze();
            for (i, v) in chunk.iter_mut().enumerate() {
                let mut x = self.state[i];
                let mut retries = 0_u32;
                while x == Fp::MINUS_ONE {
                    retries = retries
                        .checked_add(1)
                        .ok_or(TranscriptError::CounterOverflow)?;
                    self.squeeze();
                    x = self.state[i];
                }
                *v = x.as_u64() & ((1 << width) - 1);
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
    // p3-goldilocks 0.8.0 src/poseidon2.rs default vectors.
    #[test]
    fn plonky3_vectors() {
        let mut v = core::array::from_fn(|i| Fp::from_u64(i as u64));
        Poseidon2::permute12(&mut v);
        assert_eq!(
            v.map(Fp::as_u64),
            [
                0xf292_ab67_c0f1_4b03,
                0x0a32_f1b3_7656_544c,
                0x053c_61ab_8954_98de,
                0x02ff_92e5_5b19_6ffb,
                0x5817_6e8f_6f58_cab2,
                0xb0aa_1206_e7ae_c0f8,
                0xe90c_13f3_dce8_3ca4,
                0xf4da_1533_3edf_39c2,
                0x23b7_01c0_53c2_ca6c,
                0xd233_d593_dcdf_bf58,
                0x4eff_a5f9_516f_b52e,
                0x0aaf_4489_f1f4_0166
            ]
        );
        let mut v = [
            0x4d3f_967f_ab9d_4979,
            0x57e1_fba5_5677_697e,
            0x5742_9a86_e75a_3774,
            0x31d3_79f3_a592_b5eb,
            0x4972_32e1_b648_e3f1,
            0x325a_7db5_7173_c39e,
            0xa802_252d_78be_e916,
            0x8920_f55e_154a_def8,
            0xa122_5bc9_c791_3658,
            0xd687_be50_97ff_d038,
            0x89f5_14ef_0c91_3e48,
            0x21fd_4a9c_f548_cd84,
            0x570a_1586_ada4_36ff,
            0x46bf_bf38_ccd7_40ae,
            0x2365_1b3f_3ab2_6484,
            0xe90f_3b02_127f_a552,
        ]
        .map(Fp::from_u64);
        Poseidon2::permute(&mut v);
        assert_eq!(
            v.map(Fp::as_u64),
            [
                0xf0f7_7178_37c7_032a,
                0xf12f_bcc8_38fe_b15b,
                0xd866_1f6f_a416_5ad8,
                0x351c_dc54_6760_d1a9,
                0x9947_4334_bf02_445f,
                0x46fc_4e9c_eb37_6d6a,
                0x4601_8083_21fc_d920,
                0xc58b_fd03_42dc_60df,
                0xb7f3_acd4_3f3c_029c,
                0x5c7a_fa6a_6997_dfc5,
                0xecbe_f8b8_2906_c887,
                0xd490_e3b4_e945_d87c,
                0x3186_6766_b83e_be0b,
                0xb32d_52f6_e7a5_bea2,
                0x9522_4316_67b3_c5f9,
                0xeaf5_638a_6951_8f65
            ]
        );
    }
    #[test]
    fn work_boundary() {
        for bits in 0..=63 {
            let threshold = MODULUS >> bits;
            assert!(meets_work(Fp::from_u64(threshold - 1), bits));
            if bits > 0 {
                assert!(!meets_work(Fp::from_u64(threshold), bits));
            }
        }
    }
    #[test]
    fn framing() -> Result<()> {
        let mut t = StageATranscript::new(4);
        t.absorb_fields(b"message", 7, &[Ef::ONE; 6])?;
        let digest = t.state();
        for (domain, label, round, len) in [
            (3, b"message", 7, 6),
            (4, b"message", 8, 6),
            (4, b"messagE", 7, 6),
            (4, b"message", 7, 5),
        ] {
            let mut other = StageATranscript::new(domain);
            other.absorb_fields(label, round, &[Ef::ONE; 6][..len])?;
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
