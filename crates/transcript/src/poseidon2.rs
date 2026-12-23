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
#[inline]
fn external_block4_u128(a: u64, b: u64, c: u64, d: u64) -> [u128; 4] {
    let a = u128::from(a);
    let b = u128::from(b);
    let c = u128::from(c);
    let d = u128::from(d);
    let ab = a + b;
    let cd = c + d;
    let sum = ab + cd;
    [sum + b + ab, sum + b + c + c, sum + d + cd, sum + d + a + a]
}

#[cfg(feature = "prover")]
#[inline]
fn external_block4(a: Fp, b: Fp, c: Fp, d: Fp) -> [Fp; 4] {
    let out = external_block4_u128(a.as_u64(), b.as_u64(), c.as_u64(), d.as_u64());
    [
        Fp::from_u128(out[0]),
        Fp::from_u128(out[1]),
        Fp::from_u128(out[2]),
        Fp::from_u128(out[3]),
    ]
}

#[inline]
fn external16(s: &mut [Fp; 16]) {
    let b0 = external_block4_u128(s[0].as_u64(), s[1].as_u64(), s[2].as_u64(), s[3].as_u64());
    let b1 = external_block4_u128(s[4].as_u64(), s[5].as_u64(), s[6].as_u64(), s[7].as_u64());
    let b2 = external_block4_u128(s[8].as_u64(), s[9].as_u64(), s[10].as_u64(), s[11].as_u64());
    let b3 = external_block4_u128(
        s[12].as_u64(),
        s[13].as_u64(),
        s[14].as_u64(),
        s[15].as_u64(),
    );
    let sum = [
        b0[0] + b1[0] + b2[0] + b3[0],
        b0[1] + b1[1] + b2[1] + b3[1],
        b0[2] + b1[2] + b2[2] + b3[2],
        b0[3] + b1[3] + b2[3] + b3[3],
    ];
    for j in 0..4 {
        s[j] = Fp::from_u128(b0[j] + sum[j]);
        s[4 + j] = Fp::from_u128(b1[j] + sum[j]);
        s[8 + j] = Fp::from_u128(b2[j] + sum[j]);
        s[12 + j] = Fp::from_u128(b3[j] + sum[j]);
    }
}

// In Goldilocks (p = 2^64 - 2^32 + 1), 2^-k = 2^(32-k) - 2^(64-k) mod p for 1 <= k <= 32.
#[inline]
fn div_pow2<const K: u32>(x: Fp) -> Fp {
    let v = x.as_u64();
    let mask = (1u64 << K) - 1;
    let lo = v & mask;
    let hi = v >> K;
    Fp::from_u64(hi + (lo << (32 - K))) - Fp::from_u64(lo << (64 - K))
}

#[inline]
fn neg_div_pow2<const K: u32>(x: Fp) -> Fp {
    let v = x.as_u64();
    let mask = (1u64 << K) - 1;
    let lo = v & mask;
    let hi = v >> K;
    Fp::from_u64(lo << (64 - K)) - Fp::from_u64(hi + (lo << (32 - K)))
}

#[inline]
fn internal16(s: &mut [Fp; 16]) {
    let sum = Fp::from_u128(
        u128::from(s[0].as_u64())
            + u128::from(s[1].as_u64())
            + u128::from(s[2].as_u64())
            + u128::from(s[3].as_u64())
            + u128::from(s[4].as_u64())
            + u128::from(s[5].as_u64())
            + u128::from(s[6].as_u64())
            + u128::from(s[7].as_u64())
            + u128::from(s[8].as_u64())
            + u128::from(s[9].as_u64())
            + u128::from(s[10].as_u64())
            + u128::from(s[11].as_u64())
            + u128::from(s[12].as_u64())
            + u128::from(s[13].as_u64())
            + u128::from(s[14].as_u64())
            + u128::from(s[15].as_u64()),
    );
    // Exact DIAG_16 entries: [-2, 1, 2, 1/2, 3, 4, -1/2, -3, -4, 1/8, 1/16, 1/32, -1/8, -1/16, -1/32, 2^-32].
    let d0 = s[0].double();
    s[0] = sum - d0;
    s[1] += sum;
    let d2 = s[2].double();
    s[2] = sum + d2;
    s[3] = sum + div_pow2::<1>(s[3]);
    let s4 = s[4];
    s[4] = sum + s4.double() + s4;
    s[5] = sum + s[5].double().double();
    s[6] = sum + neg_div_pow2::<1>(s[6]);
    let s7 = s[7];
    s[7] = sum - (s7.double() + s7);
    s[8] = sum - s[8].double().double();
    s[9] = sum + div_pow2::<3>(s[9]);
    s[10] = sum + div_pow2::<4>(s[10]);
    s[11] = sum + div_pow2::<5>(s[11]);
    s[12] = sum + neg_div_pow2::<3>(s[12]);
    s[13] = sum + neg_div_pow2::<4>(s[13]);
    s[14] = sum + neg_div_pow2::<5>(s[14]);
    s[15] = sum + div_pow2::<32>(s[15]);
}

#[inline]
fn permute16_rounds(s: &mut [Fp; 16]) {
    for r in 0..4 {
        let base = r * 16;
        for j in 0..16 {
            s[j] = seventh(s[j], KEYS_16[base + j]);
        }
        external16(s);
    }
    for r in 0..PARTIAL {
        s[0] = seventh(s[0], KEYS_16[64 + r]);
        internal16(s);
    }
    for r in 0..4 {
        let base = 64 + PARTIAL + r * 16;
        for j in 0..16 {
            s[j] = seventh(s[j], KEYS_16[base + j]);
        }
        external16(s);
    }
}

#[inline]
#[allow(
    clippy::needless_range_loop,
    reason = "Explicit lane index matches AoSoA state layout"
)]
fn external16_x4(s: &mut [[Fp; 4]; 16]) {
    for l in 0..4 {
        let b0 = external_block4_u128(
            s[0][l].as_u64(),
            s[1][l].as_u64(),
            s[2][l].as_u64(),
            s[3][l].as_u64(),
        );
        let b1 = external_block4_u128(
            s[4][l].as_u64(),
            s[5][l].as_u64(),
            s[6][l].as_u64(),
            s[7][l].as_u64(),
        );
        let b2 = external_block4_u128(
            s[8][l].as_u64(),
            s[9][l].as_u64(),
            s[10][l].as_u64(),
            s[11][l].as_u64(),
        );
        let b3 = external_block4_u128(
            s[12][l].as_u64(),
            s[13][l].as_u64(),
            s[14][l].as_u64(),
            s[15][l].as_u64(),
        );
        let sum = [
            b0[0] + b1[0] + b2[0] + b3[0],
            b0[1] + b1[1] + b2[1] + b3[1],
            b0[2] + b1[2] + b2[2] + b3[2],
            b0[3] + b1[3] + b2[3] + b3[3],
        ];
        for j in 0..4 {
            s[j][l] = Fp::from_u128(b0[j] + sum[j]);
            s[4 + j][l] = Fp::from_u128(b1[j] + sum[j]);
            s[8 + j][l] = Fp::from_u128(b2[j] + sum[j]);
            s[12 + j][l] = Fp::from_u128(b3[j] + sum[j]);
        }
    }
}

#[inline]
#[allow(
    clippy::needless_range_loop,
    reason = "Explicit lane index matches AoSoA state layout"
)]
fn internal16_x4(s: &mut [[Fp; 4]; 16]) {
    for l in 0..4 {
        let sum = Fp::from_u128(
            u128::from(s[0][l].as_u64())
                + u128::from(s[1][l].as_u64())
                + u128::from(s[2][l].as_u64())
                + u128::from(s[3][l].as_u64())
                + u128::from(s[4][l].as_u64())
                + u128::from(s[5][l].as_u64())
                + u128::from(s[6][l].as_u64())
                + u128::from(s[7][l].as_u64())
                + u128::from(s[8][l].as_u64())
                + u128::from(s[9][l].as_u64())
                + u128::from(s[10][l].as_u64())
                + u128::from(s[11][l].as_u64())
                + u128::from(s[12][l].as_u64())
                + u128::from(s[13][l].as_u64())
                + u128::from(s[14][l].as_u64())
                + u128::from(s[15][l].as_u64()),
        );
        let d0 = s[0][l].double();
        s[0][l] = sum - d0;
        s[1][l] += sum;
        let d2 = s[2][l].double();
        s[2][l] = sum + d2;
        s[3][l] = sum + div_pow2::<1>(s[3][l]);
        let s4 = s[4][l];
        s[4][l] = sum + s4.double() + s4;
        s[5][l] = sum + s[5][l].double().double();
        s[6][l] = sum + neg_div_pow2::<1>(s[6][l]);
        let s7 = s[7][l];
        s[7][l] = sum - (s7.double() + s7);
        s[8][l] = sum - s[8][l].double().double();
        s[9][l] = sum + div_pow2::<3>(s[9][l]);
        s[10][l] = sum + div_pow2::<4>(s[10][l]);
        s[11][l] = sum + div_pow2::<5>(s[11][l]);
        s[12][l] = sum + neg_div_pow2::<3>(s[12][l]);
        s[13][l] = sum + neg_div_pow2::<4>(s[13][l]);
        s[14][l] = sum + neg_div_pow2::<5>(s[14][l]);
        s[15][l] = sum + div_pow2::<32>(s[15][l]);
    }
}

#[inline]
fn permute16_x4_rounds(s: &mut [[Fp; 4]; 16]) {
    for r in 0..4 {
        let base = r * 16;
        for (j, row) in s.iter_mut().enumerate() {
            let k = KEYS_16[base + j];
            for x in row.iter_mut() {
                *x = seventh(*x, k);
            }
        }
        external16_x4(s);
    }
    for r in 0..PARTIAL {
        let k = KEYS_16[64 + r];
        for x in &mut s[0] {
            *x = seventh(*x, k);
        }
        internal16_x4(s);
    }
    for r in 0..4 {
        let base = 64 + PARTIAL + r * 16;
        for (j, row) in s.iter_mut().enumerate() {
            let k = KEYS_16[base + j];
            for x in row.iter_mut() {
                *x = seventh(*x, k);
            }
        }
        external16_x4(s);
    }
}

#[inline]
fn seventh(x: Fp, k: Fp) -> Fp {
    let a = x + k;
    let b = a.square();
    b.square() * b * a
}
impl Poseidon2 {
    /// Stage A permutation.
    #[inline]
    pub fn permute(s: &mut [Fp; 16]) {
        #[cfg(feature = "metrics")]
        PERMUTATIONS.set(PERMUTATIONS.get().wrapping_add(1));
        external16(s);
        permute16_rounds(s);
    }
    /// Four independent Stage A permutations interleaved to hide S-box latency.
    #[inline]
    pub fn permute_x4(s: &mut [[Fp; 4]; 16]) {
        #[cfg(feature = "metrics")]
        PERMUTATIONS.set(PERMUTATIONS.get().wrapping_add(4));
        external16_x4(s);
        permute16_x4_rounds(s);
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

/// Overwrite-mode duplex with block-aligned messages.
///
/// Every message starts a fresh block: up to twelve lanes replace the rate,
/// padded with zeros, and one permutation follows. A long message takes
/// several blocks. The twelve output lanes hold four extension challenges.
/// Drawing past them processes an empty block. A session continues from the
/// four capacity lanes, which are also the context digest.
///
/// There are no labels or lengths in the state. The enclosing policy fixes
/// the whole sequence of messages and draws, and must bind its description
/// into the initial capacity with [`StageATranscript::description`].
#[derive(Clone)]
pub struct StageATranscript {
    state: [Fp; 16],
    /// Consumed output triples.
    cursor: usize,
}

/// Extension challenges per permutation.
pub const DRAWS: usize = RATE / 3;

fn packed(bytes: &[u8]) -> Fp {
    let mut word = [0; 8];
    word[1..=bytes.len()].copy_from_slice(bytes);
    Fp::from_u64(u64::from_be_bytes(word))
}

/// The low `bits` bits of the canonical representative are zero.
fn meets_work(x: Fp, bits: u32) -> bool {
    x.as_u64().trailing_zeros() >= bits
}

impl StageATranscript {
    /// Continue from a capacity value.
    #[must_use]
    pub fn new(capacity: Digest) -> Self {
        let mut state = [Fp::ZERO; 16];
        state[RATE..].copy_from_slice(&capacity);
        Self {
            state,
            cursor: DRAWS,
        }
    }
    /// Hash the length-prefixed parts of a fixed protocol description.
    /// # Errors
    /// Rejects oversized parts.
    pub fn description(parts: &[&[u8]]) -> Result<Digest> {
        let mut t = Self::new([
            Fp::from_u64(0x5354_4147_4541_0003),
            Fp::from_u64(parts.len() as u64),
            Fp::ZERO,
            Fp::ZERO,
        ]);
        for part in parts {
            t.absorb(b"", 0, part)?;
        }
        Ok(t.state())
    }
    /// Bind an explicit vector of base elements.
    pub fn absorb_base_fields(&mut self, values: &[Fp]) {
        self.message(values.iter().copied());
    }
    fn permute(&mut self) {
        Poseidon2::permute(&mut self.state);
        self.cursor = 0;
    }
    fn message(&mut self, mut lanes: impl Iterator<Item = Fp>) {
        let mut next = lanes.next();
        loop {
            for x in &mut self.state[..RATE] {
                *x = next.unwrap_or_default();
                next = next.and_then(|_| lanes.next());
            }
            self.permute();
            if next.is_none() {
                return;
            }
        }
    }
    fn draw(&mut self) -> Ef {
        if self.cursor == DRAWS {
            self.message(core::iter::empty());
        }
        let i = 3 * self.cursor;
        self.cursor += 1;
        Ef([self.state[i], self.state[i + 1], self.state[i + 2]])
    }
    // The work lane belongs to the first triple, which is consumed.
    fn trial(&self, nonce: u64, bits: u32) -> Option<Self> {
        let mut t = self.clone();
        t.message(core::iter::once(Fp::from_u64(nonce)));
        meets_work(t.draw().0[0], bits).then_some(t)
    }
}

impl Suite for Poseidon2 {
    const COMPACT: bool = true;
    type Digest = Digest;
    type Channel = StageATranscript;
    /// Continue the enclosing sponge. The base must already bind the mode,
    /// the relation and its parameters.
    fn session(mode: u8, base: Digest, _: &[u8]) -> Result<StageATranscript> {
        if mode > 1 {
            return Err(TranscriptError::InvalidMode);
        }
        Ok(StageATranscript::new(base))
    }
    fn session_with(mode: u8, base: Digest, kind: &[u8], _: &[u8]) -> Result<StageATranscript> {
        Self::session(mode, base, kind)
    }
}

impl Coins for StageATranscript {
    type Digest = Digest;
    fn state(&self) -> Digest {
        core::array::from_fn(|i| self.state[RATE + i])
    }
    fn absorb(&mut self, _: &[u8], _: u32, bytes: &[u8]) -> Result<()> {
        let len = Fp::from_u64(crate::size(bytes.len())?.into());
        self.message(core::iter::once(len).chain(bytes.chunks(7).map(packed)));
        Ok(())
    }
    fn absorb_fields(&mut self, _: &[u8], _: u32, values: &[Ef]) -> Result<()> {
        self.message(values.iter().flat_map(|x| x.0));
        Ok(())
    }
    fn absorb_digest(&mut self, _: &[u8], _: u32, values: &Digest) -> Result<()> {
        self.message(values.iter().copied());
        Ok(())
    }
    fn challenge_fields(&mut self, _: &[u8], _: u32, out: &mut [Ef]) -> Result<()> {
        out.fill_with(|| self.draw());
        Ok(())
    }
    fn challenge_field_with_filter<F: Fn(Ef) -> bool>(
        &mut self,
        _: &[u8],
        _: u32,
        accept: F,
    ) -> Result<Ef> {
        for _ in 0..=u32::MAX {
            let x = self.draw();
            if accept(x) {
                return Ok(x);
            }
        }
        Err(TranscriptError::CounterOverflow)
    }
    /// One output triple per index, using the low bits of its first lane.
    fn challenge_indices(&mut self, _: &[u8], _: u32, width: u32, out: &mut [u64]) -> Result<()> {
        if width > 32 {
            return Err(TranscriptError::InvalidDomainSize);
        }
        // p-1 is a multiple of every supported domain size.
        for v in out {
            let x = self.challenge_field_with_filter(b"", 0, |x| x.0[0] != Fp::MINUS_ONE)?;
            *v = x.0[0].as_u64() & ((1 << width) - 1);
        }
        Ok(())
    }
    fn verify_grinding(&mut self, _: u32, bits: u32, nonce: u64) -> Result<()> {
        if bits > 63 {
            return Err(TranscriptError::InvalidDifficulty);
        }
        if nonce >= MODULUS {
            return Err(TranscriptError::InvalidNonce);
        }
        *self = self
            .trial(nonce, bits)
            .ok_or(TranscriptError::InvalidNonce)?;
        Ok(())
    }
    #[cfg(feature = "prover")]
    fn grind(&mut self, _: u32, bits: u32) -> Result<u64> {
        use core::sync::atomic::{AtomicU64, Ordering};
        use rayon::prelude::*;
        const CHUNK: u64 = 262_144;
        const SUB: u64 = 4_096;
        if bits > 63 {
            return Err(TranscriptError::InvalidDifficulty);
        }
        // Precompute the MDS image of the constant capacity block.
        let c = external_block4(
            self.state[12],
            self.state[13],
            self.state[14],
            self.state[15],
        );
        let mut lo = 0u64;
        while lo < MODULUS - CHUNK {
            let best = AtomicU64::new(u64::MAX);
            (0..CHUNK / SUB).into_par_iter().for_each(|sub| {
                let start = lo + sub * SUB;
                if start >= best.load(Ordering::Relaxed) {
                    return;
                }
                let mut n = start;
                let end = start + SUB;
                while n < end {
                    if n >= best.load(Ordering::Relaxed) {
                        return;
                    }
                    let mut st = [[Fp::ZERO; 4]; 16];
                    #[allow(
                        clippy::needless_range_loop,
                        reason = "Write four nonce states across 16 AoSoA lanes"
                    )]
                    for l in 0..4 {
                        let a = Fp::from_u64(n + l as u64);
                        let a2 = a + a;
                        let a3 = a2 + a;
                        let col0 = a2 + c[0];
                        let col1 = a + c[1];
                        let col2 = a + c[2];
                        let col3 = a3 + c[3];
                        st[0][l] = a2 + col0;
                        st[1][l] = a + col1;
                        st[2][l] = a + col2;
                        st[3][l] = a3 + col3;
                        st[4][l] = col0;
                        st[5][l] = col1;
                        st[6][l] = col2;
                        st[7][l] = col3;
                        st[8][l] = col0;
                        st[9][l] = col1;
                        st[10][l] = col2;
                        st[11][l] = col3;
                        st[12][l] = c[0] + col0;
                        st[13][l] = c[1] + col1;
                        st[14][l] = c[2] + col2;
                        st[15][l] = c[3] + col3;
                    }
                    permute16_x4_rounds(&mut st);
                    for (l, &word) in st[0].iter().enumerate() {
                        if meets_work(word, bits) {
                            best.fetch_min(n + l as u64, Ordering::Relaxed);
                            return;
                        }
                    }
                    n += 4;
                }
            });
            let found = best.load(Ordering::Relaxed);
            if found != u64::MAX
                && let Some(state) = self.trial(found, bits)
            {
                *self = state;
                return Ok(found);
            }
            lo += CHUNK;
        }
        Err(TranscriptError::NonceExhausted)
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
        for bits in 1..=63 {
            assert!(meets_work(Fp::from_u64(1 << bits), bits));
            assert!(!meets_work(Fp::from_u64(1 << (bits - 1)), bits));
        }
        assert!(meets_work(Fp::ONE, 0));
    }
    #[test]
    fn blocks() -> Result<()> {
        let base = StageATranscript::description(&[b"test", b""])?;
        assert_ne!(base, StageATranscript::description(&[b"", b"test"])?);
        assert_ne!(base, StageATranscript::description(&[b"test"])?);
        let mut t = StageATranscript::new(base);
        // Two permutations absorb six elements, whose output is the last state.
        let mut s = [Fp::ONE; 16];
        s[12..].copy_from_slice(&base);
        for lanes in [&[Ef::ONE; 4][..], &[Ef::ONE; 2]] {
            s[..RATE].fill(Fp::ZERO);
            for (x, v) in s.iter_mut().zip(lanes.iter().flat_map(|x| x.0)) {
                *x = v;
            }
            Poseidon2::permute(&mut s);
        }
        t.absorb_fields(b"", 0, &[Ef::ONE; 6])?;
        assert_eq!(t.state(), [s[12], s[13], s[14], s[15]]);
        let mut out = [Ef::ZERO; 5];
        t.challenge_fields(b"", 0, &mut out)?;
        assert_eq!(out[3], Ef([s[9], s[10], s[11]]));
        s[..RATE].fill(Fp::ZERO);
        Poseidon2::permute(&mut s);
        assert_eq!(out[4], Ef([s[0], s[1], s[2]]));
        let mut indices = [0; 18];
        t.challenge_indices(b"query", 0, 24, &mut indices)?;
        assert!(indices.iter().all(|&i| i < 1 << 24));
        let state = t.state();
        assert_eq!(
            t.verify_grinding(0, 64, 0),
            Err(TranscriptError::InvalidDifficulty)
        );
        assert_eq!(
            t.verify_grinding(0, 0, MODULUS),
            Err(TranscriptError::InvalidNonce)
        );
        assert_eq!(state, t.state());
        assert_eq!(
            t.challenge_indices(b"query", 0, 33, &mut indices),
            Err(TranscriptError::InvalidDomainSize)
        );
        Ok(())
    }
}
