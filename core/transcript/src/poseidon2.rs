//! Stage A permutation and field-native Fiat–Shamir duplex.
use crate::{
    TranscriptError,
    protocol::{Coins, Suite},
};
use starkryoshka_field::{
    Ef, Fp, MODULUS,
    poseidon2_keys::{DIAG_12, DIAG_16, KEYS_12, KEYS_16},
};

#[cfg(feature = "prover")]
mod packed;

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

// The width-16 permutation runs on lazily reduced lanes: arbitrary `u64`
// representatives modulo p, made canonical once at the end. Every step is
// exact field arithmetic, so the canonical outputs are unchanged.

/// `2^64 mod p`.
const EPSILON: u64 = 0xffff_ffff;
/// A multiple of p above every lane.
const TWO_P: u128 = 2 * MODULUS as u128;

/// Any `u128` to a `u64` representative.
#[inline]
#[allow(
    clippy::cast_possible_truncation,
    reason = "Split a double-width value into words"
)]
const fn reduce(x: u128) -> u64 {
    let lo = x as u64;
    let hi = (x >> 64) as u64;
    let (t0, borrow) = lo.overflowing_sub(hi >> 32);
    let t0 = t0.wrapping_sub(EPSILON * borrow as u64);
    let t1 = (hi & EPSILON) * EPSILON;
    let (r, carry) = t0.overflowing_add(t1);
    r.wrapping_add(EPSILON * carry as u64)
}

/// A `u128` below `2^96` to a `u64` representative.
#[inline]
#[allow(
    clippy::cast_possible_truncation,
    reason = "Split a double-width value into words"
)]
const fn reduce96(x: u128) -> u64 {
    let (r, carry) = (x as u64).overflowing_add(((x >> 64) as u64) * EPSILON);
    r.wrapping_add(EPSILON * carry as u64)
}

#[inline]
const fn mul(a: u64, b: u64) -> u64 {
    reduce(a as u128 * b as u128)
}

/// `(x + k)^7` on a lazy lane and a canonical key.
#[inline]
const fn sbox(lane: u64, key: u64) -> u64 {
    let (sum, carry) = lane.overflowing_add(key);
    let (sum, carry) = sum.overflowing_add(EPSILON * carry as u64);
    // A second carry leaves `sum < 2^32`, so this cannot wrap.
    let x = sum.wrapping_add(EPSILON * carry as u64);
    let x2 = mul(x, x);
    mul(mul(x2, x2), mul(x2, x))
}

/// `x / 2^K` as a sum below `2^66`, for `1 <= K <= 32`.
#[inline]
fn div_pow2<const K: u32>(x: u64) -> u128 {
    // 2^-K = 2^(32-K) - 2^(64-K) modulo p.
    let lo = x & ((1u64 << K) - 1);
    u128::from(x >> K) + u128::from(lo << (32 - K)) + TWO_P - u128::from(lo << (64 - K))
}

/// `-x / 2^K` as a sum below `2^66`, for `1 <= K <= 32`.
#[inline]
fn neg_div_pow2<const K: u32>(x: u64) -> u128 {
    let lo = x & ((1u64 << K) - 1);
    u128::from(lo << (64 - K)) + TWO_P - u128::from(x >> K) - u128::from(lo << (32 - K))
}

#[inline]
#[allow(
    clippy::needless_range_loop,
    reason = "Explicit lane index matches AoSoA state layout"
)]
fn external_lazy<const L: usize>(s: &mut [[u64; L]; 16]) {
    for l in 0..L {
        let b0 = external_block4_u128(s[0][l], s[1][l], s[2][l], s[3][l]);
        let b1 = external_block4_u128(s[4][l], s[5][l], s[6][l], s[7][l]);
        let b2 = external_block4_u128(s[8][l], s[9][l], s[10][l], s[11][l]);
        let b3 = external_block4_u128(s[12][l], s[13][l], s[14][l], s[15][l]);
        for j in 0..4 {
            // Each block output is below 7 * 2^64, each sum below 2^69.
            let sum = b0[j] + b1[j] + b2[j] + b3[j];
            s[j][l] = reduce96(b0[j] + sum);
            s[4 + j][l] = reduce96(b1[j] + sum);
            s[8 + j][l] = reduce96(b2[j] + sum);
            s[12 + j][l] = reduce96(b3[j] + sum);
        }
    }
}

#[inline]
#[allow(
    clippy::needless_range_loop,
    reason = "Explicit lane index matches AoSoA state layout"
)]
fn internal_lazy<const L: usize>(s: &mut [[u64; L]; 16]) {
    for l in 0..L {
        let x: [u128; 16] = core::array::from_fn(|i| u128::from(s[i][l]));
        let sum: u128 = x.iter().sum();
        // Exact DIAG_16 entries: [-2, 1, 2, 1/2, 3, 4, -1/2, -3, -4, 1/8,
        // 1/16, 1/32, -1/8, -1/16, -1/32, 2^-32]. Negatives add multiples
        // of 2p; every sum stays below 2^70.
        let d = [
            2 * (TWO_P - x[0]),
            x[1],
            2 * x[2],
            div_pow2::<1>(s[3][l]),
            3 * x[4],
            4 * x[5],
            neg_div_pow2::<1>(s[6][l]),
            3 * (TWO_P - x[7]),
            4 * (TWO_P - x[8]),
            div_pow2::<3>(s[9][l]),
            div_pow2::<4>(s[10][l]),
            div_pow2::<5>(s[11][l]),
            neg_div_pow2::<3>(s[12][l]),
            neg_div_pow2::<4>(s[13][l]),
            neg_div_pow2::<5>(s[14][l]),
            div_pow2::<32>(s[15][l]),
        ];
        for (row, d) in s.iter_mut().zip(d) {
            row[l] = reduce96(sum + d);
        }
    }
}

/// The whole width-16 permutation on `L` interleaved lazy states.
#[inline]
fn permute_lazy<const L: usize>(s: &mut [[u64; L]; 16]) {
    external_lazy(s);
    rounds_lazy(s);
}

/// The width-16 rounds after the initial linear layer.
#[inline]
fn rounds_lazy<const L: usize>(s: &mut [[u64; L]; 16]) {
    for r in 0..4 {
        full_lazy(s, r);
    }
    for k in &KEYS_16[64..64 + PARTIAL] {
        for x in &mut s[0] {
            *x = sbox(*x, k.as_u64());
        }
        internal_lazy(s);
    }
    for r in 4..8 {
        full_lazy(s, r);
    }
}

/// Full round `r` of eight, with its linear layer.
#[inline]
fn full_lazy<const L: usize>(s: &mut [[u64; L]; 16], r: usize) {
    let base = 16 * r + if r < 4 { 0 } else { PARTIAL };
    for (row, k) in s.iter_mut().zip(&KEYS_16[base..base + 16]) {
        for x in row.iter_mut() {
            *x = sbox(*x, k.as_u64());
        }
    }
    external_lazy(s);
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
        let mut lanes: [[u64; 1]; 16] = core::array::from_fn(|i| [s[i].as_u64()]);
        permute_lazy(&mut lanes);
        for (x, lane) in s.iter_mut().zip(lanes) {
            *x = Fp::from_u64(lane[0]);
        }
    }
    /// As [`Self::permute`], also returning the witness of its S-boxes: the
    /// state after each full round and the S-box output of each partial one.
    #[must_use]
    pub fn trace(input: &[Fp; 16]) -> ([[Fp; 16]; 8], [Fp; PARTIAL]) {
        let mut s: [[u64; 1]; 16] = core::array::from_fn(|i| [input[i].as_u64()]);
        let mut states = [[Fp::ZERO; 16]; 8];
        let mut partial = [Fp::ZERO; PARTIAL];
        external_lazy(&mut s);
        for (r, state) in states.iter_mut().enumerate() {
            if r == 4 {
                for (y, k) in partial.iter_mut().zip(&KEYS_16[64..]) {
                    s[0][0] = sbox(s[0][0], k.as_u64());
                    *y = Fp::from_u64(s[0][0]);
                    internal_lazy(&mut s);
                }
            }
            full_lazy(&mut s, r);
            *state = s.map(|[x]| Fp::from_u64(x));
        }
        (states, partial)
    }
    /// Four independent Stage A permutations interleaved to hide S-box latency.
    #[inline]
    pub fn permute_x4(s: &mut [[Fp; 4]; 16]) {
        #[cfg(feature = "metrics")]
        PERMUTATIONS.set(PERMUTATIONS.get().wrapping_add(4));
        #[cfg(feature = "prover")]
        if starkryoshka_field::packed::ENABLED {
            packed::permute::<true>(s);
            return;
        }
        let mut lanes: [[u64; 4]; 16] = core::array::from_fn(|i| s[i].map(Fp::as_u64));
        permute_lazy(&mut lanes);
        for (row, lane) in s.iter_mut().zip(lanes) {
            *row = lane.map(Fp::from_u64);
        }
    }
    /// Eight independent permutations, returning only the four lanes from
    /// `FIRST` on. Compressions and sponge steps never need the others.
    #[cfg(feature = "prover")]
    #[inline]
    #[must_use]
    pub fn permute_x8<const FIRST: usize>(input: &[[Fp; 8]; 16]) -> [[Fp; 8]; 4] {
        const { assert!(FIRST <= 12, "four lanes must follow FIRST") };
        #[cfg(feature = "metrics")]
        PERMUTATIONS.set(PERMUTATIONS.get().wrapping_add(8));
        #[cfg(target_arch = "aarch64")]
        {
            static KEYS: starkryoshka_prover_isa::Keys = {
                let mut keys = [0; SBOXES];
                let mut i = 0;
                while i < SBOXES {
                    keys[i] = KEYS_16[i].as_u64();
                    i += 1;
                }
                starkryoshka_prover_isa::Keys::new(&keys)
            };
            let input = input.map(|row| row.map(Fp::as_u64));
            starkryoshka_prover_isa::permute8::<FIRST>(&input, &KEYS)
                .map(|row| row.map(Fp::from_u64))
        }
        #[cfg(not(target_arch = "aarch64"))]
        {
            let mut out = [[Fp::ZERO; 8]; 4];
            for half in [0, 4] {
                let mut s: [[Fp; 4]; 16] =
                    core::array::from_fn(|i| core::array::from_fn(|l| input[i][half + l]));
                if starkryoshka_field::packed::ENABLED {
                    packed::permute::<true>(&mut s);
                } else {
                    let mut lanes = s.map(|row| row.map(Fp::as_u64));
                    permute_lazy(&mut lanes);
                    s = lanes.map(|row| row.map(Fp::from_u64));
                }
                for (row, x) in out.iter_mut().zip(&s[FIRST..]) {
                    row[half..half + 4].copy_from_slice(x);
                }
            }
            out
        }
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
        const SUB: u64 = 512;
        if bits > 63 {
            return Err(TranscriptError::InvalidDifficulty);
        }
        if let Some(provider) = crate::grinding::GRINDER.get()
            && let Some(nonce) = provider.stage_a(self.state(), bits)?
        {
            self.verify_grinding(0, bits, nonce)?;
            return Ok(nonce);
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
                    let input = |n: u64| {
                        // Build four lanes directly. The two middle
                        // blocks have the same image for a one-word message.
                        let mut lanes = [[Fp::ZERO; 4]; 16];
                        for (lane, nonce) in (n..n + 4).enumerate() {
                            let a = Fp::from_u64(nonce);
                            let twice = a + a;
                            let contribution = [twice, a, a, twice + a];
                            for (i, x) in contribution.into_iter().enumerate() {
                                let col = x + c[i];
                                lanes[i][lane] = x + col;
                                lanes[4 + i][lane] = col;
                                lanes[8 + i][lane] = col;
                                lanes[12 + i][lane] = c[i] + col;
                            }
                        }
                        lanes
                    };
                    let mut lanes = input(n);
                    #[cfg(target_arch = "aarch64")]
                    if starkryoshka_field::packed::ENABLED {
                        let mut second = input(n + 4);
                        packed::grind_pair(&mut lanes, &mut second);
                        if let Some(offset) = lanes[0]
                            .iter()
                            .chain(&second[0])
                            .position(|&x| meets_work(x, bits))
                        {
                            best.fetch_min(n + offset as u64, Ordering::Relaxed);
                            return;
                        }
                        n += 8;
                        continue;
                    }
                    let outputs = if starkryoshka_field::packed::ENABLED {
                        packed::permute::<false>(&mut lanes);
                        lanes[0]
                    } else {
                        let mut words = lanes.map(|row| row.map(Fp::as_u64));
                        rounds_lazy(&mut words);
                        words[0].map(Fp::from_u64)
                    };
                    for (l, &word) in outputs.iter().enumerate() {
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
    /// The lazy width-16 kernels agree with the generic reference rounds,
    /// including on the largest canonical inputs.
    #[test]
    fn lazy_matches_reference() {
        let mut seed = 0x0123_4567_89ab_cdefu64;
        let mut next = || {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            match seed % 5 {
                0 => Fp::MINUS_ONE,
                1 => Fp::ZERO,
                2 => Fp::ONE,
                _ => Fp::from_u64(seed),
            }
        };
        for _ in 0..64 {
            let mut x4 = [[Fp::ZERO; 4]; 16];
            for row in &mut x4 {
                for x in row.iter_mut() {
                    *x = next();
                }
            }
            #[cfg(feature = "prover")]
            {
                // Grinding precomputes the initial linear layer.
                let mut work = x4;
                packed::permute::<false>(&mut work);
                #[cfg(target_arch = "aarch64")]
                {
                    let mut left = x4;
                    let mut right = work;
                    let mut expected = work;
                    packed::permute::<false>(&mut expected);
                    packed::grind_pair(&mut left, &mut right);
                    assert_eq!((left, right), (work, expected));
                }
                let mut scalar = x4.map(|row| row.map(Fp::as_u64));
                rounds_lazy(&mut scalar);
                assert_eq!(work, scalar.map(|row| row.map(Fp::from_u64)));
            }
            #[cfg(feature = "prover")]
            {
                let x8: [[Fp; 8]; 16] =
                    core::array::from_fn(|i| core::array::from_fn(|l| x4[(i + l / 4) % 16][l % 4]));
                let (head, tail) = (
                    Poseidon2::permute_x8::<0>(&x8),
                    Poseidon2::permute_x8::<12>(&x8),
                );
                for l in 0..8 {
                    let mut state = x8.map(|row| row[l]);
                    rounds(&mut state, &KEYS_16, &DIAG_16, seventh);
                    for i in 0..4 {
                        assert_eq!((head[i][l], tail[i][l]), (state[i], state[12 + i]));
                    }
                }
            }
            let mut lanes = x4;
            Poseidon2::permute_x4(&mut lanes);
            for l in 0..4 {
                let mut reference: [Fp; 16] = core::array::from_fn(|i| x4[i][l]);
                let mut fast = reference;
                rounds(&mut reference, &KEYS_16, &DIAG_16, seventh);
                Poseidon2::permute(&mut fast);
                assert_eq!(fast, reference);
                assert_eq!(core::array::from_fn(|i| lanes[i][l]), reference);
            }
        }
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
