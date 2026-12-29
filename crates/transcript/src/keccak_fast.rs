//! Paired Keccak-f[1600] with a safe scalar fallback and unrolled Rho/Pi.
use crate::{Digest, Domain, TranscriptError};
use starkryoshka_field::{BASE_BYTES, Element};

const RATE: usize = 136;
const RATE_WORDS: usize = RATE / 8;

const RC: [u64; 24] = [
    0x0000_0000_0000_0001,
    0x0000_0000_0000_8082,
    0x8000_0000_0000_808a,
    0x8000_0000_8000_8000,
    0x0000_0000_0000_808b,
    0x0000_0000_8000_0001,
    0x8000_0000_8000_8081,
    0x8000_0000_0000_8009,
    0x0000_0000_0000_008a,
    0x0000_0000_0000_0088,
    0x0000_0000_8000_8009,
    0x0000_0000_8000_000a,
    0x0000_0000_8000_808b,
    0x8000_0000_0000_008b,
    0x8000_0000_0000_8089,
    0x8000_0000_0000_8003,
    0x8000_0000_0000_8002,
    0x8000_0000_0000_0080,
    0x0000_0000_0000_800a,
    0x8000_0000_8000_000a,
    0x8000_0000_8000_8081,
    0x8000_0000_0000_8080,
    0x0000_0000_8000_0001,
    0x8000_0000_8000_8008,
];

#[inline]
const fn chi1(a: u64, b: u64, c: u64) -> u64 {
    a ^ ((!b) & c)
}

/// Apply Keccak-f[1600] to one 25-lane state held completely in 64-bit registers.
#[inline]
#[allow(
    clippy::too_many_lines,
    clippy::many_single_char_names,
    reason = "Unrolled 25-lane register-resident Keccak-f[1600] avoids stack spills"
)]
pub(crate) fn keccak_f1600(s: &mut [u64; 25]) {
    let mut a00 = s[0];
    let mut a01 = s[1];
    let mut a02 = s[2];
    let mut a03 = s[3];
    let mut a04 = s[4];
    let mut a05 = s[5];
    let mut a06 = s[6];
    let mut a07 = s[7];
    let mut a08 = s[8];
    let mut a09 = s[9];
    let mut a10 = s[10];
    let mut a11 = s[11];
    let mut a12 = s[12];
    let mut a13 = s[13];
    let mut a14 = s[14];
    let mut a15 = s[15];
    let mut a16 = s[16];
    let mut a17 = s[17];
    let mut a18 = s[18];
    let mut a19 = s[19];
    let mut a20 = s[20];
    let mut a21 = s[21];
    let mut a22 = s[22];
    let mut a23 = s[23];
    let mut a24 = s[24];

    for &rc in &RC {
        let c0 = a00 ^ a05 ^ a10 ^ a15 ^ a20;
        let c1 = a01 ^ a06 ^ a11 ^ a16 ^ a21;
        let c2 = a02 ^ a07 ^ a12 ^ a17 ^ a22;
        let c3 = a03 ^ a08 ^ a13 ^ a18 ^ a23;
        let c4 = a04 ^ a09 ^ a14 ^ a19 ^ a24;

        let d0 = c4 ^ c1.rotate_left(1);
        let d1 = c0 ^ c2.rotate_left(1);
        let d2 = c1 ^ c3.rotate_left(1);
        let d3 = c2 ^ c4.rotate_left(1);
        let d4 = c3 ^ c0.rotate_left(1);

        let b00 = a00 ^ d0;
        let b10 = (a01 ^ d1).rotate_left(1);
        let b20 = (a02 ^ d2).rotate_left(62);
        let b05 = (a03 ^ d3).rotate_left(28);
        let b15 = (a04 ^ d4).rotate_left(27);

        let b16 = (a05 ^ d0).rotate_left(36);
        let b01 = (a06 ^ d1).rotate_left(44);
        let b11 = (a07 ^ d2).rotate_left(6);
        let b21 = (a08 ^ d3).rotate_left(55);
        let b06 = (a09 ^ d4).rotate_left(20);

        let b07 = (a10 ^ d0).rotate_left(3);
        let b17 = (a11 ^ d1).rotate_left(10);
        let b02 = (a12 ^ d2).rotate_left(43);
        let b12 = (a13 ^ d3).rotate_left(25);
        let b22 = (a14 ^ d4).rotate_left(39);

        let b23 = (a15 ^ d0).rotate_left(41);
        let b08 = (a16 ^ d1).rotate_left(45);
        let b18 = (a17 ^ d2).rotate_left(15);
        let b03 = (a18 ^ d3).rotate_left(21);
        let b13 = (a19 ^ d4).rotate_left(8);

        let b14 = (a20 ^ d0).rotate_left(18);
        let b24 = (a21 ^ d1).rotate_left(2);
        let b09 = (a22 ^ d2).rotate_left(61);
        let b19 = (a23 ^ d3).rotate_left(56);
        let b04 = (a24 ^ d4).rotate_left(14);

        a00 = chi1(b00, b01, b02) ^ rc;
        a01 = chi1(b01, b02, b03);
        a02 = chi1(b02, b03, b04);
        a03 = chi1(b03, b04, b00);
        a04 = chi1(b04, b00, b01);

        a05 = chi1(b05, b06, b07);
        a06 = chi1(b06, b07, b08);
        a07 = chi1(b07, b08, b09);
        a08 = chi1(b08, b09, b05);
        a09 = chi1(b09, b05, b06);

        a10 = chi1(b10, b11, b12);
        a11 = chi1(b11, b12, b13);
        a12 = chi1(b12, b13, b14);
        a13 = chi1(b13, b14, b10);
        a14 = chi1(b14, b10, b11);

        a15 = chi1(b15, b16, b17);
        a16 = chi1(b16, b17, b18);
        a17 = chi1(b17, b18, b19);
        a18 = chi1(b18, b19, b15);
        a19 = chi1(b19, b15, b16);

        a20 = chi1(b20, b21, b22);
        a21 = chi1(b21, b22, b23);
        a22 = chi1(b22, b23, b24);
        a23 = chi1(b23, b24, b20);
        a24 = chi1(b24, b20, b21);
    }

    s[0] = a00;
    s[1] = a01;
    s[2] = a02;
    s[3] = a03;
    s[4] = a04;
    s[5] = a05;
    s[6] = a06;
    s[7] = a07;
    s[8] = a08;
    s[9] = a09;
    s[10] = a10;
    s[11] = a11;
    s[12] = a12;
    s[13] = a13;
    s[14] = a14;
    s[15] = a15;
    s[16] = a16;
    s[17] = a17;
    s[18] = a18;
    s[19] = a19;
    s[20] = a20;
    s[21] = a21;
    s[22] = a22;
    s[23] = a23;
    s[24] = a24;
}

#[inline]
fn permute_pair(states: &mut [[u64; 25]; 2]) {
    #[cfg(feature = "prover")]
    if starkryoshka_prover_isa::keccak_pair(states, &RC) {
        return;
    }
    for state in states {
        keccak_f1600(state);
    }
}

#[inline]
fn absorb_pair(states: &mut [[u64; 25]; 2], blocks: &[[u8; RATE]; 2]) {
    for (state, block) in states.iter_mut().zip(blocks) {
        for (dst, chunk) in state[..RATE_WORDS].iter_mut().zip(block.as_chunks::<8>().0) {
            *dst ^= u64::from_le_bytes(*chunk);
        }
    }
    permute_pair(states);
}

#[inline]
fn extract_digest(state: &[u64; 25]) -> Digest {
    let mut out = [0u8; 32];
    for w in 0..4 {
        out[8 * w..8 * w + 8].copy_from_slice(&state[w].to_le_bytes());
    }
    out
}

fn node_block(tree_id: u8, parent_depth: u32, (left, right): (&Digest, &Digest)) -> [u8; RATE] {
    let mut block = [0u8; RATE];
    block[0] = Domain::Node as u8;
    block[1..5].copy_from_slice(&4u32.to_be_bytes());
    block[5..9].copy_from_slice(&1u32.to_be_bytes());
    block[9] = tree_id;
    block[10..14].copy_from_slice(&4u32.to_be_bytes());
    block[14..18].copy_from_slice(&parent_depth.to_be_bytes());
    block[18..22].copy_from_slice(&32u32.to_be_bytes());
    block[22..54].copy_from_slice(left);
    block[54..58].copy_from_slice(&32u32.to_be_bytes());
    block[58..90].copy_from_slice(right);
    block[90] = 0x01;
    block[RATE - 1] |= 0x80;
    block
}

/// Hash four Merkle internal nodes (`Domain::Node`, 90-byte single-block frame).
pub(crate) fn hash_nodes_x4(
    tree_id: u8,
    parent_depth: u32,
    pairs: [(&Digest, &Digest); 4],
) -> [Digest; 4] {
    let mut out = [[0; 32]; 4];
    for (pair, dst) in pairs
        .as_chunks::<2>()
        .0
        .iter()
        .zip(out.as_chunks_mut::<2>().0)
    {
        let mut states = [[0; 25]; 2];
        absorb_pair(
            &mut states,
            &pair.map(|p| node_block(tree_id, parent_depth, p)),
        );
        *dst = states.each_ref().map(extract_digest);
    }
    out
}

fn leaf_header(tree_id: u8, index: u64, payload_u32: u32) -> [u8; RATE] {
    let mut block = [0u8; RATE];
    block[0] = Domain::Leaf as u8;
    block[1..5].copy_from_slice(&3u32.to_be_bytes());
    block[5..9].copy_from_slice(&1u32.to_be_bytes());
    block[9] = tree_id;
    block[10..14].copy_from_slice(&8u32.to_be_bytes());
    block[14..22].copy_from_slice(&index.to_be_bytes());
    block[22..26].copy_from_slice(&payload_u32.to_be_bytes());
    block
}

/// Hash four equal-length Merkle field leaves, two frames at a time.
pub(crate) fn hash_field_leaves_x4<T: Element>(
    tree_id: u8,
    indices: [u64; 4],
    values: [&[T]; 4],
) -> Result<[Digest; 4], TranscriptError> {
    use crate::Hasher as _;
    let mut out = [[0; 32]; 4];
    for i in [0, 2] {
        let len = values[i].len();
        if len != values[i + 1].len() {
            for k in [i, i + 1] {
                out[k] = crate::Keccak256Hasher::hash_fields(
                    Domain::Leaf,
                    &[&[tree_id], &indices[k].to_be_bytes()],
                    values[k],
                )?;
            }
            continue;
        }
        let bytes = len
            .checked_mul(T::DEGREE * BASE_BYTES)
            .ok_or(TranscriptError::FrameOverflow)?;
        let bytes = u32::try_from(bytes).map_err(|_| TranscriptError::FrameOverflow)?;
        let mut blocks = [i, i + 1].map(|k| leaf_header(tree_id, indices[k], bytes));
        let mut states = [[0; 25]; 2];
        let mut pos = 26;
        for (&left, &right) in values[i].iter().zip(values[i + 1]) {
            for (x, y) in left.coefficients().iter().zip(right.coefficients()) {
                let words = [x.to_be_bytes(), y.to_be_bytes()];
                let take = (RATE - pos).min(8);
                for (block, word) in blocks.iter_mut().zip(words) {
                    block[pos..pos + take].copy_from_slice(&word[..take]);
                }
                pos += take;
                if pos == RATE {
                    absorb_pair(&mut states, &blocks);
                    pos = 8 - take;
                    for (block, word) in blocks.iter_mut().zip(words) {
                        block[..pos].copy_from_slice(&word[take..]);
                    }
                }
            }
        }
        for block in &mut blocks {
            block[pos..].fill(0);
            block[pos] = 1;
            block[RATE - 1] |= 0x80;
        }
        absorb_pair(&mut states, &blocks);
        out[i..i + 2].copy_from_slice(&states.each_ref().map(extract_digest));
    }
    Ok(out)
}

#[cfg(feature = "prover")]
#[inline]
fn leading_zeros_digest(state: &[u64; 25]) -> u32 {
    let mut total = 0u32;
    for &w in &state[..4] {
        let word = w.swap_bytes();
        total += word.leading_zeros();
        if word != 0 {
            break;
        }
    }
    total
}

/// Leading zero bits of a digest, most significant byte first.
#[cfg(feature = "prover")]
fn leading_zeros_bytes(digest: &[u8; 32]) -> u32 {
    let mut total = 0;
    for &byte in digest {
        total += byte.leading_zeros();
        if byte != 0 {
            break;
        }
    }
    total
}

/// Parallel deterministic Keccak-256 grinding returning the smallest valid nonce
/// from `first` on.
#[cfg(feature = "prover")]
pub(crate) fn grind_keccak(
    transcript_state: &Digest,
    round: u32,
    pow_bits: u32,
    first: u64,
) -> Result<(u64, Digest), TranscriptError> {
    use crate::Hasher as _;
    use core::sync::atomic::{AtomicU64, Ordering};
    use rayon::prelude::*;
    const CHUNK: u64 = 262_144;
    const SUB: u64 = 4_096;

    if pow_bits > 256 {
        return Err(TranscriptError::InvalidDifficulty);
    }

    if let Some(provider) = crate::grinding::GRINDER.get()
        && let Some(nonce) = provider.keccak(transcript_state, round, pow_bits, first)?
    {
        if nonce < first {
            return Err(TranscriptError::InvalidNonce);
        }
        let mut trial = crate::Transcript::<crate::Keccak256Hasher> {
            state: *transcript_state,
            suite: core::marker::PhantomData,
        };
        trial.verify_grinding(round, pow_bits, nonce)?;
        return Ok((nonce, trial.state()));
    }
    let mut base_block = [0u8; RATE];
    base_block[0] = Domain::Grind as u8;
    base_block[1..5].copy_from_slice(&3u32.to_be_bytes());
    base_block[5..9].copy_from_slice(&32u32.to_be_bytes());
    base_block[9..41].copy_from_slice(transcript_state);
    base_block[41..45].copy_from_slice(&4u32.to_be_bytes());
    base_block[45..49].copy_from_slice(&round.to_be_bytes());
    base_block[49..53].copy_from_slice(&8u32.to_be_bytes());
    base_block[61] = 0x01;
    base_block[RATE - 1] |= 0x80;

    let mut base_words = [0u64; RATE_WORDS];
    for w in 0..RATE_WORDS {
        let mut bytes = [0u8; 8];
        bytes.copy_from_slice(&base_block[8 * w..8 * w + 8]);
        base_words[w] = u64::from_le_bytes(bytes);
    }
    let w6_fixed = base_words[6] & 0x0000_00ff_ffff_ffff;
    let w7_fixed = base_words[7] & 0xffff_ff00_0000_0000;

    let mut lo = first;
    loop {
        let best = AtomicU64::new(u64::MAX);
        (0..CHUNK / SUB).into_par_iter().for_each(|sub| {
            let start = lo.saturating_add(sub * SUB);
            if start >= best.load(Ordering::Relaxed) {
                return;
            }
            let end = start.saturating_add(SUB);
            let mut n = start;
            while n < end {
                if n >= best.load(Ordering::Relaxed) {
                    return;
                }
                let mut states = [n, n + 1].map(|nonce| {
                    let mut st = [0u64; 25];
                    st[..RATE_WORDS].copy_from_slice(&base_words);
                    let word = nonce.swap_bytes();
                    st[6] = w6_fixed | (word << 40);
                    st[7] = w7_fixed | (word >> 24);
                    st
                });
                permute_pair(&mut states);
                for st in &states {
                    if n == end {
                        break;
                    }
                    if leading_zeros_digest(st) >= pow_bits {
                        best.fetch_min(n, Ordering::Relaxed);
                        return;
                    }
                    n += 1;
                }
            }
        });
        let found = best.load(Ordering::Relaxed);
        if found != u64::MAX {
            let digest = crate::Keccak256Hasher::hash(
                Domain::Grind,
                &[transcript_state, &round.to_be_bytes(), &found.to_be_bytes()],
            )?;
            return Ok((found, digest));
        }
        let Some(next) = lo.checked_add(CHUNK) else {
            // The scan stops below `u64::MAX`, which is also the sentinel.
            // The generic search includes it, so check it here.
            let last = u64::MAX;
            let digest = crate::Keccak256Hasher::hash(
                Domain::Grind,
                &[transcript_state, &round.to_be_bytes(), &last.to_be_bytes()],
            )?;
            if leading_zeros_bytes(&digest) >= pow_bits {
                return Ok((last, digest));
            }
            return Err(TranscriptError::NonceExhausted);
        };
        lo = next;
    }
}

#[test]
fn independent_states_match_scalar() {
    let mut pair = [[0; 25], core::array::from_fn(|i| !(i as u64))];
    for _ in 0..17 {
        let mut reference = pair;
        for state in &mut reference {
            keccak_f1600(state);
        }
        permute_pair(&mut pair);
        assert_eq!(pair, reference);
    }
}
