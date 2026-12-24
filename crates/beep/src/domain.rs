//! Deterministic public random evaluation domains.
//!
//! Point `i` of round `r` is the first eight bytes, big-endian, of
//! `keccak256("starkryoshka/beep/domain/v1" || r || i)` with `i` as eight
//! big-endian bytes, reduced modulo `p`. The test suite checks that both
//! production domains have no repeated point.
use starkryoshka_field::Fp;
use tiny_keccak::{Hasher as _, Keccak};

/// Domain separation tag of the evaluation points.
pub const TAG: &[u8; 27] = b"starkryoshka/beep/domain/v1";

/// Point `index` of the round-`round` evaluation domain.
#[must_use]
pub fn point(round: u8, index: u64) -> Fp {
    let mut k = Keccak::v256();
    k.update(TAG);
    k.update(&[round]);
    k.update(&index.to_be_bytes());
    let mut out = [0u8; 32];
    k.finalize(&mut out);
    let mut word = [0u8; 8];
    word.copy_from_slice(&out[..8]);
    Fp::from_u64(u64::from_be_bytes(word))
}
