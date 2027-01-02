//! Fixed masks. The prover takes its randomness from the operating system, so two proofs of a statement differ, and with
//! them the length of every search for a grinding nonce. With `--cfg getrandom_backend="custom"` in `RUSTFLAGS`, every
//! draw gives the same bytes instead, which are also those of the layer `Seeded` in `interop/client.blood`. Then both
//! languages write the same proofs and do the same work. Inputs here are synthetic.
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};

static SEED: AtomicU64 = AtomicU64::new(0);
static STREAM: AtomicBool = AtomicBool::new(false);

/// Choose the bytes of the next draws. No effect with the backend of the operating system.
pub fn set(seed: u64) {
    SEED.store(seed, Ordering::Relaxed);
    STREAM.store(false, Ordering::Relaxed);
}

/// As [`set`], but each draw continues where the last one stopped. For masks that one thread draws one by one.
#[cfg(feature = "witness")]
pub fn stream(seed: u64) {
    SEED.store(seed, Ordering::Relaxed);
    STREAM.store(true, Ordering::Relaxed);
}

#[cfg(getrandom_backend = "custom")]
#[unsafe(no_mangle)]
unsafe extern "Rust" fn __getrandom_v03_custom(
    dest: *mut u8,
    len: usize,
) -> Result<(), getrandom::Error> {
    let mut state = SEED.load(Ordering::Relaxed);
    for i in 0..len {
        // SAFETY: the caller passes `len` writable bytes.
        unsafe { dest.add(i).write(split_mix(&mut state) as u8) };
    }
    if STREAM.load(Ordering::Relaxed) {
        SEED.store(state, Ordering::Relaxed);
    }
    Ok(())
}

pub fn split_mix(state: &mut u64) -> u64 {
    *state = state.wrapping_add(0x9e37_79b9_7f4a_7c15);
    let z = (*state ^ (*state >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    let z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    z ^ (z >> 31)
}
