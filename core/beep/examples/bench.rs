//! Production BEEP timing on a random table.
use starkryoshka_beep::{COINS, Committed, DEEP_BYTES, FINAL, Params, SIZE, read_deep, verify};
use starkryoshka_field::{Ef, Fp};
use starkryoshka_transcript::{Keccak256Hasher as K, Transcript};
use std::time::Instant;

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let mut state = 1u64;
    let mut next = || {
        state = state
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        Fp::from_u64(state)
    };
    let table: Vec<Fp> = (0..SIZE).map(|_| next()).collect();
    let weights: Vec<Ef> = (0..SIZE).map(|_| Ef([next(), next(), next()])).collect();
    let claim: Ef = table.iter().zip(&weights).map(|(&x, &w)| w * x).sum();
    let params = Params {
        domain_log: [22, 21],
        queries: [14, 10],
        work: [22, 21],
    };
    let t0 = Instant::now();
    let committed = Committed::<K>::new(params, &table)?;
    let commit = t0.elapsed();
    let mut prover = Transcript::<K>::init_with_mode(0, 0, 0, [1; 32], [0; 32], b"bench")?;
    let (deep, deep_bytes) = committed.deep(&mut prover)?;
    let t1 = Instant::now();
    let proof = committed.open(&mut prover, &deep, &weights, claim)?;
    let open = t1.elapsed();
    println!(
        "commit {commit:?} open {open:?} deep {} B body {} B",
        deep_bytes.len(),
        proof.len()
    );
    let t2 = Instant::now();
    let mut verifier = Transcript::<K>::init_with_mode(0, 0, 0, [1; 32], [0; 32], b"bench")?;
    let bytes: &[u8; DEEP_BYTES] = deep_bytes.as_slice().try_into()?;
    let d = read_deep(&mut verifier, bytes)?;
    verify(
        &params,
        &mut verifier,
        &committed.root(),
        &d,
        claim,
        &proof,
        |coins: &[Ef; COINS], poly: &[Ef; FINAL]| {
            let lo: [Ef; 5] = core::array::from_fn(|i| coins[i]);
            let hi: [Ef; 5] = core::array::from_fn(|i| coins[5 + i]);
            let (e0, e1) = (
                starkryoshka_beep::eq_table(&lo),
                starkryoshka_beep::eq_table(&hi),
            );
            Ok(weights
                .iter()
                .enumerate()
                .map(|(t, &w)| w * e0[t % 32] * e1[(t / 32) % 32] * poly[t >> 10])
                .sum())
        },
    )?;
    println!("verify {:?} (dense fold)", t2.elapsed());
    Ok(())
}
