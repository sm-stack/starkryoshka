use super::{
    prover::{KeccakBatch, build, masked},
    *,
};
use alloc::vec;
use rand_chacha::{ChaCha12Rng, rand_core::SeedableRng};
use starkryoshka_leanpcs::{
    HashSuite, PcsError, Poseidon2Goldilocks, Poseidon2Rate4, Shake256_320,
};
use starkryoshka_leanvm_verifier::count::{self, Op};
use std::{println, time::Instant};
fn sample(depth: usize) -> Secret {
    Secret {
        secret: [42; 32],
        siblings: (0..depth).map(|i| [i.to_le_bytes()[0]; 32]).collect(),
        path_bits: (0..depth).map(|i| i % 3 == 0).collect(),
    }
}
#[test]
fn permutation_and_membership() -> OptionResult {
    for depth in 0..=32 {
        let mut w = sample(depth);
        for mode in [KeccakMode::Keccak256, KeccakMode::Shake256_320] {
            let s = GkrKeccakMembership::statement(mode, &w).ok_or("statement")?;
            let b = KeccakBatch::membership(&s, &w).ok_or("membership")?;
            for (mut a, d) in b.states[0].iter().copied().zip(b.outputs()) {
                tiny_keccak::keccakf(&mut a);
                assert_eq!(&a, d);
            }
            assert_eq!(
                words(s.root),
                b.outputs()[if depth == 0 { 0 } else { depth + 1 }][..4]
            );
            assert_eq!(words(s.nullifier), b.outputs()[1][..4]);
            w.secret[0] ^= 1;
            assert!(KeccakBatch::membership(&s, &w).is_none());
            w.secret[0] ^= 1;
            if depth > 0 {
                w.siblings[0][1] ^= 1;
                assert!(KeccakBatch::membership(&s, &w).is_none());
                w.siblings[0][1] ^= 1;
                w.path_bits[0] ^= true;
                assert!(KeccakBatch::membership(&s, &w).is_none());
                w.path_bits[0] ^= true;
            }
        }
        w.path_bits.push(false);
        assert!(GkrKeccakMembership::statement(KeccakMode::Keccak256, &w).is_none());
    }
    assert!(GkrKeccakMembership::statement(KeccakMode::Keccak256, &sample(33)).is_none());
    Ok(())
}
type OptionResult = Result<(), &'static str>;
fn check_payload<H: HashSuite>(proof: &Proof<H>) -> Result<(), PcsError> {
    // d5eebb0, seed [7; 32]. Pin all payload components independently
    // of verifier acceptance, including the first valid grinding nonces.
    use starkryoshka_leanpcs::Duplex;
    let mut bytes = Vec::new();
    for root in proof.roots {
        bytes.extend_from_slice(H::Sponge::encode(root).as_ref());
    }
    for x in &proof.stream {
        for limb in x.limbs() {
            bytes.extend(limb.to_le_bytes());
        }
    }
    for opening in &proof.openings {
        bytes.extend(opening);
    }
    let pin = match H::LOG_INV_RATE {
        1 => [
            220, 196, 220, 149, 133, 91, 126, 162, 10, 18, 89, 119, 136, 10, 248, 111, 37, 182,
            143, 53, 36, 38, 64, 95, 177, 5, 64, 179, 233, 35, 52, 56, 15, 121, 235, 192, 86, 118,
            11, 85,
        ],
        2 => [
            30, 243, 64, 56, 32, 181, 180, 209, 223, 216, 168, 67, 134, 249, 162, 49, 160, 150,
            154, 250, 161, 237, 14, 237, 186, 246, 142, 136, 192, 50, 28, 246, 124, 109, 82, 89, 1,
            171, 163, 54,
        ],
        4 => [
            191, 29, 14, 27, 191, 116, 102, 88, 8, 43, 110, 27, 71, 116, 186, 90, 7, 197, 188, 142,
            183, 162, 201, 42, 139, 32, 202, 181, 23, 167, 92, 105, 224, 94, 133, 1, 217, 188, 79,
            188,
        ],
        _ => return Err(PcsError::CommittedSize),
    };
    assert_eq!(starkryoshka_leanpcs::shake320(&bytes), pin);

    Ok(())
}

fn exercise<H: HashSuite>(depth: usize, mode: KeccakMode, measure: bool) -> Result<(), PcsError> {
    let w = sample(depth);
    let s = GkrKeccakMembership::statement(mode, &w).ok_or(PcsError::CommittedSize)?;
    let start = Instant::now();
    let batch = KeccakBatch::membership(&s, &w).ok_or(PcsError::CommittedSize)?;
    let trace = Instant::now();
    let mut marks = Vec::new();
    let mut proof = build::<H>(&s, &batch, [7; 32], || marks.push(Instant::now()))?;
    let done = Instant::now();
    verify(&s, &proof)?;
    let verified = Instant::now();
    if depth == 32 && mode == KeccakMode::Keccak256 {
        check_payload(&proof)?;
    }
    if measure {
        count::enable();
        count::take();
        verify(&s, &proof)?;
        let ops = count::take();
        println!(
            "EXPERIMENTAL {:?} threads={} trace={:?} layout={:?} commits={:?} reduction={:?} open={:?} total={:?} verify={:?} stream={} W_bytes={} M_bytes={} roots={} E_mul={} sponge={} leaf={} node={}",
            core::any::type_name::<H>(),
            rayon::current_num_threads(),
            trace - start,
            marks[0] - trace,
            marks[1] - marks[0],
            marks[2] - marks[1],
            done - marks[2],
            done - start,
            verified - done,
            proof.stream.len() * 24,
            proof.openings[0].len(),
            proof.openings[1].len(),
            2 * <H::Sponge as starkryoshka_leanpcs::Duplex>::ROOT_BYTES,
            ops[Op::EMul as usize],
            ops[Op::Poseidon2Sponge as usize],
            ops[Op::Poseidon2Leaf as usize],
            ops[Op::Poseidon2Node as usize]
        );
    }
    if depth == 4 {
        let len = proof.stream.len();
        for i in [0, 1, 25, len - 100, len - 30, len - 1] {
            proof.stream[i] += E::ONE;
            assert!(verify(&s, &proof).is_err());
            proof.stream[i] += E::ONE;
        }
        for nullifier in [false, true] {
            let mut bad = s;
            if nullifier {
                bad.nullifier[0] ^= 1;
            } else {
                bad.root[0] ^= 1;
            }
            assert!(verify(&bad, &proof).is_err());
        }
        for i in 0..2 {
            proof.openings[i][0] ^= 1;
            assert!(verify(&s, &proof).is_err());
            proof.openings[i][0] ^= 1;
        }
        proof.stream.push(E::ZERO);
        assert!(verify(&s, &proof).is_err());
    }
    Ok(())
}
#[test]
fn suite_matrix() -> Result<(), PcsError> {
    for depth in [0, 4, 32] {
        for mode in [KeccakMode::Keccak256, KeccakMode::Shake256_320] {
            exercise::<Poseidon2Rate4>(depth, mode, false)?;
            exercise::<Poseidon2Goldilocks>(depth, mode, false)?;
            exercise::<Shake256_320>(depth, mode, false)?;
        }
    }
    Ok(())
}
#[test]
#[ignore = "run in isolation for process-wide operation counters"]
fn benchmark() -> Result<(), PcsError> {
    let mode = KeccakMode::Keccak256;
    match std::env::var("BENCH_SUITE").as_deref() {
        Ok("rate4") | Err(_) => exercise::<Poseidon2Rate4>(32, mode, true),
        Ok("rate16") => exercise::<Poseidon2Goldilocks>(32, mode, true),
        Ok("shake") => exercise::<Shake256_320>(32, mode, true),
        _ => Err(PcsError::CommittedSize),
    }
}

#[test]
fn changed_witness_table_is_rejected() -> Result<(), PcsError> {
    let w = sample(4);
    let s =
        GkrKeccakMembership::statement(KeccakMode::Keccak256, &w).ok_or(PcsError::CommittedSize)?;
    let mut batch = KeccakBatch::membership(&s, &w).ok_or(PcsError::CommittedSize)?;
    for (j, l) in [(0, 4), (2, 25), (3, 8), (1, 26), (3, 16)] {
        batch.table[j][l] ^= 1;
        assert!(build::<Poseidon2Rate4>(&s, &batch, [13; 32], || {}).is_err());
        batch.table[j][l] ^= 1;
    }
    Ok(())
}

#[test]
fn full_layout_support() {
    for m in 14..=17 {
        let half = 1 << (m - 5);
        let a = masked(vec![1; 1 << m], &mut ChaCha12Rng::from_seed([1; 32]));
        let b = masked(vec![1; 1 << m], &mut ChaCha12Rng::from_seed([2; 32]));
        for lane in 0..64 {
            let k = lane * 2 * half;
            assert_ne!(a[k..k + half], b[k..k + half]);
            if lane % 2 == 0 {
                assert_eq!(a[k + half..k + 2 * half], b[k + half..k + 2 * half]);
            } else {
                assert_ne!(a[k + half..k + 2 * half], b[k + half..k + 2 * half]);
            }
        }
    }
}

#[test]
fn encoded_first_block_changes() {
    use starkryoshka_leanpcs::LeafOrder;
    use starkryoshka_leanvm_verifier::opening::encode_rows;
    for (m, rate, order) in [17, 15].into_iter().flat_map(|m| {
        [
            (m, Poseidon2Rate4::LOG_INV_RATE, Poseidon2Rate4::LEAF_ORDER),
            (
                m,
                Poseidon2Goldilocks::LOG_INV_RATE,
                Poseidon2Goldilocks::LEAF_ORDER,
            ),
        ]
    }) {
        assert_eq!(order, LeafOrder::Ascending);
        let count = 1 << (m - 4);
        let tables =
            [5, 8].map(|seed| masked(vec![0; 1 << m], &mut ChaCha12Rng::from_seed([seed; 32])));
        // Encode the difference. Checking all rows covers every query set.
        let mut delta = vec![0; 64 * count];
        for (i, row) in delta.as_chunks_mut::<64>().0.iter_mut().enumerate() {
            for (j, v) in row.iter_mut().enumerate() {
                let k = order.lane(j, 64) * count + i;
                *v = tables[0][k] ^ tables[1][k];
            }
        }
        for coset in 0..1 << rate {
            let mut rows = delta.clone();
            encode_rows(&mut rows, 64, m - 4, coset);
            assert!(
                rows.as_chunks::<64>()
                    .0
                    .iter()
                    .all(|row| !row[..9].contains(&0))
            );
        }
    }
}

#[test]
fn fresh_randomness() -> Result<(), prover::Error> {
    let w = sample(0);
    let s =
        GkrKeccakMembership::statement(KeccakMode::Keccak256, &w).ok_or(prover::Error::Witness)?;
    let a = prover::prove::<Poseidon2Rate4>(&s, &w)?;
    let b = prover::prove::<Poseidon2Rate4>(&s, &w)?;
    for proof in [&a, &b] {
        verify(&s, proof).map_err(prover::Error::Protocol)?;
    }
    assert!(a.roots.iter().zip(&b.roots).all(|(x, y)| x != y));
    assert!(a.stream.iter().zip(&b.stream).all(|(x, y)| x != y));
    Ok(())
}
