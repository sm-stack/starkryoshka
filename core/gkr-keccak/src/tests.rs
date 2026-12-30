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
    // V2, seed [7; 32]. Pin all payload components independently
    // of verifier acceptance, including the first valid grinding nonces.
    use starkryoshka_leanpcs::Duplex;
    let mut bytes = Vec::new();
    bytes.extend_from_slice(H::Sponge::encode(proof.root).as_ref());
    for x in &proof.stream {
        for limb in x.limbs() {
            bytes.extend(limb.to_le_bytes());
        }
    }
    bytes.extend_from_slice(&proof.opening);
    let pin = match H::LOG_INV_RATE {
        2 => [
            14, 71, 67, 167, 213, 8, 183, 43, 93, 251, 119, 181, 162, 149, 108, 144, 122, 167, 145,
            47, 131, 19, 191, 239, 218, 2, 62, 23, 191, 59, 109, 101, 152, 223, 110, 73, 186, 197,
            201, 180,
        ],
        1 => [
            156, 186, 46, 165, 80, 244, 75, 18, 185, 33, 140, 3, 203, 41, 118, 101, 192, 187, 155,
            139, 51, 67, 96, 30, 80, 6, 178, 80, 165, 129, 133, 111, 218, 149, 116, 70, 19, 129,
            207, 195,
        ],
        4 => [
            129, 70, 227, 180, 122, 123, 31, 254, 98, 58, 110, 217, 74, 91, 87, 94, 229, 111, 7,
            106, 253, 149, 91, 25, 227, 107, 72, 26, 14, 130, 213, 190, 21, 183, 142, 82, 226, 141,
            153, 11,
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
            "EXPERIMENTAL {:?} threads={} trace={:?} layout={:?} commits={:?} reduction={:?} open={:?} total={:?} verify={:?} stream={} opening={} root={} E_mul={} sponge={} leaf={} node={}",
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
            proof.opening.len(),
            <H::Sponge as starkryoshka_leanpcs::Duplex>::ROOT_BYTES,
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
        {
            proof.opening[0] ^= 1;
            assert!(verify(&s, &proof).is_err());
            proof.opening[0] ^= 1;
        }
        let original = proof.root;
        proof.root =
            <H::Sponge as starkryoshka_leanpcs::Duplex>::leaf(&[starkryoshka_leanpcs::K::ZERO; 64]);
        assert!(verify(&s, &proof).is_err());
        proof.root = original;
        proof.stream.push(E::ZERO);
        assert_eq!(verify(&s, &proof), Err(PcsError::ProofNotConsumed));
        proof.stream.truncate(len - 1);
        assert_eq!(verify(&s, &proof), Err(PcsError::ProofExhausted));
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
    for (m, rate, order) in [14, 15].into_iter().flat_map(|m| {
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
    assert_ne!(a.root, b.root);
    assert!(a.stream.iter().zip(&b.stream).all(|(x, y)| x != y));
    Ok(())
}
