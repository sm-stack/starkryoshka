//! Micro-benchmarks. `interop/bench.blood` runs the same work under the same names.
use starkryoshka_field::{DifPlan, Ef, Fp, ntt_in_place, packed};
use starkryoshka_merkle::{
    MerkleTree,
    quaternary::{Poseidon2Merkle4, leaf_x4},
};
use starkryoshka_prover_isa as isa;
use starkryoshka_transcript::{
    Hasher, Keccak256Hasher, Transcript,
    poseidon2::{Poseidon2, StageATranscript},
    protocol::Coins,
};
use std::{hint::black_box, time::Instant};

/// Best of `runs` timings, in nanoseconds per operation. The argument after `bench`, if any,
/// selects the benchmarks with that text in their name.
fn time<S>(
    name: &str,
    runs: u32,
    ops: u64,
    mut setup: impl FnMut() -> S,
    mut work: impl FnMut(&mut S),
) {
    if std::env::args()
        .nth(2)
        .is_some_and(|part| !name.contains(&part))
    {
        return;
    }
    let mut best = u128::MAX;
    for _ in 0..runs {
        let mut state = setup();
        let start = Instant::now();
        work(&mut state);
        best = best.min(start.elapsed().as_nanos());
        black_box(&state);
    }
    println!("{name} {:.3}", best as f64 / ops as f64);
}

fn base(n: u64) -> Vec<Fp> {
    (0..n)
        .map(|i| Fp::from_u64(i.wrapping_mul(0x9e37_79b9_7f4a_7c15)))
        .collect()
}
fn cubic(n: u64) -> Vec<Ef> {
    base(3 * n)
        .as_chunks::<3>()
        .0
        .iter()
        .map(|&c| Ef(c))
        .collect()
}

fn words(n: u64) -> Vec<u64> {
    (0..n)
        .map(|i| i.wrapping_mul(0x9e37_79b9_7f4a_7c15))
        .collect()
}

pub fn run() {
    field_benches();
    isa_benches();
    hash_benches();
    pool_benches();
}

fn isa_benches() {
    let twist = black_box(0x1234_5678_9abc_def1);
    time(
        "butterfly_pmull_64k",
        9,
        1 << 15,
        || (words(1 << 15), words(1 << 15)),
        |(lo, hi)| {
            assert!(black_box(isa::butterfly_pmull(lo, hi, twist)));
        },
    );
    time(
        "cubic_wide_chain",
        5,
        5_000_000,
        || [twist, 3, 5],
        |a| {
            for _ in 0..5_000_000 {
                *a = isa::Wide::product(*a, [7, twist, 11]).reduce();
            }
        },
    );
}

fn hash_benches() {
    let three = black_box(Fp::from_u64(3));
    time(
        "poseidon2_x1",
        5,
        200_000,
        || [three; 16],
        |s| {
            for _ in 0..200_000 {
                Poseidon2::permute(s);
            }
        },
    );
    time(
        "poseidon2_x4",
        5,
        400_000,
        || [[three; 4]; 16],
        |s| {
            for _ in 0..100_000 {
                Poseidon2::permute_x4(s);
            }
        },
    );
    time(
        "poseidon2_x8",
        5,
        800_000,
        || [[three; 8]; 16],
        |s| {
            for _ in 0..100_000 {
                let out = Poseidon2::permute_x8::<0>(s);
                s[..4].copy_from_slice(&out);
            }
        },
    );
    let message = vec![7u8; 1 << 20];
    time(
        "keccak256_1mib_per_byte",
        5,
        1 << 20,
        || 0u8,
        |x| {
            let mut h = Keccak256Hasher::default();
            h.update(&message);
            *x = h.finalize()[0];
        },
    );
    time(
        "keccak_nodes_x4",
        5,
        400_000,
        || [[black_box(5u8); 32]; 8],
        |s| {
            for _ in 0..100_000 {
                let pairs = [
                    (&s[0], &s[1]),
                    (&s[2], &s[3]),
                    (&s[4], &s[5]),
                    (&s[6], &s[7]),
                ];
                let out = Keccak256Hasher::hash_nodes_x4(1, 3, pairs).unwrap();
                s[..4].copy_from_slice(&out);
            }
        },
    );
    time(
        "transcript_absorb_ef",
        5,
        200_000,
        || [0u8; 32],
        |s| {
            let mut t = Transcript::<Keccak256Hasher>::init(0, 0, *s, *s, b"bench").unwrap();
            for i in 0..200_000 {
                t.absorb_field(b"x", i, Ef::ONE).unwrap();
            }
            *s = t.state();
        },
    );
}

fn pool_benches() {
    time(
        "grind_keccak_20",
        3,
        1,
        || [0u8; 32],
        |s| {
            let mut t = Transcript::<Keccak256Hasher>::init(0, 0, *s, *s, b"bench").unwrap();
            black_box(t.grind(0, 20).unwrap());
        },
    );
    time(
        "grind_stage_a_20",
        3,
        1,
        || [Fp::ZERO; 4],
        |s| {
            black_box(StageATranscript::new(*s).grind(0, 20).unwrap());
        },
    );
    let rows = base(1 << 20);
    time(
        "leaf_x4_16_lanes",
        5,
        1 << 16,
        || 0u64,
        |x| {
            for r in rows.chunks_exact(64) {
                let d =
                    leaf_x4([0, 1, 2, 3], [&r[..16], &r[16..32], &r[32..48], &r[48..]]).unwrap();
                *x ^= d[0][0].as_u64();
            }
        },
    );
    let keccak: Vec<[u8; 32]> = (0..1u64 << 18).map(|i| [i as u8; 32]).collect();
    time(
        "merkle_keccak_2e18",
        5,
        1 << 18,
        || (),
        |()| {
            black_box(
                MerkleTree::<Keccak256Hasher>::from_leaf_digests(1, &keccak)
                    .unwrap()
                    .root(),
            );
        },
    );
    let algebraic: Vec<[Fp; 4]> = (0..1u64 << 18).map(|i| [Fp::from_u64(i); 4]).collect();
    time(
        "merkle_poseidon2_4e9",
        5,
        1 << 18,
        || (),
        |()| {
            black_box(Poseidon2Merkle4::build(algebraic.clone()).unwrap().root());
        },
    );
}

fn field_benches() {
    let x = black_box(Fp::from_u64(42));
    time(
        "fp_mul_chain",
        5,
        20_000_000,
        || x,
        |a| {
            for _ in 0..20_000_000 {
                *a *= x;
            }
        },
    );
    let y = black_box(Ef([Fp::ONE, Fp::TWO, Fp::MINUS_ONE]));
    time(
        "ef_mul_chain",
        5,
        10_000_000,
        || y,
        |a| {
            for _ in 0..10_000_000 {
                *a *= y;
            }
        },
    );
    time(
        "fp_batch_inv_64k",
        5,
        1 << 16,
        || (base(1 << 16), vec![Fp::ZERO; 1 << 16]),
        |(v, s)| {
            v[0] = Fp::ONE;
            Fp::batch_inv_in_place(v, s).unwrap();
        },
    );
    time(
        "ntt_fp_2e20",
        5,
        20 << 19,
        || base(1 << 20),
        |v| ntt_in_place(v).unwrap(),
    );
    let plan = DifPlan::new(20).unwrap();
    time(
        "dif_plan_fp_2e20",
        7,
        20 << 19,
        || base(1 << 20),
        |v| plan.transform_bit_reversed(v).unwrap(),
    );
    let plan = DifPlan::new(18).unwrap();
    time(
        "dif_plan_ef_2e18",
        7,
        18 << 17,
        || cubic(1 << 18),
        |v| plan.transform_bit_reversed(v).unwrap(),
    );
    time(
        "fold_ef_2e20",
        7,
        1 << 19,
        || cubic(1 << 20),
        |v| packed::fold_in_place(v, y),
    );
}
