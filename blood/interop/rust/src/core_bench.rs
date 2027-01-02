//! WHIR, BEEP and the membership proof. `interop/core_bench.blood` runs the same work under the same names. Times are
//! milliseconds.
use crate::{
    bench::{self, time},
    entropy,
};
use starkryoshka_beep::{self as beep, Committed as Table, Params, recursive};
use starkryoshka_field::{Ef, Fp};
use starkryoshka_leanpcs::{Duplex, Poseidon2Goldilocks, Poseidon2Rate4, Shake256_320};
use starkryoshka_membership::{
    Index, prove, statement::Secret, v5z::transcript::AppSuite, verify,
};
use starkryoshka_transcript::{Keccak256Hasher as K, Transcript};
use starkryoshka_whir::{
    Claim, Committed, DUAL_N22, StageA, Statement, Tensor, WhirParams, WhirVerifier, WrapMode,
    evaluate,
};
use std::{hint::black_box, time::Instant};

const MS: u64 = 1_000_000;

fn selected(prefix: &str, parts: &[&str]) -> bool {
    parts.iter().any(|p| bench::selected(&format!("{prefix}_{p}")))
}

pub fn run() {
    for n in [16, 18, 20] {
        whir_keccak(n);
        whir_stage_a(n);
    }
    whir_dual();
    beep_rows::<5, 10>("beep_rows32");
    beep_rows::<6, 11>("beep_rows64");
    beep_recursive();
    for (log, depth) in [(18, 0), (19, 1), (20, 7)] {
        membership::<Poseidon2Rate4>("rate4", log, depth);
        membership::<Poseidon2Goldilocks>("rate16", log, depth);
        membership::<Shake256_320>("shake", log, depth);
    }
}

struct Lcg(u64);
impl Lcg {
    fn fp(&mut self) -> Fp {
        self.0 = self
            .0
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        Fp::from_u64(self.0)
    }
    fn ef(&mut self) -> Ef {
        Ef([self.fp(), self.fp(), self.fp()])
    }
    fn bases(&mut self, n: usize) -> Vec<Fp> {
        (0..n).map(|_| self.fp()).collect()
    }
    fn cubics(&mut self, n: usize) -> Vec<Ef> {
        (0..n).map(|_| self.ef()).collect()
    }
}
fn inner(table: &[Fp], weights: &[Ef]) -> Ef {
    table.iter().zip(weights).map(|(&x, &w)| w * x).sum()
}
fn eq_table(point: &[Ef]) -> Vec<Ef> {
    let mut eq = vec![Ef::ONE];
    for &c in point {
        let high: Vec<Ef> = eq.iter().map(|&x| x * c).collect();
        for (x, &h) in eq.iter_mut().zip(&high) {
            *x -= h;
        }
        eq.extend(high);
    }
    eq
}

/// Rate 1/4 with the query counts of the production schedules, as far as one table admits them.
fn schedule(n: u32) -> WhirParams<'static> {
    let m = if n < 18 { 2 } else { 3 };
    WhirParams {
        log_degree: n,
        log_inv_rate: 2,
        folding_factors: &[4; 3][..m],
        domain_shrink: &[2; 3][..m],
        num_queries: &[64, 62, 41][..m],
        grinding_bits_queries: &[16; 3][..m],
        num_ood_samples: &[1; 2][..m - 1],
        batch_size: 1,
        constraint_degree: 3,
        hash_size_bits: 256,
        wrap_mode: WrapMode::NonZk,
        frontier_depth: 0,
        min_zk_blinding_dof: 0,
    }
}
fn rounds(n: u32) -> u32 {
    if n < 20 { 5 } else { 3 }
}

/// The trait of the two backends is private.
macro_rules! whir_benches {
    ($run:ident, $name:literal, $suite:ty, $context:expr) => {
        fn $run(n: u32) {
            let prefix = format!("whir_{}_{n}", $name);
            if !selected(&prefix, &["commit", "prove", "verify", "bytes"]) {
                return;
            }
            let name = |what: &str| format!("{prefix}_{what}");
            let (p, mut rng) = (schedule(n), Lcg(1));
            let (table, point) = (rng.bases(1 << n), rng.cubics(n as usize));
            let claims = [Claim {
                point: &point,
                value: evaluate(&table, &point).unwrap(),
                setup: Ef::ZERO,
            }];
            let commit = || Committed::<$suite>::new(p, &table, None).unwrap();
            time(&name("commit"), rounds(n), MS, || (), |()| {
                black_box(commit().roots());
            });
            time(&name("prove"), rounds(n), MS, || Some(commit()), |c| {
                black_box(c.take().unwrap().prove($context, &claims).unwrap().encode());
            });
            let c = commit();
            let (witness_root, setup_root) = c.roots();
            let proof = c.prove($context, &claims).unwrap().encode();
            let s = Statement {
                context: $context,
                setup_root,
                witness_root,
                claims: &claims,
                linear: None,
            };
            time(&name("verify"), 50, MS, || (), |()| {
                WhirVerifier::<$suite>::verify(p, s, None, black_box(&proof)).unwrap();
            });
            println!("{} {}", name("bytes"), proof.len());
        }
    };
}
whir_benches!(whir_keccak, "keccak", K, [7; 32]);
whir_benches!(whir_stage_a, "stage_a", StageA, [Fp::ONE; 4]);

/// The production schedule of one opening of two tables of `2^22` elements.
fn whir_dual() {
    let prefix = "whir_dual_22";
    if !selected(prefix, &["commit", "prove", "verify", "bytes"]) {
        return;
    }
    let name = |what: &str| format!("{prefix}_{what}");
    let (p, mut rng, context) = (DUAL_N22, Lcg(1), [Fp::ONE; 4]);
    let (table, setup, point) = (rng.bases(1 << 22), rng.bases(1 << 22), rng.cubics(22));
    let terms = [Tensor {
        rows: eq_table(&point[..11]).into(),
        cols: eq_table(&point[11..]),
    }];
    let first = [table[0], setup[0]].map(Ef::from_base);
    let value = [&table, &setup].map(|t| evaluate(t, &point).unwrap());
    let commit = || Committed::<StageA>::new(p, &table, Some(&setup)).unwrap();
    time(&name("commit"), 2, MS, || (), |()| {
        black_box(commit().roots());
    });
    let prove = |c: Committed<StageA>| {
        c.prove_direct_dual(context, &terms, first[0], first[1], value[0], value[1])
            .unwrap()
            .encode()
    };
    time(&name("prove"), 2, MS, || Some(commit()), |c| {
        black_box(prove(c.take().unwrap()));
    });
    let c = commit();
    let (witness, fixed) = c.roots();
    let proof = prove(c);
    time(&name("verify"), 50, MS, || (), |()| {
        WhirVerifier::<StageA>::verify_direct_dual(
            p,
            context,
            witness,
            fixed,
            first[0],
            first[1],
            value[0],
            value[1],
            black_box(&proof),
            |coins, poly| {
                let (bound, rest) = point.split_at(coins.len());
                let low: Ef = bound
                    .iter()
                    .zip(coins)
                    .map(|(&r, &c)| (Ef::ONE - r) * (Ef::ONE - c) + r * c)
                    .product();
                let high: Ef = eq_table(rest).iter().zip(poly).map(|(&a, &b)| a * b).sum();
                Ok(low * high)
            },
        )
        .unwrap();
    });
    println!("{} {}", name("bytes"), proof.len());
}

fn beep_rows<const K0: usize, const C: usize>(prefix: &str) {
    if !selected(prefix, &["commit", "prove", "verify", "bytes"]) {
        return;
    }
    let name = |what: &str| format!("{prefix}_{what}");
    let params = Params {
        domain_log: [22, 21],
        queries: [14, 10],
        work: [22, 21],
    };
    let mut rng = Lcg(1);
    let (table, weights) = (rng.bases(beep::WIDTH0 << K0), rng.cubics(beep::WIDTH0 << K0));
    let claim = inner(&table, &weights);
    // Also computes the points of both domains, which the crate keeps.
    let c = Table::<K, K0>::new(params, &table).unwrap();
    let start = || Transcript::<K>::init_with_mode(0, 0, 0, [1; 32], c.root(), b"bench").unwrap();
    let prove = || {
        let mut t = start();
        let (deep, answers) = c.deep(&mut t).unwrap();
        (answers, c.open(&mut t, &deep, &weights, claim).unwrap())
    };
    let (answers, proof) = prove();
    time(&name("commit"), 2, MS, || (), |()| {
        black_box(Table::<K, K0>::new(params, &table).unwrap().root());
    });
    time(&name("prove"), 2, MS, || (), |()| {
        black_box(prove());
    });
    // The weights of a caller are structured, so their projection is not timed.
    let mut folded = Ef::ZERO;
    let mut check = |known: Option<Ef>| {
        let mut t = start();
        let deep =
            beep::read_deep_rows::<K, K0>(&mut t, answers.as_slice().try_into().unwrap()).unwrap();
        beep::verify_rows::<K, K0, C>(
            &params,
            &mut t,
            &c.root(),
            &deep,
            claim,
            black_box(&proof),
            |coins, poly| {
                folded = known.unwrap_or_else(|| {
                    let eq = eq_table(coins);
                    weights
                        .chunks(eq.len())
                        .zip(poly)
                        .map(|(w, &p)| p * w.iter().zip(&eq).map(|(&a, &b)| a * b).sum::<Ef>())
                        .sum()
                });
                Ok(folded)
            },
        )
        .unwrap();
        folded
    };
    let known = check(None);
    time(&name("verify"), 50, MS, || (), |()| {
        black_box(check(Some(known)));
    });
    println!("{} {}", name("bytes"), answers.len() + proof.len());
}

fn beep_recursive() {
    let prefix = "beep_recursive";
    if !selected(prefix, &["commit", "prove"]) {
        return;
    }
    let name = |what: &str| format!("{prefix}_{what}");
    let (mut rng, n) = (Lcg(1), 1 << recursive::N);
    let (table, weights) = (rng.bases(n), rng.cubics(n));
    let mut machine = rng.cubics(recursive::MACHINE);
    let claim = inner(&table, &weights);
    let opened = beep::horner(&machine[22..106], machine[106]);
    machine[22] += claim - opened;
    let commit = || recursive::Commitment::new(&[7; 65], &table).unwrap();
    // The first one computes the points of the domain.
    black_box(commit().seed());
    time(&name("commit"), 1, MS, || (), |()| {
        black_box(commit().seed());
    });
    time(&name("prove"), 1, MS, || Some((commit(), weights.clone())), |s| {
        let (c, w) = s.take().unwrap();
        black_box(c.open(&machine, [Fp::ONE; 4], w, claim).unwrap());
    });
}

/// The time to prove is a mean over the masks of two seeds of the better of two runs.
fn membership<H: AppSuite>(suite: &str, log: usize, depth: usize) {
    let prefix = format!("membership_{suite}_{log}");
    if !selected(&prefix, &["index", "prove", "verify", "bytes"]) {
        return;
    }
    let name = |what: &str| format!("{prefix}_{what}");
    let secret = Secret {
        x: [8; 32],
        siblings: (0..depth).map(|i| [i as u8 + 1; 40]).collect(),
        directions: 0x5a3c_96f0,
    };
    let public = secret.statement();
    time(&name("index"), 1, MS, || (), |()| {
        black_box(H::Sponge::encode(Index::<H>::new(log, depth).unwrap().verifying_key().root));
    });
    if !selected(&prefix, &["prove", "verify", "bytes"]) {
        return;
    }
    let index = Index::<H>::new(log, depth).unwrap();
    if selected(&prefix, &["prove"]) {
        let total: u128 = (1..=2)
            .map(|seed| {
                entropy::set(seed);
                let run = || {
                    let start = Instant::now();
                    black_box(prove(&index, &public, &secret).unwrap());
                    start.elapsed().as_nanos()
                };
                run().min(run())
            })
            .sum();
        println!("{} {:.3}", name("prove"), total as f64 / (2 * MS) as f64);
    }
    if !selected(&prefix, &["verify", "bytes"]) {
        return;
    }
    entropy::set(1);
    let (proof, vk) = (prove(&index, &public, &secret).unwrap(), index.verifying_key());
    time(&name("verify"), 50, MS, || (), |()| {
        verify(&vk, &public, black_box(&proof)).unwrap();
    });
    let size = proof.stream.len() + proof.openings.iter().map(Vec::len).sum::<usize>();
    println!("{} {size}", name("bytes"));
}
