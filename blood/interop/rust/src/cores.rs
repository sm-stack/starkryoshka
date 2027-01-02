//! The commitments WHIR and BEEP and the membership proof: vectors, and proofs for the other language.
//! `interop/cores.blood` has the same halves, and writes the same bytes.
use crate::{
    entropy,
    exchange::record,
    leanvm::witness_lines,
    vectors::{Rng, encode, hashed, line},
};
use starkryoshka_beep::{self as beep, Committed as Table, EvaluationPlan, Params, recursive};
use starkryoshka_field::{Ef, Fp};
use starkryoshka_leanpcs::{
    Duplex, HashSuite, PcsError, Poseidon2Goldilocks, Poseidon2Rate4, Shake256_320,
    witness::generate_leanpcs,
};
use starkryoshka_membership::{
    Index, Proof, VerifyingKey, circuit, half, prove as prove_secret,
    statement::{self, Secret, Statement},
    v5z::{
        circuit::{pins, rows_vanishing},
        transcript::AppSuite,
        verifier::limb_coordinates,
    },
    verify as verify_membership,
};
use starkryoshka_transcript::{Keccak256Hasher as K, Transcript, poseidon2};
use starkryoshka_whir::{
    self as whir, Claim, Committed, LinearClaim, StageA, Statement as Opening, Tensor, WhirParams,
    WhirVerifier, WrapMode, algebraic_inner, evaluate,
};

fn le(words: impl IntoIterator<Item = u64>) -> Vec<u8> {
    words.into_iter().flat_map(u64::to_le_bytes).collect()
}
fn bases(rng: &mut Rng, n: usize) -> Vec<Fp> {
    (0..n).map(|_| rng.fp()).collect()
}
fn cubics(rng: &mut Rng, n: usize) -> Vec<Ef> {
    (0..n).map(|_| rng.ef()).collect()
}
fn bytes<const N: usize>(rng: &mut Rng) -> [u8; N] {
    core::array::from_fn(|_| rng.next() as u8)
}
fn scalars(bytes: &[u8]) -> Option<Vec<Ef>> {
    let (parts, rest) = bytes.as_chunks::<24>();
    if !rest.is_empty() {
        return None;
    }
    parts
        .iter()
        .map(Ef::from_be_bytes)
        .collect()
}
fn scalar(bytes: &[u8]) -> Option<Ef> {
    <[Ef; 1]>::try_from(scalars(bytes)?).ok().map(|[x]| x)
}

/// The functional that a context determines.
fn weights(context: &[u8], n: usize) -> Vec<Ef> {
    cubics(&mut functional(context), n)
}
fn functional(context: &[u8]) -> Rng {
    Rng(u64::from_be_bytes(*context.first_chunk().unwrap()))
}
fn inner(table: &[Fp], weights: &[Ef]) -> Ef {
    table.iter().zip(weights).map(|(&x, &w)| w * x).sum()
}
/// `w` folded at the coins of its low bits, paired with `poly`.
fn project(w: &[Ef], coins: &[Ef], poly: &[Ef]) -> Ef {
    let mut eq = vec![Ef::ONE];
    for &c in coins {
        let high: Vec<Ef> = eq.iter().map(|&x| x * c).collect();
        for (x, &h) in eq.iter_mut().zip(&high) {
            *x -= h;
        }
        eq.extend(high);
    }
    let fold = |part: &[Ef]| part.iter().zip(&eq).map(|(&a, &b)| a * b).sum::<Ef>();
    w.chunks(eq.len())
        .zip(poly)
        .map(|(part, &c)| c * fold(part))
        .sum()
}

// Small schedules with little work, and one of a size that streams its first tree.
const SINGLE: WhirParams = WhirParams {
    log_degree: 12,
    log_inv_rate: 2,
    folding_factors: &[4, 4],
    domain_shrink: &[2, 2],
    num_queries: &[6, 4],
    grinding_bits_queries: &[4, 3],
    num_ood_samples: &[1],
    batch_size: 1,
    constraint_degree: 3,
    hash_size_bits: 256,
    wrap_mode: WrapMode::NonZk,
    frontier_depth: 0,
    min_zk_blinding_dof: 0,
};
const DUAL: WhirParams = WhirParams {
    batch_size: 2,
    ..SINGLE
};
const FRONTIER: WhirParams = WhirParams {
    frontier_depth: 9,
    ..DUAL
};
const PRIVATE: WhirParams = WhirParams {
    wrap_mode: WrapMode::Zk,
    min_zk_blinding_dof: 700,
    ..SINGLE
};
const PRIVATE_DUAL: WhirParams = WhirParams {
    wrap_mode: WrapMode::Zk,
    min_zk_blinding_dof: 700,
    ..FRONTIER
};
const LARGE: WhirParams = WhirParams {
    log_degree: 22,
    folding_factors: &[4; 4],
    domain_shrink: &[2, 2, 2, 1],
    num_queries: &[30, 18, 12, 8],
    grinding_bits_queries: &[10, 8, 6, 4],
    num_ood_samples: &[1; 3],
    ..SINGLE
};
fn schedule(name: &str) -> Option<WhirParams<'static>> {
    Some(match name {
        "single" => SINGLE,
        "dual" => DUAL,
        "frontier" => FRONTIER,
        "private" => PRIVATE,
        "private_dual" => PRIVATE_DUAL,
        "large" => LARGE,
        _ => return None,
    })
}
const PREFIX: usize = 8;

/// The backend trait of WHIR is private, so both suites come from one macro.
macro_rules! whir_suite {
    ($module:ident, $suite:ty, $digest:ty, $draw:expr, $show:expr, $read:expr) => {
        mod $module {
            use super::*;
            type V = WhirVerifier<$suite>;
            const NAME: &str = stringify!($module);

            fn digests(bytes: &[u8]) -> Option<Vec<$digest>> {
                bytes.chunks(32).map(|c| $read(c.try_into().ok()?)).collect()
            }
            fn digest(bytes: &[u8]) -> Option<$digest> {
                $read(bytes.try_into().ok()?)
            }

            /// Two points and a slice of the witness.
            pub fn claims(rng: &mut Rng, name: &str) {
                let p = schedule(name).unwrap();
                let n = p.log_degree as usize;
                let table = bases(rng, 1 << n);
                let setup = (p.batch_size == 2).then(|| bases(rng, 1 << n));
                let points = [cubics(rng, n), cubics(rng, n)];
                let claims = points.each_ref().map(|point| Claim {
                    point,
                    value: evaluate(&table, point).unwrap(),
                    setup: setup.as_ref().map_or(Ef::ZERO, |s| evaluate(s, point).unwrap()),
                });
                let (offset, weights) = (100, cubics(rng, 300));
                let value = inner(&table[offset..], &weights);
                let linear = LinearClaim { offset, weights: &weights, value };
                let context = $draw(rng);
                let c = Committed::<$suite>::new(p, &table, setup.as_deref()).unwrap();
                let (witness_root, setup_root) = c.roots();
                let frontier = c.frontier().unwrap().unwrap_or_default();
                let proof = c.prove_batch(context, &claims, Some(linear)).unwrap().encode();
                let listed: Vec<u8> = claims
                    .iter()
                    .flat_map(|c| [encode(c.point), encode(&[c.value, c.setup])].concat())
                    .collect();
                record(
                    &format!("whir.claims.{NAME}.{name}"),
                    &[
                        &$show(context),
                        &$show(witness_root),
                        &$show(setup_root),
                        &listed,
                        &(offset as u64).to_be_bytes(),
                        &encode(&weights),
                        &encode(&[value]),
                        &frontier.into_iter().flat_map($show).collect::<Vec<u8>>(),
                        &proof,
                    ],
                );
            }
            pub fn claims_hold(name: &str, f: &[Vec<u8>]) -> Option<bool> {
                let p = schedule(name)?;
                let [context, witness, setup, listed, offset, weights, value, frontier, proof] = f
                else {
                    return None;
                };
                let (all, weights) = (scalars(listed)?, scalars(weights)?);
                let n = p.log_degree as usize;
                let parts = all.chunks(n + 2);
                if all.len() % (n + 2) != 0 {
                    return None;
                }
                let claims: Vec<Claim> = parts
                    .map(|c| Claim { point: &c[..n], value: c[n], setup: c[n + 1] })
                    .collect();
                let offset = u64::from_be_bytes(offset.as_slice().try_into().ok()?) as usize;
                let linear = LinearClaim { offset, weights: &weights, value: scalar(value)? };
                let s = Opening {
                    context: digest(context)?,
                    setup_root: digest(setup)?,
                    witness_root: digest(witness)?,
                    claims: &claims,
                    linear: Some(linear),
                };
                let nodes = digests(frontier)?;
                let frontier = (!nodes.is_empty()).then_some(nodes.as_slice());
                Some(V::verify(p, s, frontier, proof).is_ok())
            }

            /// A dense functional, with the terminal polynomial in full or only its `PREFIX`.
            pub fn direct(rng: &mut Rng, prefix: bool) {
                let n = 1 << SINGLE.log_degree;
                let mut table = bases(rng, n);
                let length = prefix.then_some(PREFIX);
                if let Some(length) = length {
                    table[length << 8..].fill(Fp::ZERO);
                }
                let context = $draw(rng);
                let w = weights(&$show(context), n);
                let (first, value) = (Ef::from_base(table[0]), inner(&table, &w));
                let c = Committed::<$suite>::new(SINGLE, &table, None).unwrap();
                let root = c.roots().0;
                let proof = c
                    .prove_direct_prefix(context, &w, first, value, length)
                    .unwrap()
                    .encode();
                record(
                    &format!("whir.{}.{NAME}", if prefix { "prefix" } else { "direct" }),
                    &[&$show(context), &$show(root), &encode(&[first]), &encode(&[value]), &proof],
                );
            }
            pub fn direct_holds(prefix: bool, f: &[Vec<u8>]) -> Option<bool> {
                let [context, root, first, value, proof] = f else {
                    return None;
                };
                let length = prefix.then_some(PREFIX);
                Some(
                    V::verify_direct_prefix(
                        SINGLE,
                        digest(context)?,
                        digest(root)?,
                        scalar(first)?,
                        scalar(value)?,
                        proof,
                        length,
                        |coins, poly| {
                            let w = weights(context, 1 << SINGLE.log_degree);
                            Ok(project(&w, coins, poly))
                        },
                    )
                    .is_ok(),
                )
            }

            /// Two terms of 64 row weights. The second has fewer columns.
            fn terms(context: &[u8]) -> [Tensor<'static>; 2] {
                let mut rng = functional(context);
                [64, 40].map(|cols| Tensor {
                    rows: cubics(&mut rng, 64).into(),
                    cols: cubics(&mut rng, cols),
                })
            }
            fn expanded(terms: &[Tensor]) -> Vec<Ef> {
                let mut out = vec![Ef::ZERO; 1 << DUAL.log_degree];
                for t in terms {
                    for (part, &c) in out.chunks_mut(t.rows.len()).zip(&t.cols) {
                        for (x, &r) in part.iter_mut().zip(t.rows.iter()) {
                            *x += r * c;
                        }
                    }
                }
                out
            }
            pub fn dual(rng: &mut Rng) {
                let n = 1 << DUAL.log_degree;
                let (table, setup, context) = (bases(rng, n), bases(rng, n), $draw(rng));
                let terms = terms(&$show(context));
                let w = expanded(&terms);
                let values = [
                    Ef::from_base(table[0]),
                    Ef::from_base(setup[0]),
                    inner(&table, &w),
                    inner(&setup, &w),
                ];
                let c = Committed::<$suite>::new(DUAL, &table, Some(&setup)).unwrap();
                let (witness_root, setup_root) = c.roots();
                let [a, b, c_, d] = values;
                let (proof, state) =
                    c.prove_direct_dual_state(context, &terms, a, b, c_, d).unwrap();
                record(
                    &format!("whir.terms.{NAME}"),
                    &[
                        &$show(context),
                        &$show(witness_root),
                        &$show(setup_root),
                        &encode(&values),
                        &proof.encode(),
                        &$show(state),
                    ],
                );
            }
            pub fn dual_holds(f: &[Vec<u8>]) -> Option<bool> {
                let [context, witness, setup, values, proof, state] = f else {
                    return None;
                };
                let [a, b, c, d] = scalars(values)?.try_into().ok()?;
                let end = V::verify_direct_dual_state(
                    DUAL,
                    digest(context)?,
                    digest(witness)?,
                    digest(setup)?,
                    a,
                    b,
                    c,
                    d,
                    proof,
                    |coins, poly| Ok(project(&expanded(&terms(context)), coins, poly)),
                );
                let state = digest(state)?;
                Some(end.is_ok_and(|end| end == state))
            }
        }
    };
}
whir_suite!(keccak, K, [u8; 32], Rng::digest, |d: [u8; 32]| d, Some);
whir_suite!(
    stage_a,
    StageA,
    poseidon2::Digest,
    |rng: &mut Rng| -> poseidon2::Digest { core::array::from_fn(|_| rng.fp()) },
    poseidon2::encode,
    |b: [u8; 32]| poseidon2::decode(&b)
);

/// The caller's transcript, which binds the root.
fn session(context: [u8; 32], root: [u8; 32]) -> Transcript<K> {
    Transcript::init_with_mode(0, 0, 0, context, root, b"exchange").unwrap()
}

/// `target` bytes fewer than the first opening, if any.
fn rows<const K0: usize, const C: usize>(rng: &mut Rng, folded: bool, target: Option<usize>) {
    let table = bases(rng, beep::WIDTH0 << K0);
    let context = rng.digest();
    let w = weights(&context, table.len());
    let claim = inner(&table, &w);
    let c = Table::<K, K0>::new(Params::TEST, &table).unwrap();
    let start = || {
        let mut t = session(context, c.root());
        let (deep, bytes) = c.deep(&mut t).unwrap();
        t.absorb_field(b"claim", 0, claim).unwrap();
        (t, deep, bytes)
    };
    let (mut t, deep, answers) = start();
    let mut proof = if folded {
        c.open_folded(&mut t, &deep, &w, claim).unwrap()
    } else {
        c.open(&mut t, &deep, &w, claim).unwrap()
    };
    if let Some(less) = target {
        let (mut t, deep, _) = start();
        proof = c
            .open_within(&mut t, &deep, &w, claim, proof.len() - less)
            .unwrap();
    }
    record(
        &format!("beep.{}{}", if folded { "folded" } else { "rows" }, 1 << K0),
        &[&context, &c.root(), &encode(&[claim]), &answers, &proof],
    );
}
fn rows_hold<const K0: usize, const C: usize>(folded: bool, f: &[Vec<u8>]) -> Option<bool> {
    let [context, root, claim, answers, proof] = f else {
        return None;
    };
    let (context, root) = (context.as_slice().try_into().ok()?, root.as_slice().try_into().ok()?);
    let claim = scalar(claim)?;
    let mut t = session(context, root);
    let deep =
        beep::read_deep_rows::<K, K0>(&mut t, answers.as_slice().try_into().ok()?).ok()?;
    t.absorb_field(b"claim", 0, claim).ok()?;
    let fold = |coins: &[Ef; C], poly: &[Ef; beep::FINAL]| {
        Ok(project(&weights(&context, beep::WIDTH0 << K0), coins, poly))
    };
    let p = Params::TEST;
    Some(
        if folded {
            beep::verify_folded::<K, K0, C>(&p, &mut t, &root, &deep, claim, proof, fold)
        } else {
            beep::verify_rows::<K, K0, C>(&p, &mut t, &root, &deep, claim, proof, fold)
        }
        .is_ok(),
    )
}

fn reduced(statement: &[u8; 65], raw: &[u8]) -> Option<Vec<u8>> {
    let r = recursive::reduce(statement, raw, |_, coins| {
        project(&weights(statement, 1 << recursive::N), coins, &[Ef::ONE])
    })
    .ok()?;
    let mut out = r.seed.to_vec();
    out.extend(encode(&r.machine));
    for d in [r.roots[0], r.roots[1], r.closing] {
        out.extend(poseidon2::encode(d));
    }
    for (list, n) in r.indices.iter().zip(recursive::Q) {
        out.extend(list[..n].iter().flat_map(|x| x.to_be_bytes()));
    }
    out.extend(encode(&[&r.coins[..], &r.gamma, &r.sums, &[r.v]].concat()));
    let mut h = K::default();
    starkryoshka_transcript::Hasher::update(&mut h, &out);
    Some(starkryoshka_transcript::Hasher::finalize(h).to_vec())
}
fn recursive_opening(rng: &mut Rng) {
    let statement: [u8; 65] = bytes(rng);
    let table = bases(rng, 1 << recursive::N);
    let mut machine = cubics(rng, recursive::MACHINE);
    let capacity = core::array::from_fn(|_| rng.fp());
    let w = weights(&statement, table.len());
    let claim = inner(&table, &w);
    let opened = beep::horner(&machine[22..106], machine[106]);
    machine[22] += claim - opened;
    let c = recursive::Commitment::new(&statement, &table).unwrap();
    let (raw, tape) = c.open(&machine, capacity, w, claim).unwrap();
    hashed("beep.recursive.tape", &tape);
    let end = reduced(&statement, &raw).unwrap();
    record("beep.recursive", &[&statement, &raw, &end]);
}

fn secret(rng: &mut Rng, depth: usize) -> Secret {
    Secret {
        x: bytes(rng),
        siblings: (0..depth).map(|_| bytes(rng)).collect(),
        directions: rng.next() as u32,
    }
}
fn statement_bytes(s: &Statement) -> Vec<u8> {
    [&s.msg[..], &s.piop].concat()
}
/// A random member with its public message.
pub fn member(rng: &mut Rng, depth: usize) -> (Secret, Statement) {
    let secret = secret(rng, depth);
    let s = secret.statement_for(statement::key_of(bytes(rng)));
    (secret, s)
}
fn membership<H: AppSuite>(rng: &mut Rng, name: &str, log: usize, depth: usize) {
    let (secret, s) = member(rng, depth);
    let index = Index::<H>::new(log, depth).unwrap();
    let proof = prove_secret(&index, &s, &secret).unwrap();
    let vk = index.verifying_key();
    record(
        &format!("membership.{name}.{log}.{depth}"),
        &[
            H::Sponge::encode(vk.root).as_ref(),
            &statement_bytes(&s),
            &proof.stream,
            &proof.openings[0],
            &proof.openings[1],
            &proof.openings[2],
        ],
    );
    if H::Sponge::ROOT_BYTES == 32 {
        let graph = generate_leanpcs(false, || {
            verify_membership(&vk, &s, &proof).map_err(|_| PcsError::WhirShape)
        });
        witness_lines(
            &format!("membership.{name}.{log}.{depth}"),
            &graph.unwrap(),
        );
    }
}
fn membership_holds<H: AppSuite>(log_rows: usize, depth: usize, f: &[Vec<u8>]) -> Option<bool> {
    let [root, s, stream, a, b, c] = f else {
        return None;
    };
    let root = H::Sponge::decode(root)?;
    let (msg, piop) = s.split_first_chunk()?;
    let s = Statement {
        msg: *msg,
        piop: piop.try_into().ok()?,
    };
    let proof = Proof {
        stream: stream.clone(),
        openings: [a, b, c].map(Clone::clone),
    };
    let vk = VerifyingKey::<H> { log_rows, depth, root };
    Some(verify_membership(&vk, &s, &proof).is_ok())
}

/// Write proofs of every kind of one crate, "whir", "beep", "membership" or "rvm", or of the bridges.
pub fn prove(crate_name: &str, seed: u64) {
    let mut rng = Rng(seed ^ 0x636f_7265_73);
    entropy::stream(seed);
    match crate_name {
        "whir" => prove_whir(&mut rng),
        "beep" => prove_beep(&mut rng),
        "rvm" => crate::rvm::proofs(&mut rng),
        "bridges" => crate::bridges::proofs(&mut rng),
        "l1" | "sp1" | "zisk" => crate::verifiers::proofs(crate_name, &mut rng),
        _ => prove_membership(&mut rng),
    }
}
fn prove_whir(rng: &mut Rng) {
    for name in ["single", "dual", "frontier", "private", "private_dual", "large"] {
        keccak::claims(rng, name);
    }
    for name in ["single", "dual", "large"] {
        stage_a::claims(rng, name);
    }
    for prefix in [false, true] {
        keccak::direct(rng, prefix);
        stage_a::direct(rng, prefix);
    }
    keccak::dual(rng);
    stage_a::dual(rng);
}
fn prove_beep(rng: &mut Rng) {
    rows::<5, 10>(rng, false, None);
    rows::<6, 11>(rng, false, None);
    rows::<6, 11>(rng, false, Some(32));
    rows::<5, 10>(rng, true, None);
    rows::<6, 11>(rng, true, None);
    recursive_opening(rng);
}
fn prove_membership(rng: &mut Rng) {
    membership::<Poseidon2Rate4>(rng, "rate4", 18, 0);
    membership::<Poseidon2Goldilocks>(rng, "rate16", 18, 0);
    membership::<Shake256_320>(rng, "shake", 18, 0);
    membership::<Poseidon2Rate4>(rng, "rate4", 19, 1);
}

/// Whether a record of this module holds. `None` for a malformed one.
pub fn holds(kind: &str, f: &[Vec<u8>]) -> Option<bool> {
    let parts: Vec<&str> = kind.split('.').collect();
    match parts[..] {
        ["whir", "claims", "keccak", name] => keccak::claims_hold(name, f),
        ["whir", "claims", "stage_a", name] => stage_a::claims_hold(name, f),
        ["whir", "terms", "keccak"] => keccak::dual_holds(f),
        ["whir", "terms", "stage_a"] => stage_a::dual_holds(f),
        ["whir", form, "keccak"] => keccak::direct_holds(form == "prefix", f),
        ["whir", form, "stage_a"] => stage_a::direct_holds(form == "prefix", f),
        ["beep", "rows32"] => rows_hold::<5, 10>(false, f),
        ["beep", "rows64"] => rows_hold::<6, 11>(false, f),
        ["beep", "folded32"] => rows_hold::<5, 10>(true, f),
        ["beep", "folded64"] => rows_hold::<6, 11>(true, f),
        ["beep", "recursive"] => {
            let [statement, raw, end] = f else {
                return None;
            };
            Some(reduced(statement.as_slice().try_into().ok()?, raw)? == *end)
        }
        ["membership", suite, log, depth] => {
            let (log, depth) = (log.parse().ok()?, depth.parse().ok()?);
            match suite {
                "rate4" => membership_holds::<Poseidon2Rate4>(log, depth, f),
                "rate16" => membership_holds::<Poseidon2Goldilocks>(log, depth, f),
                "shake" => membership_holds::<Shake256_320>(log, depth, f),
                _ => None,
            }
        }
        _ => None,
    }
}

/// Deterministic results.
pub fn vectors() {
    let mut rng = Rng(0x636f_7265_73);
    whir_vectors(&mut rng);
    beep_vectors(&mut rng);
    membership_vectors(&mut rng);
}

fn whir_vectors(rng: &mut Rng) {
    for (name, p) in [
        ("n22", whir::DUAL_N22),
        ("n25", whir::DUAL_N25),
        ("n26", whir::DUAL_N26),
        ("n25_work18", whir::DUAL_N25_WORK18),
        ("n26_work22", whir::DUAL_N26_WORK22),
    ] {
        let mut out = vec![p.log_degree as u8, p.log_inv_rate as u8];
        for list in [
            p.folding_factors,
            p.domain_shrink,
            p.num_queries,
            p.grinding_bits_queries,
            p.num_ood_samples,
        ] {
            out.push(list.len() as u8);
            out.extend(list);
        }
        out.extend([p.batch_size, p.constraint_degree, p.wrap_mode as u8, p.frontier_depth]);
        line(&format!("whir.schedule.{name}"), &out);
    }
    for (name, mode) in [("public", WrapMode::NonZk), ("private", WrapMode::Zk)] {
        let (base, setup) = (rng.digest(), rng.digest());
        line(
            &format!("whir.mode.{name}.params"),
            &mode.param_digest::<K>(base).unwrap(),
        );
        let mut t = mode.init::<K>(3, 5, base, setup, b"statement").unwrap();
        line(
            &format!("whir.mode.{name}.challenge"),
            &encode(&[t.challenge_field(b"x", 1).unwrap()]),
        );
    }
    for n in [1, 4, 9, 15] {
        let (base, cubic, point) = (bases(rng, 1 << n), cubics(rng, 1 << n), cubics(rng, n));
        line(
            &format!("whir.evaluate.{n}"),
            &encode(&[evaluate(&base, &point).unwrap(), evaluate(&cubic, &point).unwrap()]),
        );
    }
    for (name, p) in [("public", SINGLE), ("private", PRIVATE)] {
        let n = p.log_degree as usize;
        let points = [cubics(rng, n), cubics(rng, n)];
        let claims = points.each_ref().map(|point| Claim {
            point,
            value: Ef::ONE,
            setup: Ef::ZERO,
        });
        let weights = cubics(rng, 77);
        let linear = LinearClaim {
            offset: 1000,
            weights: &weights,
            value: Ef::ONE,
        };
        let (beta, v) = (rng.ef(), rng.ef());
        let coins = cubics(rng, n + usize::from(name == "private"));
        for (form, linear) in [("points", None), ("slice", Some(linear))] {
            line(
                &format!("whir.inner.{name}.{form}"),
                &encode(&[algebraic_inner(p, &claims, linear, beta, &coins, v)]),
            );
        }
    }
}

fn beep_vectors(rng: &mut Rng) {
    for round in [0, 1] {
        let points: Vec<Fp> = (0..64)
            .map(|i| beep::point(round, if i < 32 { i } else { rng.next() >> 42 }))
            .collect();
        hashed(&format!("beep.points.{round}"), &encode(&points));
    }
    let coins = cubics(rng, 5);
    let (r, z) = (coins.as_slice().try_into().unwrap(), rng.ef());
    hashed("beep.eq", &encode(&beep::eq_table(r)));
    line("beep.eq_powers", &encode(&[beep::eq_powers(r, z)]));
    line("beep.horner", &encode(&[beep::horner(&cubics(rng, 100), z)]));
    for n in [beep::WIDTH0, beep::WIDTH1] {
        let plan = EvaluationPlan::new(n).unwrap();
        let (forward, inverse) = plan.twiddles();
        hashed(&format!("beep.twiddles.{n}"), &encode(&[forward, inverse].concat()));
        let (poly, points) = (bases(rng, n), bases(rng, n));
        hashed(&format!("beep.reversed.{n}"), &encode(&plan.reversed(&poly).unwrap()));
        hashed(&format!("beep.spectra.{n}"), &encode(&plan.spectra(points).unwrap()));
    }
}

fn membership_vectors(rng: &mut Rng) {
    for depth in [0, 1, 7, 32] {
        let secret = secret(rng, depth);
        let s = secret.statement_for(statement::key_of(bytes(rng)));
        let words = le(s.words().map(|w| w.limb()));
        line(
            &format!("membership.statement.{depth}"),
            &[
                &secret.y()[..],
                &secret.root(),
                &s.pvh(),
                &s.resolved_claim(),
                &words,
            ]
            .concat(),
        );
    }
    let (at, lambda) = pins();
    let mut constants = le(at.iter().chain(lambda).map(|x| x.limb()));
    let ([e0, e1], scale) = limb_coordinates();
    constants.extend(le([e0, e1, scale].iter().flat_map(|x| x.limbs())));
    line("membership.constants", &constants);
    for h in 15..=23 {
        line(
            &format!("membership.vanishing.{h}"),
            &le(rows_vanishing(h).iter().map(|x| x.limb())),
        );
    }
    for (log, depth) in [(18, 0), (19, 1), (22, 32)] {
        let c = circuit::membership(log, depth).unwrap();
        let name = format!("membership.circuit.{log}.{depth}");
        let sigma = half::padded_sigma(&c);
        let found = half::peel(&sigma);
        line(
            &format!("{name}.sizes"),
            &le([
                c.used_rows,
                c.packing.0,
                c.packing.1,
                found.terms,
                found.resolved,
                found.at_double_poles,
                half::double_poles(&sigma),
                half::seeded(&sigma),
            ]
            .map(|x| x as u64)),
        );
        for (part, list) in [("inputs", &c.inputs), ("sigma", &c.sigma), ("padded", &sigma)] {
            let bytes: Vec<u8> = list.iter().flat_map(|x| x.to_le_bytes()).collect();
            hashed(&format!("{name}.{part}"), &bytes);
        }
        let cells = c.cells(&circuit::membership_inputs(&secret(rng, depth)));
        hashed(&format!("{name}.cells"), &le(cells.iter().map(|x| x.limb())));
    }
    // The key of the production tree, in the suite with the smallest code.
    let key = Index::<Poseidon2Rate4>::new(22, 32).unwrap().verifying_key();
    line(
        "membership.key.rate4.22.32",
        <Poseidon2Rate4 as HashSuite>::Sponge::encode(key.root).as_ref(),
    );
}
