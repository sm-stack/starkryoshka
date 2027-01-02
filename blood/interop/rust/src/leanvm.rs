//! Vectors and exchange records of the leanVM adapter. `interop/leanvm.blood` has the same halves.
use crate::{
    exchange::record,
    vectors::{Rng, hashed, line},
};
use starkryoshka_leanvm_verifier::{
    AggregateClaims, AggregateProof, Bytecode, BytecodeClaim, Digest, E, K, Subspace,
    VerifierError, WhirConfig,
    aggregate::statement_digest,
    clmul, count, da, derive_config, keccak, keccak_flags_are_valid, keccak_hash, layout,
    min_execution_stacked_log,
    opening::{self, Guest, Merkle, Oracle, Value, Writer, base_tiles, encode_rows},
    pcs::{self, Shape, Transcript, derive_config_with, verify_roots},
    ring_switch_challenges,
    sponge::{self, LeafOrder, OuterDigest, Sponge},
    stack_offsets, subspace_roots, vectors, verify_aggregate, whir_queries,
    witness::{self, Input, Message, Witness},
};
use starkryoshka_transcript::poseidon2;
use std::sync::OnceLock;

impl Rng {
    /// A word, with the edge values over-represented.
    fn word(&mut self) -> u64 {
        let x = self.next();
        match x % 11 {
            0 => 0,
            1 => 1,
            2 => u64::MAX,
            3 => 1 << 63,
            _ => x,
        }
    }
    fn k(&mut self) -> K {
        K(self.word())
    }
    fn e(&mut self) -> E {
        let (a, b, c) = (self.word(), self.word(), self.word());
        E::new(a, b, c)
    }
    fn es(&mut self, n: usize) -> Vec<E> {
        (0..n).map(|_| self.e()).collect()
    }
    fn table(&mut self, n: usize) -> Vec<u64> {
        (0..n).map(|_| self.next()).collect()
    }
}

/// A list of numbers, 8 little-endian bytes each.
#[derive(Default)]
struct Text(Vec<u8>);
impl Text {
    fn push(&mut self, x: u64) {
        self.0.extend(x.to_le_bytes());
    }
    fn size(&mut self, x: usize) {
        self.push(x as u64);
    }
    fn words(&mut self, xs: &[u64]) {
        for &x in xs {
            self.push(x);
        }
    }
    fn e(&mut self, x: E) {
        self.0.extend(x.to_bytes());
    }
    fn es(&mut self, xs: &[E]) {
        for &x in xs {
            self.e(x);
        }
    }
    fn option(&mut self, x: Option<usize>) {
        self.size(x.map_or(0, |x| x + 1));
    }
    fn digest(&mut self, d: OuterDigest) {
        self.0.extend(poseidon2::encode(d));
    }
}
/// The numbers that `fill` lists, hashed.
fn listed(name: &str, fill: impl FnOnce(&mut Text)) {
    let mut text = Text::default();
    fill(&mut text);
    hashed(name, &text.0);
}

fn fields() {
    let mut rng = Rng(6);
    listed("leanvm.clmul", |t| {
        for _ in 0..200 {
            let (a, b) = (rng.word(), rng.word());
            let wide = clmul(a, b);
            t.words(&[wide as u64, (wide >> 64) as u64]);
        }
    });
    let (a, b): (Vec<K>, Vec<K>) = (0..200).map(|_| (rng.k(), rng.k())).unzip();
    let pairs = || a.iter().copied().zip(b.iter().copied());
    listed("leanvm.k.add", |t| {
        pairs().for_each(|(x, y)| t.push((x + y).limb()))
    });
    listed("leanvm.k.mul", |t| {
        pairs().for_each(|(x, y)| t.push((x * y).limb()))
    });
    listed("leanvm.k.square", |t| {
        a.iter().for_each(|x| t.push(x.square().limb()))
    });
    listed("leanvm.k.inv", |t| {
        a.iter().for_each(|x| t.push(x.inv().limb()))
    });
    let scalars = b;
    let (a, b): (Vec<E>, Vec<E>) = (0..200).map(|_| (rng.e(), rng.e())).unzip();
    let pairs = || a.iter().copied().zip(b.iter().copied());
    listed("leanvm.e.add", |t| pairs().for_each(|(x, y)| t.e(x + y)));
    listed("leanvm.e.mul", |t| pairs().for_each(|(x, y)| t.e(x * y)));
    listed("leanvm.e.scale", |t| {
        a.iter().zip(&scalars).for_each(|(&x, &k)| t.e(x * k))
    });
    listed("leanvm.e.square", |t| {
        a.iter().for_each(|x| t.e(x.square()))
    });
    listed("leanvm.e.inv", |t| a.iter().for_each(|x| t.e(x.inv())));
    listed("leanvm.e.pow", |t| {
        for (i, x) in a.iter().enumerate().take(40) {
            t.e(x.pow(scalars[i].limb()));
        }
    });
    listed("leanvm.e.powers", |t| t.es(&pcs::powers(b[3], 70)));
    listed("leanvm.e.full_rank", |t| {
        // Every bit with the first one, without the last row, in full, and with a repeated row instead.
        let mut rows: Vec<E> = (0..192u32)
            .map(|i| {
                let mut limbs = [1, 0, 0];
                limbs[i as usize / 64] |= 1 << (i % 64);
                E::new(limbs[0], limbs[1], limbs[2])
            })
            .collect();
        t.push(pcs::full_rank(rows[..191].iter().copied()).into());
        t.push(pcs::full_rank(rows.iter().copied()).into());
        rows[191] = rows[100];
        t.push(pcs::full_rank(rows.into_iter()).into());
    });

    let point = rng.es(10);
    let other = rng.es(10);
    listed("leanvm.multilinear.eq_kernel", |t| {
        for n in 0..=10 {
            t.es(&pcs::eq_kernel(&point[..n]));
        }
    });
    listed("leanvm.multilinear.eq_eval", |t| {
        for n in 0..=10 {
            t.e(pcs::eq_eval(&point[..n], &other[..n]).unwrap());
        }
    });
    let table = rng.es(1 << 10);
    listed("leanvm.multilinear.eval", |t| {
        for n in 0..=10 {
            t.e(pcs::multilinear_eval(&table[..1 << n], &point[..n]).unwrap());
        }
        t.e(pcs::dot(&table[..500], &table[500..1000]).unwrap());
    });
    listed("leanvm.multilinear.stack", |t| {
        for sizes in [
            &[3usize, 5, 5, 0, 7][..],
            &[1],
            &[10, 9, 9, 9, 2],
            &[20, 20, 20],
        ] {
            let (offsets, log) = stack_offsets(sizes).unwrap();
            t.words(&offsets);
            t.size(log);
        }
    });
    listed("leanvm.subspace", |t| {
        for mu in [0, 1, 2, 5, 9, 14, 26] {
            for root in subspace_roots(mu) {
                t.push(root.limb());
            }
            let space = Subspace::new(mu);
            for _ in 0..4 {
                for value in space.at(rng.k()) {
                    t.push(value.limb());
                }
            }
        }
    });
    let coins: [E; 16] = core::array::from_fn(|_| rng.e());
    let (target, weight) = ring_switch_challenges(point.clone(), &table[..64], &coins);
    listed("leanvm.ring_switch", |t| {
        t.e(target);
        t.e(weight(&other).unwrap());
    });
}

/// The transform at many shapes, and the trees over its rows.
fn encodings() {
    let mut rng = Rng(7);
    for (width, mu, rate, coset) in [
        (1, 0, 0, 0),
        (1, 11, 1, 2),
        (3, 5, 2, 0),
        (8, 1, 0, 1),
        (8, 12, 0, 5),
        (32, 9, 2, 0),
        (32, 10, 0, 65_537),
        (48, 8, 1, 0),
        (48, 10, 3, 0),
        (64, 3, 1, 6),
        (64, 8, 0, 1),
        (64, 9, 4, 0),
        (64, 11, 1, 2),
        (64, 13, 0, 5),
    ] {
        let mut rows = rng.table(width << mu);
        rows.resize(width << (mu + rate), 0);
        encode_rows(&mut rows, width, mu, coset);
        listed(&format!("leanvm.encode.{width}.{mu}.{rate}.{coset}"), |t| {
            t.words(&rows)
        });
        // The trees of this crate have at least four leaves.
        if mu + rate < 2 {
            continue;
        }
        let tree = Merkle::<Sponge>::build(&rows, width);
        line(
            &format!("leanvm.tree.{width}.{mu}.{rate}.{coset}"),
            &poseidon2::encode(tree.hashes[1]),
        );
    }
    for (mu, rate) in [(2, 0), (4, 1), (8, 1), (10, 2), (12, 1)] {
        let mut rows = rng.table(64 << mu);
        rows.resize(64 << (mu + rate), 0);
        let tree = Merkle::<Sponge>::encode_base(&mut rows, mu);
        listed(&format!("leanvm.encode_base.{mu}.{rate}.rows"), |t| {
            t.words(&rows)
        });
        line(
            &format!("leanvm.encode_base.{mu}.{rate}.root"),
            &poseidon2::encode(tree.hashes[1]),
        );
        listed(&format!("leanvm.encode_base.{mu}.{rate}.hashes"), |t| {
            tree.hashes[1..].iter().for_each(|&d| t.digest(d));
        });
        let n = 1usize << (mu + rate);
        let mut positions = vec![0, n / 5, n / 3, n / 2, n - 1];
        positions.dedup();
        let mut back = Vec::new();
        Merkle::<Sponge>::siblings(&tree.hashes, positions, &mut back);
        hashed(&format!("leanvm.encode_base.{mu}.{rate}.siblings"), &back);
    }
    use rayon::iter::ParallelIterator;
    for (mu, coset) in [(8, 3), (10, 0), (11, 9)] {
        let mut rows = rng.table(64 << mu);
        let mut tiles: Vec<(usize, Vec<u64>)> = base_tiles(&mut rows, mu, coset, |i| i % 3 == 0)
            .map(|(i, rows)| (i, rows.to_vec()))
            .collect();
        tiles.sort_unstable();
        listed(&format!("leanvm.tiles.{mu}.{coset}"), |t| {
            for (i, rows) in tiles {
                t.size(i);
                t.words(&rows);
            }
        });
    }
}

fn sponges() {
    let mut rng = Rng(8);
    let input = rng.table(200);
    listed("leanvm.sponge.leaves", |t| {
        for n in 0..200 {
            let row: Vec<K> = input[..n].iter().copied().map(K).collect();
            t.digest(sponge::hash_leaf(&row));
        }
    });
    let digests: [OuterDigest; 2] = core::array::from_fn(|_| core::array::from_fn(|_| rng.fp()));
    listed("leanvm.sponge.pair", |t| {
        t.digest(sponge::hash_pair(digests[0], digests[1]));
        t.words(&sponge::digest_words(digests[0]));
    });
    let run = |name: &str, mut s: Sponge, rng: &mut Rng| {
        listed(&format!("leanvm.sponge.{name}"), |t| {
            for i in 0..30 {
                for _ in 0..i % 7 {
                    s.observe(rng.e());
                }
                for _ in 0..i % 4 {
                    t.e(s.sample());
                }
                if i % 5 == 0 {
                    t.push(s.absorb_nonce(rng.e()));
                }
                if i % 10 == 0 {
                    t.e(s.grind((1 << (i / 3 + 1)) - 1).unwrap());
                }
            }
            t.e(s.sample());
        });
    };
    let seed = |rng: &mut Rng| core::array::from_fn(|_| rng.next());
    let (iv, public) = (seed(&mut rng), seed(&mut rng));
    run("new", Sponge::new(iv, public), &mut rng);
    run(
        "tagged",
        Sponge::tagged(0x4c45_414e_0000_0004, 77),
        &mut rng,
    );
    let point = rng.es(5);
    let value = rng.e();
    run(
        "claim",
        Sponge::claim(digests[1], &point, value, 2),
        &mut rng,
    );

    let bytes: Vec<u8> = (0..500u32).map(|i| (i * 7 + 1) as u8).collect();
    listed("leanvm.keccak.hash", |t| {
        for n in [0, 1, 135, 136, 137, 272, 500] {
            t.0.extend(keccak_hash(&bytes[..n]).0);
        }
    });
    let root: [u8; 32] = core::array::from_fn(|i| bytes[i]);
    listed("leanvm.da", |t| {
        t.e(da::membership_challenge(&root));
        t.0.extend(da::digest(Some(root)));
        t.0.extend(da::digest(None));
        let (low, high) = Digest(root).halves();
        t.es(&[low, high]);
    });
}

fn keccaks() {
    let mut rng = Rng(9);
    listed("leanvm.keccak.words", |t| {
        for _ in 0..10 {
            let lanes: [u64; 25] = core::array::from_fn(|_| rng.next());
            let (flags, b, a) = (rng.next(), rng.next(), rng.next());
            t.words(&keccak::output_words(&lanes));
            t.words(&keccak::input_words(&lanes, flags, b, a));
        }
    });
    listed("leanvm.keccak.windows", |t| {
        let mut windows = |list: &[keccak::Window]| {
            t.size(list.len());
            for w in list {
                t.words(&[w.slot as u64, w.from as u64, w.len as u64, w.to as u64]);
            }
        };
        (0..keccak::OUTPUT_WORDS).for_each(|w| windows(keccak::output_word_windows(w)));
        (0..keccak::INPUT_WORDS).for_each(|v| windows(keccak::input_word_windows(v)));
    });
    listed("leanvm.keccak.weights", |t| {
        t.es(&keccak::output_weights(&rng.es(keccak::OUTPUT_WORDS)));
        t.es(&keccak::input_weights(&rng.es(5)));
        t.es(&keccak::input_slice_weights(&rng.es(5), &rng.es(5)));
        t.es(&keccak::linear_transpose(&rng.es(1600)).unwrap());
        for _ in 0..20 {
            t.e(keccak::layer_point(rng.e()));
        }
    });
    listed("leanvm.keccak.flags", |t| {
        for _ in 0..200 {
            let word = rng.next();
            for w in [word, word & 0xff, word & 0xffff, 1 << (word % 64)] {
                t.push(keccak_flags_are_valid(w).into());
            }
        }
    });
}

fn form(t: &mut Text, f: &layout::Form) {
    t.size(f.terms().count());
    for (columns, coefficient) in f.terms() {
        t.size(columns.len());
        columns.iter().for_each(|&c| t.size(c));
        t.e(coefficient);
    }
}
fn forms(t: &mut Text, lists: &[Vec<layout::Form>]) {
    t.size(lists.len());
    for list in lists {
        t.size(list.len());
        list.iter().for_each(|f| form(t, f));
    }
}
fn kappa(t: &mut Text, source: Option<(usize, usize)>) {
    t.option(source.map(|s| s.0));
    t.size(source.map_or(0, |s| s.1));
}

/// Every table, bus block and column placement at several announced sizes, and the opening ladders.
fn layouts() {
    for (i, (bytecode, memory, rows)) in [
        (23, 18, [69915, 54276, 20476, 47896, 1444, 3662, 4]),
        (4, 1, [0; 7]),
        (20, 9, [1, 2, 3, 4, 5, 6, 7]),
        (34, 30, [1 << 30, 1, 0, 5000, 1 << 20, 513, 511]),
        (
            23,
            22,
            [1 << 16, 1 << 17, 1 << 18, 1 << 19, 1 << 12, 1 << 11, 1 << 9],
        ),
    ]
    .into_iter()
    .enumerate()
    {
        let Ok(l) = layout::build_layout(bytecode, memory, &rows) else {
            line(&format!("leanvm.layout.{i}"), b"refused");
            continue;
        };
        listed(&format!("leanvm.layout.{i}"), |t| {
            for x in [
                l.log_memory,
                l.log_bytecode,
                l.stack_log,
                l.stack_lanes,
                l.keccak.log_steps,
                l.keccak.depth,
            ] {
                t.size(x);
            }
            for table in &l.tables {
                t.size(table.opcode);
                for name in &table.columns {
                    t.size(name.len());
                    t.0.extend(name.as_bytes());
                }
                t.es(&table.padding);
                forms(t, table.flushes.push());
                forms(t, table.flushes.pull());
            }
            for side in [&l.push, &l.pull, &l.count] {
                t.size(side.len());
                for b in side {
                    t.words(&[b.log_rows as u64, b.rows, b.owner as u64]);
                    forms(t, core::slice::from_ref(&b.coordinates));
                }
            }
            for p in &l.placements {
                t.option(p.map(|p| p.variables));
                t.push(p.map_or(0, |p| p.index));
            }
            l.table_log_heights.iter().for_each(|&h| t.size(h));
        });
    }
    listed("leanvm.layout.kappas", |t| {
        for log in [0, 10, 19, 30] {
            layout::column_kappa_sources(log)
                .into_iter()
                .for_each(|s| kappa(t, s));
            layout::block_kappa_sources(log)
                .into_iter()
                .for_each(|s| kappa(t, Some(s)));
            t.size(min_execution_stacked_log(log).unwrap());
        }
    });
    listed("leanvm.whir.configs", |t| {
        for log in 0..=34 {
            for rate in 0..=5 {
                t.option(whir_queries(log, rate).map(<[_]>::len));
                let Ok(c) = derive_config(log, rate) else {
                    t.push(u64::MAX);
                    continue;
                };
                for list in [&c.log_inv_rates, &c.folds, &c.queries.to_vec()] {
                    t.size(list.len());
                    list.iter().for_each(|&x| t.size(x));
                }
                t.size(c.fold_grind.len());
                c.fold_grind.iter().for_each(|&x| t.push(x.into()));
            }
        }
    });
}

/// Run by `vectors`.
pub fn run() {
    fields();
    encodings();
    sponges();
    keccaks();
    layouts();
}

fn source(input: Option<Input>) -> u64 {
    input.map_or(0, |i| match i {
        Input::Scalar => 1,
        Input::Challenge => 2,
        Input::Leaf => 3,
        Input::Query => 4,
        Input::Public => 5,
        Input::Deferred => 6,
        Input::Claim => 7,
        Input::Inverse => 8,
    })
}

/// Every cell of a witness, in order.
pub fn witness_lines(name: &str, w: &Witness) {
    let part = |part: &str, fill: &dyn Fn(&mut Text)| {
        listed(&format!("leanvm.witness.{name}.{part}"), |t| fill(t))
    };
    part("quotients", &|t| {
        for q in &w.quotients {
            q.iter().for_each(|x| t.0.extend(x.to_le_bytes()));
        }
    });
    part("cells", &|t| {
        for c in &w.cells {
            t.words(&c.word);
            t.words(&[c.width as u64, source(c.input), c.uses as u64]);
            t.option(c.carries.as_ref().map(|x| x.len()));
            for x in c.carries.iter().flatten() {
                t.0.extend(x.to_le_bytes());
            }
        }
    });
    part("wires", &|t| {
        for x in &w.wires {
            t.size(x.left);
            t.option(x.right);
            t.size(x.output);
        }
    });
    part("checks", &|t| {
        w.checks
            .iter()
            .for_each(|c| t.words(&[c.0 as u64, c.1 as u64]))
    });
    part("sponge", &|t| {
        w.sponge.iter().flatten().for_each(|x| t.push(x.as_u64()))
    });
    part("digests", &|t| w.digests.iter().for_each(|&d| t.digest(d)));
    part("messages", &|t| {
        for m in &w.messages {
            match m {
                Message::Start => t.push(0),
                Message::Duplex(ids) => {
                    t.words(&[1, ids.len() as u64]);
                    ids.iter().for_each(|&id| t.option(id));
                }
                Message::Nonce(id) => t.words(&[2, *id as u64]),
            }
        }
    });
    part("tags", &|t| {
        w.tags.iter().for_each(|x| t.words(&[x.0 as u64, x.1, x.2]))
    });
    part("draws", &|t| {
        w.draws
            .iter()
            .for_each(|x| t.words(&[x.0 as u64, x.1 as u64]))
    });
    part("queries", &|t| {
        w.queries
            .iter()
            .for_each(|x| t.words(&[x.0 as u64, x.1 as u64, x.2 as u64]))
    });
    part("keccak", &|t| w.keccak.iter().for_each(|s| t.words(s)));
    part("paths", &|t| {
        for p in &w.paths {
            t.words(&[p.position, p.zeros as u64, p.words.len() as u64]);
            t.words(&p.words);
            t.size(p.siblings.len());
            p.siblings.iter().for_each(|&d| t.digest(d));
        }
    });
}

fn guest() -> &'static Bytecode {
    static GUEST: OnceLock<Bytecode> = OnceLock::new();
    GUEST.get_or_init(|| vectors::guest().unwrap())
}

/// What needs the guest's program: fixture proofs with their statements and witnesses, operation counts, and
/// an opening of the whole program at points from `seed`.
pub fn prove_guest(seed: u64) {
    let mut rng = Rng(seed);
    let words_ = vectors::guest_words().unwrap();
    let point = rng.es(23);
    line("leanvm.guest.iv", &guest().fiat_shamir_iv());
    line(
        "leanvm.guest.value",
        &guest().evaluate(&point).unwrap().to_bytes(),
    );
    let prover = Guest::new(words_, *vectors::GUEST_IV).unwrap();
    line("leanvm.guest.root", &poseidon2::encode(prover.root()));
    for (name, proof, claims) in [
        ("first", vectors::PROOF, vectors::CLAIMS),
        ("second", vectors::SECOND_PROOF, vectors::SECOND_CLAIMS),
    ] {
        let parsed = AggregateClaims::from_bytes(claims).unwrap();
        let split = AggregateProof::from_bytes(proof, 23).unwrap();
        line(
            &format!("leanvm.statement.{name}"),
            &statement_digest(vectors::GUEST_IV, &parsed, &split.deferred),
        );
        let (witness, bytes) = witness::generate_opening(proof, &parsed, &prover).unwrap();
        witness_lines(name, &witness);
        let synthetic = witness::generate(
            proof,
            &parsed,
            vectors::GUEST_IV,
            prover.root(),
            &bytes,
            true,
        )
        .unwrap();
        witness_lines(&format!("{name}.synthetic"), &synthetic);
        record("leanvm.aggregate", &[claims, proof]);
        let raised = split.reduce(vectors::GUEST_IV, &parsed).unwrap();
        record_opening(prover.root(), &raised, &bytes);
    }
    let claims = [point, rng.es(23)].map(|point| BytecodeClaim {
        value: guest().evaluate(&point).unwrap(),
        point,
    });
    let bytes = prover.prove(&claims).unwrap();
    record_opening(prover.root(), &claims, &bytes);
    // The counters stay on once they are on.
    count::enable();
    count::take();
    count::take_phases();
    count::take_nodes();
    verify_aggregate(guest(), &vectors::claims().unwrap(), vectors::PROOF).unwrap();
    listed("leanvm.counts", |t| t.words(&count::take()));
}

fn flat(xs: &[E]) -> Vec<u8> {
    xs.iter().flat_map(|x| x.to_bytes()).collect()
}
fn record_opening(root: OuterDigest, claims: &[BytecodeClaim; 2], proof: &[u8]) {
    let points = flat(&[&claims[0].point[..], &claims[1].point].concat());
    let values = flat(&[claims[0].value, claims[1].value]);
    record(
        "leanvm.guest_opening",
        &[&poseidon2::encode(root), &points, &values, proof],
    );
}

/// A base table with its tree, or a folded one.
struct Table {
    width: usize,
    rows: Vec<u64>,
    tree: Merkle<Sponge>,
}
impl Table {
    fn new(mut rows: Vec<u64>, width: usize, mu: usize, rate: usize) -> Self {
        rows.resize(width << (mu + rate), 0);
        encode_rows(&mut rows, width, mu, 0);
        let tree = Merkle::build(&rows, width);
        Self { width, rows, tree }
    }
}
impl Oracle<Sponge> for Table {
    fn root(&self) -> OuterDigest {
        self.tree.hashes[1]
    }
    fn open(&self, positions: &[usize], back: &mut Vec<u8>) -> Result<(), VerifierError> {
        let mut active = positions.to_vec();
        active.sort_unstable();
        active.dedup();
        for i in &active {
            for x in self.rows[i * self.width..(i + 1) * self.width].iter().rev() {
                back.extend(x.to_be_bytes());
            }
        }
        Merkle::<Sponge>::siblings(&self.tree.hashes, active, back);
        Ok(())
    }
    fn extension(values: &[Value], mu: usize, rate: usize) -> Result<Self, VerifierError> {
        let words: Vec<u64> = values.iter().flat_map(|v| v.0).collect();
        let width = words.len() >> mu;
        Ok(Self::new(words, width, mu, rate))
    }
}

/// The ladder of leanPCS, with little work.
const SHAPE: Shape = Shape {
    initial_fold: 6,
    initial_reduction: 4,
    fold: 5,
    reduction: 1,
    residual_max: 6,
    grind: 3,
    order: LeafOrder::Descending,
};
fn config(log: usize) -> Option<WhirConfig> {
    let (queries, grinds): (&'static [usize], &[u32]) = match log {
        7..=12 => (&[9], &[2]),
        13..=17 => (&[9, 7], &[2, 2]),
        18..=22 => (&[9, 7, 5], &[2, 2, 2]),
        _ => return None,
    };
    derive_config_with(SHAPE, log, 2, queries, grinds).ok()
}

/// Open a table at two points, or two tables at a point each.
fn table_opening(rng: &mut Rng, log: usize, paired: bool) {
    let config = config(log).unwrap();
    let tables = [rng.table(1 << log), rng.table(1 << log)];
    let points = [rng.es(log), rng.es(log)];
    let scale = if paired { E::ONE } else { rng.e() };
    let trees = tables.each_ref().map(|words| {
        let rows = 1usize << (log - 6);
        let mut table = vec![0; words.len()];
        for (lane, column) in words.chunks_exact(rows).enumerate() {
            for (i, &x) in column.iter().enumerate() {
                table[i * 64 + 63 - lane] = x;
            }
        }
        Table::new(table, 64, log - 6, 2)
    });
    let writer = Writer::new(Sponge::tagged(3, log as u64));
    let value = |words: &[u64], point: &[E]| {
        let words: Vec<K> = words.iter().copied().map(K).collect();
        pcs::multilinear_eval(&words, point).unwrap()
    };
    let proof = if paired {
        writer
            .prove_batched(
                [(&tables[0], &trees[0]), (&tables[1], &trees[1])],
                [&points[0], &points[1]],
                &config,
            )
            .unwrap()
            .0
    } else {
        writer
            .prove(
                &tables[0],
                &[(&points[0], E::ONE), (&points[1], scale)],
                &trees[0],
                &config,
            )
            .unwrap()
    };
    let values = [
        value(&tables[0], &points[0]),
        value(&tables[usize::from(paired)], &points[1]),
    ];
    let roots: Vec<u8> = trees[..1 + usize::from(paired)]
        .iter()
        .flat_map(|t| poseidon2::encode(t.root()))
        .collect();
    let (points, values) = (flat(&points.concat()), flat(&values));
    if paired {
        record(
            "leanvm.paired",
            &[&[log as u8], &roots, &points, &values, &proof],
        );
    } else {
        record(
            "leanvm.single",
            &[
                &[log as u8],
                &roots,
                &points,
                &values,
                &scale.to_bytes(),
                &proof,
            ],
        );
    }
}

/// Run by `prove`.
pub fn prove(seed: u64) {
    let mut rng = Rng(seed ^ 0x6c65_616e);
    for (log, paired) in [(8, false), (13, false), (13, true), (16, true)] {
        table_opening(&mut rng, log, paired);
    }
}

fn scalars(bytes: &[u8]) -> Option<Vec<E>> {
    let (parts, rest) = bytes.as_chunks::<24>();
    let word = |p: &[u8; 24], i: usize| u64::from_le_bytes(p[8 * i..8 * i + 8].try_into().unwrap());
    rest.is_empty().then(|| {
        parts
            .iter()
            .map(|p| E::new(word(p, 0), word(p, 1), word(p, 2)))
            .collect()
    })
}
fn two<T: Clone>(xs: &[T]) -> Option<[Vec<T>; 2]> {
    (xs.len() % 2 == 0).then(|| [xs[..xs.len() / 2].to_vec(), xs[xs.len() / 2..].to_vec()])
}

/// Whether a record of this module holds. `None` for a malformed one.
pub fn holds(kind: &str, f: &[Vec<u8>]) -> Option<bool> {
    match (kind, f) {
        ("leanvm.single", [log, root, points, values, scale, proof]) => table_holds(
            log,
            root,
            points,
            values,
            scalars(scale)?.try_into().ok()?,
            proof,
        ),
        ("leanvm.paired", [log, roots, points, values, proof]) => {
            (roots.len() == 64).then(|| table_holds(log, roots, points, values, [E::ONE], proof))?
        }
        ("leanvm.aggregate", [claims, proof]) => {
            let claims = AggregateClaims::from_bytes(claims)?;
            Some(verify_aggregate(guest(), &claims, proof).is_ok())
        }
        ("leanvm.guest_opening", [root, points, values, proof]) => {
            let root = sponge::digest(root.as_slice().try_into().ok()?)?;
            let [a, b] = two(&scalars(points)?)?;
            let [x, y]: [E; 2] = scalars(values)?.try_into().ok()?;
            let claims = [
                BytecodeClaim { point: a, value: x },
                BytecodeClaim { point: b, value: y },
            ];
            Some(opening::verify(vectors::GUEST_IV, root, &claims, proof).is_ok())
        }
        _ => None,
    }
}

fn table_holds(
    log: &[u8],
    roots: &[u8],
    points: &[u8],
    values: &[u8],
    [scale]: [E; 1],
    proof: &[u8],
) -> Option<bool> {
    let &[log] = log else { return None };
    let log = usize::from(log);
    let config = config(log)?;
    let roots: Vec<OuterDigest> = roots
        .as_chunks::<32>()
        .0
        .iter()
        .map(sponge::digest)
        .collect::<Option<_>>()
        .filter(|r: &Vec<_>| 32 * r.len() == roots.len())?;
    let points = two(&scalars(points)?)?;
    if points[0].len() != log {
        return None;
    }
    let [first, other]: [E; 2] = scalars(values)?.try_into().ok()?;
    let mut t = Transcript::seeded(proof, Sponge::tagged(3, log as u64));
    let verified = (|| {
        let (target, eta, root) = match roots[..] {
            [root] => (first + scale * other, scale, (root, None)),
            [a, b] => {
                let (cross_ab, cross_ba) = (t.next_scalar()?, t.next_scalar()?);
                let (gamma, eta) = (t.sample(), t.sample());
                let target = first + gamma * cross_ba + eta * (cross_ab + gamma * other);
                (target, eta, (a, Some((b, gamma))))
            }
            _ => return Err(VerifierError::WhirShape),
        };
        verify_roots(
            &mut t,
            log,
            64,
            target,
            root,
            &|x| Ok(pcs::eq_eval(x, &points[0])? + eta * pcs::eq_eval(x, &points[1])?),
            &config,
        )?;
        t.finish()
    })();
    Some(verified.is_ok())
}
