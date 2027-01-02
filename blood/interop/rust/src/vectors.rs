//! Deterministic vectors, one `name hex` line each. `interop/vectors.blood` writes the same text.
//! Long outputs are hashed with Keccak-256.
use starkryoshka_adapter_common::ZkVmId;
use starkryoshka_field::{
    BASE_BYTES, Coefficient, DifPlan, Ef, Element, Fp, MODULUS, coset_intt_in_place, coset_lde,
    coset_ntt_in_place, intt_in_place, ntt_in_place, packed,
};
use starkryoshka_merkle::{
    FRONTIER_DEPTH, MerkleTree, hash_field_leaf, hash_field_leaf_x4, hash_leaf,
    quaternary::{Poseidon2Merkle4, leaf, leaf_x4, node, node_x4},
};
use starkryoshka_prover_isa as isa;
use starkryoshka_transcript::{
    Digest, Domain, Hasher, Keccak256Hasher as K, Transcript,
    poseidon2::{self, Poseidon2, StageATranscript},
    protocol::{Coins, Suite},
};

/// SplitMix64, with the edge residues over-represented in field elements.
pub struct Rng(pub u64);
impl Rng {
    pub fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let z = (self.0 ^ (self.0 >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        let z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }
    pub fn fp(&mut self) -> Fp {
        let x = self.next();
        match x % 11 {
            0 => Fp::ZERO,
            1 => Fp::ONE,
            2 => Fp::MINUS_ONE,
            3 => Fp::from_u64(u64::MAX),
            _ => Fp::from_u64(x),
        }
    }
    pub fn ef(&mut self) -> Ef {
        Ef([self.fp(), self.fp(), self.fp()])
    }
    pub fn digest(&mut self) -> Digest {
        let mut out = [0; 32];
        for part in out.as_chunks_mut::<8>().0 {
            *part = self.next().to_be_bytes();
        }
        out
    }
    fn words<const N: usize>(&mut self) -> [u64; N] {
        core::array::from_fn(|_| self.next())
    }
    fn nonzero<T: Default + PartialEq>(
        &mut self,
        n: usize,
        draw: impl Fn(&mut Self) -> T,
    ) -> Vec<T> {
        let mut out = Vec::new();
        while out.len() < n {
            let x = draw(self);
            if x != T::default() {
                out.push(x);
            }
        }
        out
    }
}

pub fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}
pub fn line(name: &str, bytes: &[u8]) {
    println!("{name} {}", hex(bytes));
}
pub fn hashed(name: &str, bytes: &[u8]) {
    let mut h = K::default();
    h.update(bytes);
    line(name, &h.finalize());
}
pub fn encode<T: Element>(values: &[T]) -> Vec<u8> {
    let mut out = Vec::with_capacity(values.len() * T::DEGREE * BASE_BYTES);
    for v in values {
        for x in v.coefficients() {
            out.extend(x.to_be_bytes());
        }
    }
    out
}
fn words(values: &[u64]) -> Vec<u8> {
    values.iter().flat_map(|x| x.to_be_bytes()).collect()
}
fn elements<T: Element>(name: &str, values: &[T]) {
    hashed(name, &encode(values));
}
fn lanes(d: &poseidon2::Digest) -> Vec<u8> {
    poseidon2::encode(*d).to_vec()
}

pub fn run() {
    statement();
    field();
    prover_isa();
    permutations();
    transcripts();
    merkle();
    crate::leanvm::run();
}

fn statement() {
    let ids = [
        ZkVmId::Zisk,
        ZkVmId::Sp1,
        ZkVmId::Airbender,
        ZkVmId::LeanVm,
        ZkVmId::Aggregate,
    ];
    line("statement.ids", &ids.map(|id| id as u8));
}

macro_rules! arithmetic {
    ($name:literal, $rng:expr, $draw:ident) => {{
        let a: Vec<_> = (0..256).map(|_| $rng.$draw()).collect();
        let b: Vec<_> = (0..256).map(|_| $rng.$draw()).collect();
        let pairs = || a.iter().copied().zip(b.iter().copied());
        line(concat!("field.", $name, ".sample"), &encode(&a[..4]));
        elements(
            concat!("field.", $name, ".add"),
            &pairs().map(|(x, y)| x + y).collect::<Vec<_>>(),
        );
        elements(
            concat!("field.", $name, ".sub"),
            &pairs().map(|(x, y)| x - y).collect::<Vec<_>>(),
        );
        elements(
            concat!("field.", $name, ".mul"),
            &pairs().map(|(x, y)| x * y).collect::<Vec<_>>(),
        );
        elements(
            concat!("field.", $name, ".neg"),
            &pairs().map(|(x, _)| -x).collect::<Vec<_>>(),
        );
        elements(
            concat!("field.", $name, ".square"),
            &pairs().map(|(x, _)| x.square()).collect::<Vec<_>>(),
        );
        elements(
            concat!("field.", $name, ".pow"),
            &pairs()
                .map(|(x, _)| x.pow(0xdead_beef_0123))
                .collect::<Vec<_>>(),
        );
        elements(
            concat!("field.", $name, ".inv"),
            &pairs().filter_map(|(x, _)| x.inv()).collect::<Vec<_>>(),
        );
    }};
}

fn transforms<T: Coefficient + core::ops::MulAssign<Fp>>(name: &str, log: u32, values: &[T]) {
    let apply = |op: &str, f: &dyn Fn(&mut Vec<T>)| {
        let mut v = values.to_vec();
        f(&mut v);
        elements(&format!("ntt.{name}.{op}.{log}"), &v);
    };
    let shift = Fp::from_u64(0x1234_5678_9abc);
    let plan = DifPlan::new(log).unwrap();
    apply("forward", &|v| ntt_in_place(v).unwrap());
    apply("inverse", &|v| intt_in_place(v).unwrap());
    apply("coset", &|v| coset_ntt_in_place(v, shift).unwrap());
    apply("coset_inverse", &|v| coset_intt_in_place(v, shift).unwrap());
    apply("dif", &|v| plan.transform_bit_reversed(v).unwrap());
    apply("dif_coset", &|v| {
        plan.coset_transform_bit_reversed(v, shift).unwrap()
    });
    apply("dif_copy", &|v| {
        plan.coset_scale_and_transform_bit_reversed(values, v, shift)
            .unwrap();
    });
    if log <= 12 {
        elements(
            &format!("ntt.{name}.lde.{log}"),
            &coset_lde(values, 2, shift).unwrap(),
        );
    }
}

fn field() {
    let mut rng = Rng(1);
    arithmetic!("fp", rng, fp);
    arithmetic!("ef", rng, ef);
    let scaled: Vec<Ef> = (0..64).map(|_| rng.ef() * rng.fp()).collect();
    elements("field.ef.scale", &scaled);
    let roots: Vec<Fp> = (0..=32)
        .flat_map(|k| {
            [
                Fp::two_adic_root_of_unity(k).unwrap(),
                Fp::inv_two_adic_root_of_unity(k).unwrap(),
            ]
        })
        .collect();
    elements("field.roots", &roots);
    let base = rng.nonzero(1000, Rng::fp);
    elements("field.fp.batch_inv", &Fp::batch_inv(&base).unwrap());
    let cubic = rng.nonzero(1000, Rng::ef);
    elements("field.ef.batch_inv", &Ef::batch_inv(&cubic).unwrap());
    // Canonical triples only, so about one sample in 2^32 is rejected. Force some rejections.
    let mut samples = Vec::new();
    for i in 0..64 {
        let mut bytes = rng.digest();
        if i % 4 == 0 {
            bytes[8 * (i / 4 % 3)..][..8].copy_from_slice(&(MODULUS + i as u64 / 8).to_be_bytes());
        }
        match Ef::from_transcript_sample(&bytes) {
            Some(x) => samples.extend(x.to_be_bytes()),
            None => samples.push(0xff),
        }
    }
    hashed("field.ef.samples", &samples);
    for log in [0, 1, 2, 3, 5, 8, 12, 14, 17, 18] {
        let values: Vec<Fp> = (0..1 << log).map(|_| rng.fp()).collect();
        transforms("fp", log, &values);
    }
    for log in [0, 1, 2, 3, 5, 8, 12, 15] {
        let values: Vec<Ef> = (0..1 << log).map(|_| rng.ef()).collect();
        transforms("ef", log, &values);
        if log <= 12 {
            let shift = rng.ef();
            let mut v = values.clone();
            coset_ntt_in_place(&mut v, shift).unwrap();
            elements(&format!("ntt.ef.coset_ext.{log}"), &v);
            let mut v = values.clone();
            coset_intt_in_place(&mut v, shift).unwrap();
            elements(&format!("ntt.ef.coset_ext_inverse.{log}"), &v);
            elements(
                &format!("ntt.ef.lde_ext.{log}"),
                &coset_lde(&values, 1, shift).unwrap(),
            );
        }
    }
    for n in [2usize, 4, 8, 16, 1024] {
        let mut table: Vec<Ef> = (0..n).map(|_| rng.ef()).collect();
        packed::fold_in_place(&mut table, rng.ef());
        elements(&format!("field.fold.{n}"), &table[..n / 2]);
    }
}

fn prover_isa() {
    let mut rng = Rng(2);
    let mut out = Vec::new();
    for _ in 0..64 {
        let (a, b, c, d): ([u64; 3], [u64; 3], [u64; 3], [u64; 3]) =
            (rng.words(), rng.words(), rng.words(), rng.words());
        let k = rng.next();
        out.extend(isa::Wide::product(a, b).reduce());
        out.extend(isa::Wide::square(a).reduce());
        out.extend(isa::Wide::scaled(a, k).reduce());
        out.extend(
            (isa::Wide::product(a, b)
                ^ isa::Wide::packed(isa::Packed::new(&c), isa::Packed::new(&d)))
            .reduce(),
        );
    }
    hashed("isa.cubic", &words(&out));
    for len in [0usize, 2, 64, 1024] {
        let mut lo: Vec<u64> = (0..len).map(|_| rng.next()).collect();
        let mut hi: Vec<u64> = (0..len).map(|_| rng.next()).collect();
        assert!(isa::butterfly_pmull(&mut lo, &mut hi, rng.next()));
        lo.extend(hi);
        hashed(&format!("isa.butterfly.{len}"), &words(&lo));
    }
}

fn permutations() {
    let mut rng = Rng(3);
    let mut state: [Fp; 16] = core::array::from_fn(|_| rng.fp());
    for _ in 0..100 {
        Poseidon2::permute(&mut state);
    }
    line("poseidon2.width16", &encode(&state));
    let mut state: [Fp; 12] = core::array::from_fn(|_| rng.fp());
    for _ in 0..100 {
        Poseidon2::permute12(&mut state);
    }
    line("poseidon2.width12", &encode(&state));
    let (states, partial) = Poseidon2::trace(&core::array::from_fn(|_| rng.fp()));
    elements(
        "poseidon2.trace",
        &[states.as_flattened(), &partial].concat(),
    );
    let mut x4: [[Fp; 4]; 16] = core::array::from_fn(|_| core::array::from_fn(|_| rng.fp()));
    for _ in 0..50 {
        Poseidon2::permute_x4(&mut x4);
    }
    elements("poseidon2.x4", x4.as_flattened());
    let x8: [[Fp; 8]; 16] = core::array::from_fn(|_| core::array::from_fn(|_| rng.fp()));
    elements(
        "poseidon2.x8.0",
        Poseidon2::permute_x8::<0>(&x8).as_flattened(),
    );
    elements(
        "poseidon2.x8.7",
        Poseidon2::permute_x8::<7>(&x8).as_flattened(),
    );
    elements(
        "poseidon2.x8.12",
        Poseidon2::permute_x8::<12>(&x8).as_flattened(),
    );
}

/// A whole session over any suite, as the protocols use it.
fn session<S: Suite>(
    name: &str,
    mode: u8,
    base: S::Digest,
    rng: &mut Rng,
    show: impl Fn(&S::Digest) -> Vec<u8>,
) {
    let mut t = S::session_with(mode, base, b"vectors", &[1, 2, 3]).unwrap();
    let mut states = show(&t.state());
    for i in 0..8u32 {
        let bytes: Vec<u8> = (0..i * 19).map(|k| k as u8).collect();
        t.absorb(b"bytes", i, &bytes).unwrap();
        let values: Vec<Ef> = (0..i * 3).map(|_| rng.ef()).collect();
        t.absorb_fields(b"fields", i, &values).unwrap();
        t.absorb_field(b"field", i, rng.ef()).unwrap();
        let d = t.state();
        t.absorb_digest(b"digest", i, &d).unwrap();
        let mut out = vec![t.challenge_field(b"coin", i).unwrap(); 1];
        out.extend([Ef::ZERO; 6]);
        t.challenge_fields(b"coins", i, &mut out[1..]).unwrap();
        out.push(
            t.challenge_field_with_filter(b"even", i, |x| x.0[1].as_u64() % 2 == 0)
                .unwrap(),
        );
        states.extend(encode(&out));
        let mut indices = [0; 9];
        t.challenge_indices(b"query", i, 4 * i, &mut indices)
            .unwrap();
        states.extend(words(&indices));
        let nonce = t.grind(i, 2 * i).unwrap();
        states.extend(nonce.to_be_bytes());
        states.extend(show(&t.state()));
    }
    line(&format!("session.{name}.{mode}"), &show(&t.state()));
    hashed(&format!("session.{name}.{mode}.all"), &states);
}

fn transcripts() {
    let mut rng = Rng(4);
    let domains = [
        Domain::Init,
        Domain::Absorb,
        Domain::Challenge,
        Domain::Leaf,
        Domain::Node,
        Domain::Grind,
    ];
    let data: Vec<u8> = (0..400u32).map(|i| (i * 13 + 5) as u8).collect();
    let mut digests = Vec::new();
    for (i, domain) in domains.into_iter().enumerate() {
        for n in 0..150 {
            digests.extend(K::hash(domain, &[&data[..i], &data[n..2 * n], &data[..n]]).unwrap());
        }
    }
    hashed("hash.frames", &digests);
    let values: Vec<Ef> = (0..100).map(|_| rng.ef()).collect();
    for n in [0, 1, 5, 99] {
        line(
            &format!("hash.fields.{n}"),
            &K::hash_fields(Domain::Absorb, &[b"x"], &values[..n]).unwrap(),
        );
    }
    let d: [Digest; 8] = core::array::from_fn(|_| rng.digest());
    let pairs = [
        (&d[0], &d[1]),
        (&d[2], &d[3]),
        (&d[4], &d[5]),
        (&d[6], &d[7]),
    ];
    line(
        "hash.nodes_x4",
        K::hash_nodes_x4(9, 31, pairs).unwrap().as_flattened(),
    );

    let statement: Vec<u8> = data[..65].to_vec();
    let mut t = Transcript::<K>::init(3, 4, d[0], d[1], &statement).unwrap();
    line("transcript.init", &t.state());
    for bits in [0, 1, 8, 13, 17] {
        let nonce = t.grind(bits, bits).unwrap();
        line(
            &format!("transcript.grind.{bits}"),
            &[&nonce.to_be_bytes()[..], &t.state()].concat(),
        );
    }
    let nonce = t.grind_from(5, 9, 1_000_003).unwrap();
    line(
        "transcript.grind_from",
        &[&nonce.to_be_bytes()[..], &t.state()].concat(),
    );
    for mode in [0, 1] {
        session::<K>("keccak", mode, d[2], &mut rng, |d| d.to_vec());
        session::<Poseidon2>(
            "stage_a",
            mode,
            core::array::from_fn(|_| rng.fp()),
            &mut rng,
            lanes,
        );
    }
    let description = StageATranscript::description(&[b"", b"vectors", &data[..100]]).unwrap();
    line("stage_a.description", &lanes(&description));
    for bits in [1, 10, 18] {
        let mut t = StageATranscript::new(description);
        let nonce = t.grind(0, bits).unwrap();
        line(
            &format!("stage_a.grind.{bits}"),
            &[&nonce.to_be_bytes()[..], &lanes(&t.state())].concat(),
        );
    }
}

fn merkle() {
    let mut rng = Rng(5);
    let fields: Vec<Fp> = (0..200).map(|_| rng.fp()).collect();
    let cubic: Vec<Ef> = (0..60).map(|_| rng.ef()).collect();
    line("merkle.leaf", &hash_leaf::<K>(1, 77, b"payload").unwrap());
    line(
        "merkle.field_leaf",
        &hash_field_leaf::<K, _>(1, 78, &cubic[..9]).unwrap(),
    );
    let four = hash_field_leaf_x4::<K, _>(
        2,
        [1, 2, 3, 1 << 31],
        [
            &fields[..40],
            &fields[40..80],
            &fields[80..120],
            &fields[120..160],
        ],
    )
    .unwrap();
    line("merkle.field_leaf_x4", four.as_flattened());

    let leaves: Vec<Digest> = (0..1 << 12)
        .map(|i| hash_leaf::<K>(6, i, &i.to_be_bytes()).unwrap())
        .collect();
    for log in [0u32, 1, 2, 5, 9, 12] {
        let tree = MerkleTree::<K>::from_leaf_digests(6, &leaves[..1 << log]).unwrap();
        line(&format!("merkle.binary.root.{log}"), &tree.root());
        let n = 1u64 << log;
        let mut indices = vec![0, n / 5, n / 3, n / 2, n - 1];
        indices.dedup();
        hashed(
            &format!("merkle.binary.open.{log}"),
            tree.open_multi(&indices).unwrap().as_flattened(),
        );
        if log >= FRONTIER_DEPTH {
            hashed(
                &format!("merkle.binary.frontier.{log}"),
                &tree.frontier_bytes(FRONTIER_DEPTH).unwrap(),
            );
            hashed(
                &format!("merkle.binary.short.{log}"),
                tree.open_multi_to_frontier(&indices, FRONTIER_DEPTH)
                    .unwrap()
                    .as_flattened(),
            );
        }
    }

    let mut digests = Vec::new();
    for n in 1..60 {
        digests.extend(lanes(&leaf(n as u64, &fields[..n]).unwrap()));
        digests.extend(lanes(&leaf(n as u64, &cubic[..n]).unwrap()));
    }
    hashed("merkle.quaternary.leaves", &digests);
    for n in [1, 16, 17, 50] {
        let rows = [0, 1, 2, 3].map(|i| &fields[50 * i..50 * i + n]);
        let out: Vec<u8> = leaf_x4([0, 1, 2, 3], rows)
            .unwrap()
            .iter()
            .flat_map(lanes)
            .collect();
        line(&format!("merkle.quaternary.leaf_x4.{n}"), &out);
    }
    let children: [[poseidon2::Digest; 4]; 4] = core::array::from_fn(|i| {
        core::array::from_fn(|j| core::array::from_fn(|k| fields[16 * i + 4 * j + k]))
    });
    line("merkle.quaternary.node", &lanes(&node(children[1])));
    line(
        "merkle.quaternary.node_x4",
        &node_x4(children).iter().flat_map(lanes).collect::<Vec<_>>(),
    );
    let hashes: Vec<poseidon2::Digest> = (0..4096)
        .map(|i| leaf(i, &[Fp::from_u64(i), fields[i as usize % 200]]).unwrap())
        .collect();
    for (used, count) in [
        (1usize, 1usize),
        (3, 4),
        (16, 16),
        (37, 256),
        (1025, 4096),
        (4096, 4096),
    ] {
        let tree = Poseidon2Merkle4::build_padded(hashes[..used].to_vec(), count).unwrap();
        line(
            &format!("merkle.quaternary.root.{used}.{count}"),
            &lanes(&tree.root()),
        );
        let n = count as u64;
        let mut indices = vec![0, n / 5, n / 3, n / 2, n - 1];
        indices.dedup();
        let path: Vec<u8> = tree
            .open(&indices)
            .unwrap()
            .iter()
            .flat_map(lanes)
            .collect();
        hashed(&format!("merkle.quaternary.open.{used}.{count}"), &path);
    }
}
