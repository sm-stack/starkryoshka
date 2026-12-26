use crate::{
    Error, MAX_BYTES, PRODUCTION, Publics, Q, Witness,
    air::{self, Consts},
    build,
    claims::{self, Pattern, Sink},
    layout::{
        CLAIM, CLAIM_IN, CLAIM_OUT, COIN, COLS, INVERSE, LAMBDA, LAYERS, NEXT, NEXT_COINS, NODES,
        NP, NT, PRODUCT, RHO, ROWS, SHIFT, USED, ZEROCHECK, block, layer_row, nodes, round, sel,
        selectors, slot,
    },
    native, prove, prove_within,
    script::{Positions, RATE},
    select, verify, verify_with,
};
use starkryoshka_adapter_common::{PublicInputs, ZkVmId};
use starkryoshka_beep::Params;
use starkryoshka_field::{Ef, Fp};
use starkryoshka_rvm::{Key, Policy, proof::public_words};

type Result<T = ()> = core::result::Result<T, Box<dyn std::error::Error>>;
type Edit = (&'static str, fn(&mut Publics));

fn fixture(name: &str) -> std::path::PathBuf {
    std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../rvm/fixtures")
        .join(name)
}

/// The production core proof of the RVM chain and its statement.
fn core() -> Result<(PublicInputs, Vec<u8>)> {
    let s = std::fs::read(fixture("core_n19.statement"))?;
    let public = PublicInputs {
        zkvm_id: match s[0] {
            3 => ZkVmId::LeanVm,
            _ => return Err("the core fixture wraps the leanVM-shaped statement".into()),
        },
        program_vkey: s[1..33].try_into()?,
        public_values_hash: s[33..65].try_into()?,
    };
    Ok((public, std::fs::read(fixture("core_n19.bin"))?))
}

fn witness() -> Result<(PublicInputs, Witness)> {
    let (public, proof) = core()?;
    Ok((public, build(&Key::CORE_SHRINK, public, &proof)?))
}

#[test]
fn shape_is_fixed() -> Result {
    let p = Policy::CORE_SHRINK_N19.schedule()?;
    assert_eq!(p.log_degree, 19);
    assert_eq!(p.log_inv_rate, 8);
    assert_eq!(p.folding_factors, [5, 5]);
    assert_eq!(p.domain_shrink, [2, 1]);
    assert_eq!(p.num_queries, Q.map(|q| u8::try_from(q).unwrap_or(0)));
    assert_eq!(p.grinding_bits_queries, [20, 20]);
    assert_eq!(Positions::new().blocks, NT);
    assert_eq!((NT, NP, USED), (321, 1105, 3471));
    assert_eq!(air::CONSTRAINTS, 260);
    Ok(())
}

/// Rows whose constraints do not vanish.
fn failures(table: &[Fp], consts: &Consts) -> Vec<usize> {
    failures_in(table, consts, 0..ROWS)
}

fn failures_in(table: &[Fp], consts: &Consts, rows: core::ops::Range<usize>) -> Vec<usize> {
    let get = |row: usize, col: usize| {
        if row < ROWS {
            Ef::from_base(table[slot(row, col)])
        } else {
            Ef::ZERO
        }
    };
    let alpha = Ef([Fp::from_u64(3), Fp::from_u64(5), Fp::from_u64(7)]);
    let aps = selectors();
    rows.filter(|&row| {
        let cur: [Ef; COLS] = core::array::from_fn(|c| get(row, c));
        let next: [Ef; NEXT.len()] = core::array::from_fn(|i| get(row + 1, NEXT[i]));
        let shift: [Ef; SHIFT.len()] = core::array::from_fn(|i| get(row + 3, SHIFT[i]));
        let s: [Ef; sel::COUNT] =
            core::array::from_fn(|i| Ef::from_u64(u64::from(select::contains(aps[i], row))));
        air::evaluate(&cur, &next, &shift, &s, consts, alpha) != Ef::ZERO
    })
    .collect()
}

/// Index of every claim that the table does not satisfy.
struct Check<'a> {
    table: &'a [Fp],
    acc: Ef,
    index: usize,
    failed: Vec<usize>,
}
impl Sink for Check<'_> {
    fn term(&mut self, row: usize, pattern: Pattern, coef: Ef) {
        pattern.each(|col, w| self.acc += coef * w * self.table[slot(row, col)]);
    }
    fn value(&mut self, v: Ef) {
        self.acc -= v;
    }
    fn end(&mut self) {
        if self.acc != Ef::ZERO {
            self.failed.push(self.index);
        }
        self.acc = Ef::ZERO;
        self.index += 1;
    }
}

fn failed_claims(table: &[Fp], public: PublicInputs, p: &Publics) -> Result<Vec<usize>> {
    let replay = native::replay(&Key::CORE_SHRINK, &public_words(public), p)?;
    let mut c = Check {
        table,
        acc: Ef::ZERO,
        index: 0,
        failed: Vec::new(),
    };
    claims::emit(
        &Positions::new(),
        &replay,
        p,
        Ef::ONE,
        Ef::from_u64(2),
        &mut c,
    );
    Ok(c.failed)
}

#[test]
#[cfg_attr(debug_assertions, ignore = "slow without optimisation")]
fn the_core_proof_satisfies_every_constraint_and_claim() -> Result {
    let (public, w) = witness()?;
    let consts = Consts::new(w.publics.coins, w.publics.roots);
    assert_eq!(failures(&w.table, &consts), Vec::<usize>::new());
    assert_eq!(
        failed_claims(&w.table, public, &w.publics)?,
        Vec::<usize>::new()
    );
    Ok(())
}

/// A changed cell in each region breaks a constraint or a claim.
#[test]
#[cfg_attr(debug_assertions, ignore = "slow without optimisation")]
fn every_region_is_bound() -> Result {
    let (public, w) = witness()?;
    let consts = Consts::new(w.publics.coins, w.publics.roots);
    let cells = [
        (0, 0),                   // statement lane
        (3 * 10, 5),              // transcript message lane
        (3 * (NT - 1) + 2, 40),   // last transcript output
        (3 * NT, 3),              // first leaf block
        (3 * (NT + 20) + 2, 48),  // chain index
        (block(0, 0), 7),         // leaf lane
        (block(0, 0), 54),        // round-zero fold value
        (block(0, 3) + 2, 20),    // digit
        (block(1, 2), 47),        // round-one low half
        (block(1, 2) + 1, 0),     // round-one high half
        (block(1, Q[1]) + 2, 17), // work digit
    ];
    for (row, col) in cells {
        let mut t = w.table.clone();
        t[slot(row, col)] += Fp::ONE;
        let rows = failures(&t, &consts);
        let claims = failed_claims(&t, public, &w.publics)?;
        assert!(
            !rows.is_empty() || !claims.is_empty(),
            "cell ({row}, {col}) is free"
        );
    }
    Ok(())
}

/// The cells with a nonzero weight in some claim.
struct Weighed {
    claim: Vec<Ef>,
    touched: Vec<usize>,
    bound: Vec<bool>,
}
impl Sink for Weighed {
    fn term(&mut self, row: usize, pattern: Pattern, coef: Ef) {
        pattern.each(|col, w| {
            let at = slot(row, col);
            self.claim[at] += coef * w;
            self.touched.push(at);
        });
    }
    fn value(&mut self, _: Ef) {}
    fn end(&mut self) {
        for at in self.touched.drain(..) {
            self.bound[at] |= self.claim[at] != Ef::ZERO;
            self.claim[at] = Ef::ZERO;
        }
    }
}

/// Every cell of the lookup argument that carries a value is bound: the
/// messages and nodes, their copies, the coins, the claims and the products.
#[test]
#[cfg_attr(debug_assertions, ignore = "slow without optimisation")]
fn the_lookup_argument_is_bound() -> Result {
    let (public, w) = witness()?;
    let consts = Consts::new(w.publics.coins, w.publics.roots);
    let third = |perm: usize| 3 * perm + 2;
    let mut cells = Vec::new();
    for layer in 0..=LAYERS {
        let row = layer_row(layer);
        for col in [
            NODES,
            NODES + 11,
            NODES + 12,
            NODES + 23,
            NEXT_COINS,
            NEXT_COINS + 4,
            NEXT_COINS + 8,
            CLAIM_IN + 1,
            LAMBDA + 2,
            CLAIM_OUT,
            INVERSE + 1,
        ] {
            cells.push((row, col));
        }
        cells.push((3 * nodes(layer), 2));
        cells.push((3 * nodes(layer) + 3, 9));
        for j in 0..2 * layer {
            let perm = round(layer, j);
            cells.push((3 * perm, 7));
            cells.push((third(perm), CLAIM + 1));
            cells.push((third(perm), COIN + 2));
            cells.push((third(perm - 1), RHO));
        }
        if layer < LAYERS {
            cells.push((third(nodes(layer) + 1), CLAIM));
        }
    }
    for perm in ZEROCHECK - 1..ZEROCHECK + 25 {
        cells.push((third(perm), RHO + 1));
        cells.push((third(perm), PRODUCT + 2));
    }
    // Honest claims hold, so a change of one cell breaks every claim that
    // weighs it. Constraints read a cell from its row and three rows before.
    let mut weighed = Weighed {
        claim: vec![Ef::ZERO; crate::layout::SIZE],
        touched: Vec::new(),
        bound: vec![false; crate::layout::SIZE],
    };
    let replay = native::replay(&Key::CORE_SHRINK, &public_words(public), &w.publics)?;
    let pos = Positions::new();
    claims::emit(&pos, &replay, &w.publics, Ef::ONE, Ef::TWO, &mut weighed);
    let mut t = w.table;
    for (row, col) in cells {
        let at = slot(row, col);
        t[at] += Fp::ONE;
        let near = row.saturating_sub(3)..row + 1;
        assert!(
            weighed.bound[at] || !failures_in(&t, &consts, near).is_empty(),
            "cell ({row}, {col}) is free"
        );
        t[at] -= Fp::ONE;
    }
    Ok(())
}

fn check_rejections(params: &Params, public: PublicInputs, proof: &[u8]) {
    assert!(verify_with(params, public, proof).is_ok());
    let mut changed = public;
    changed.program_vkey[31] ^= 1;
    assert!(verify_with(params, changed, proof).is_err());
    changed = public;
    changed.public_values_hash[0] ^= 1;
    assert!(verify_with(params, changed, proof).is_err());
    changed = public;
    changed.zkvm_id = ZkVmId::Sp1;
    assert!(verify_with(params, changed, proof).is_err());
    assert!(verify_with(params, public, &proof[..proof.len() - 1]).is_err());
    let mut long = proof.to_vec();
    long.push(0);
    assert!(verify_with(params, public, &long).is_err());
    let mut bad = proof.to_vec();
    // Root, roots and values of the publics, row answers, zerocheck,
    // openings and the BEEP body.
    let start = 32 + Publics::LEN;
    for i in [
        5,
        40,
        32 + 72 + 7,
        32 + 72 + 24 * 100 + 1,
        start - 1,
        start + 30,
        start + 96 + 50,
        start + 96 + 24 * 96 + 10,
        proof.len() / 2,
        proof.len() - 9,
    ] {
        bad[i] ^= 1;
        assert!(
            verify_with(params, public, &bad).is_err(),
            "accepted flip at {i}"
        );
        bad[i] ^= 1;
    }
}

#[test]
#[cfg_attr(debug_assertions, ignore = "slow without optimisation")]
fn fast_round_trip_and_rejections() -> Result {
    let (public, proof) = core()?;
    let now = std::time::Instant::now();
    let proved = prove(Params::TEST, &Key::CORE_SHRINK, public, &proof)?;
    std::println!(
        "Stage B RVM (test BEEP): {} bytes in {:?}",
        proved.bytes.len(),
        now.elapsed()
    );
    assert_eq!(
        verify_with(&Params::TEST, public, &proved.bytes)?,
        proved.publics
    );
    check_rejections(&Params::TEST, public, &proved.bytes);
    assert!(verify(public, &proved.bytes).is_err());
    Ok(())
}

/// The length bound is exclusive and the prover refuses to exceed it.
#[test]
#[cfg_attr(debug_assertions, ignore = "slow without optimisation")]
fn proof_length_bound() -> Result {
    let (public, proof) = core()?;
    let key = Key::CORE_SHRINK;
    let free = prove_within(Params::TEST, &key, public, &proof, usize::MAX)?;
    let len = free.bytes.len();
    assert!(len < MAX_BYTES);
    // The first nonce already meets a target of `len`, so the proof is the
    // same, one byte under the bound.
    let tight = prove_within(Params::TEST, &key, public, &proof, len + 1)?;
    assert_eq!(tight.bytes, free.bytes);
    // No nonce gives an opening shorter than the publics.
    let max = 4_000;
    match prove_within(Params::TEST, &key, public, &proof, max) {
        Err(Error::ProofTooLarge { len: got, max: m }) => {
            assert_eq!(m, max);
            assert!(got >= max && got <= len);
        }
        Err(e) => return Err(format!("expected ProofTooLarge, got {e:?}").into()),
        Ok(p) => return Err(format!("a proof of {} bytes passed", p.bytes.len()).into()),
    }
    Ok(())
}

#[test]
#[cfg_attr(debug_assertions, ignore = "slow without optimisation")]
fn a_false_inner_proof_is_refused() -> Result {
    let (public, mut proof) = core()?;
    proof[40] ^= 1;
    assert!(prove(Params::TEST, &Key::CORE_SHRINK, public, &proof).is_err());
    let (public, proof) = core()?;
    let mut other = public;
    other.public_values_hash[5] ^= 1;
    assert!(matches!(
        prove(Params::TEST, &Key::CORE_SHRINK, other, &proof),
        Err(Error::Inner)
    ));
    Ok(())
}

/// The production schedule. `STAGE_B_RVM_OUTPUT` names a file for the proof.
#[test]
#[ignore = "production proof of work and domains"]
fn production() -> Result {
    let (public, proof) = core()?;
    let now = std::time::Instant::now();
    let proved = prove(PRODUCTION, &Key::CORE_SHRINK, public, &proof)?;
    std::println!(
        "Stage B RVM: {} bytes in {:?}",
        proved.bytes.len(),
        now.elapsed()
    );
    assert!(proved.bytes.len() < MAX_BYTES);
    let now = std::time::Instant::now();
    verify(public, &proved.bytes)?;
    std::println!("verified in {:?}", now.elapsed());
    if let Some(path) = std::env::var_os("STAGE_B_RVM_OUTPUT") {
        std::fs::write(path, &proved.bytes)?;
    }
    check_rejections(&PRODUCTION, public, &proved.bytes);
    Ok(())
}

/// Every kind of published value is checked: by the native replay or by a
/// claim on the table.
#[test]
#[cfg_attr(debug_assertions, ignore = "slow without optimisation")]
fn every_public_value_is_bound() -> Result {
    let (public, w) = witness()?;
    let edits: [Edit; 15] = [
        ("root", |p| p.roots[1][1] += Fp::ONE),
        ("first", |p| p.first += Fp::ONE),
        ("bus", |p| p.bus[1] += Ef::ONE),
        ("term", |p| p.term[4] += Ef::ONE),
        ("lambda", |p| p.lambda += Ef::ONE),
        ("alpha", |p| p.alpha += Ef::ONE),
        ("point", |p| p.point[7] += Ef::ONE),
        ("main opening", |p| p.main[70] += Ef::ONE),
        ("eta", |p| p.eta += Ef::ONE),
        ("claim coin", |p| p.beta += Ef::ONE),
        ("coin", |p| p.coins[17] += Ef::ONE),
        ("ood", |p| p.ood += Ef::ONE),
        ("gamma", |p| p.gamma0 += Ef::ONE),
        ("last gamma", |p| p.gamma1 += Ef::ONE),
        ("v", |p| p.v += Ef::ONE),
    ];
    for (name, edit) in edits {
        let mut p = w.publics;
        edit(&mut p);
        let rejected = match failed_claims(&w.table, public, &p) {
            Ok(failed) => !failed.is_empty(),
            Err(_) => true,
        };
        let consts = Consts::new(p.coins, p.roots);
        assert!(
            rejected || !failures(&w.table, &consts).is_empty(),
            "{name} is free"
        );
    }
    Ok(())
}

/// Every private prover value is bound by a claim, not only by the
/// permutation constraints: a changed lane of each kind fails a claim.
#[test]
#[cfg_attr(debug_assertions, ignore = "slow without optimisation")]
fn every_private_value_is_bound_by_a_claim() -> Result {
    let (public, w) = witness()?;
    let pos = Positions::new();
    let kinds = [
        ("zerocheck message", pos.zc[0][0]),
        ("zerocheck message", pos.zc[12][7]),
        ("sumcheck message", pos.sc[3][1]),
        ("sumcheck message", pos.sc[18][0]),
        ("ood answer", pos.ood),
        ("round-zero answer", pos.answers[0][Q[0] - 1]),
        ("round-one answer", pos.answers[1][0]),
    ];
    for (name, (b, t)) in kinds {
        for limb in 0..3 {
            assert!(3 * t + limb < RATE);
            let mut table = w.table.clone();
            table[slot(3 * b, 3 * t + limb)] += Fp::ONE;
            assert!(
                !failed_claims(&table, public, &w.publics)?.is_empty(),
                "{name} at block {b} triple {t} limb {limb} is free"
            );
        }
    }
    Ok(())
}

/// The largest power of the batching coin, `functional_degree` in soundcalc.
#[test]
#[cfg_attr(debug_assertions, ignore = "slow without optimisation")]
fn functional_degree_is_pinned() -> Result {
    struct Nothing;
    impl Sink for Nothing {
        fn term(&mut self, _: usize, _: Pattern, _: Ef) {}
        fn value(&mut self, _: Ef) {}
    }
    let (public, w) = witness()?;
    let replay = native::replay(&Key::CORE_SHRINK, &public_words(public), &w.publics)?;
    let used = claims::emit(
        &Positions::new(),
        &replay,
        &w.publics,
        Ef::ONE,
        Ef::TWO,
        &mut Nothing,
    );
    let degree = crate::layout::OPENINGS as u64 + used - 1;
    std::println!("functional degree {degree}");
    assert_eq!(degree, crate::FUNCTIONAL_DEGREE);
    Ok(())
}

fn statement_fixture(name: &str) -> Result<PublicInputs> {
    let s = std::fs::read(fixture(name))?;
    if s.len() != 65 || s[0] != ZkVmId::LeanVm as u8 {
        return Err("statement fixture".into());
    }
    Ok(PublicInputs {
        zkvm_id: ZkVmId::LeanVm,
        program_vkey: s[1..33].try_into()?,
        public_values_hash: s[33..65].try_into()?,
    })
}

/// The tail of the chain, proved from scratch: the n20 shrink proof is
/// verified by the core program, whose n19 proof is wrapped by Stage B BEEP
/// n18 and checked by the native verifier. The core proof must equal its
/// fixture byte for byte.
#[test]
#[ignore = "proves the core machine (about 5 s, 0.4 GB) and production Stage B"]
fn pipeline_from_the_shrink_proof() -> Result {
    use starkryoshka_rvm::{
        layout::Layout,
        recursion::{ProofReader, complete, shrink},
    };
    let program = std::fs::read(fixture("shrink_n20.program"))?;
    let key = Key {
        policy: Policy::SHRINK_N20,
        layout: Layout::SHRINK_N20,
        program: starkryoshka_transcript::poseidon2::decode(program.as_slice().try_into()?)
            .ok_or("program digest")?,
    };
    let public = statement_fixture("shrink_n20.statement")?;
    let bytes = std::fs::read(fixture("shrink_n20.bin"))?;
    starkryoshka_rvm::verify(&key, public, &bytes)?;
    let now = std::time::Instant::now();
    let (outer, circuit) = shrink(&key, public, &mut ProofReader::new(&bytes))?;
    let finished = complete(Policy::CORE_SHRINK_N19, circuit)?;
    let core_key = Key {
        policy: Policy::CORE_SHRINK_N19,
        layout: finished.layout,
        program: finished.program_digest(),
    };
    assert_eq!(core_key, Key::CORE_SHRINK);
    assert_eq!(outer, statement_fixture("core_n19.statement")?);
    let core = starkryoshka_rvm::prove(&core_key, outer, &finished.trace())?;
    std::println!("core n19: {} bytes in {:?}", core.len(), now.elapsed());
    assert_eq!(core, std::fs::read(fixture("core_n19.bin"))?);
    let now = std::time::Instant::now();
    let proved = prove(PRODUCTION, &core_key, outer, &core)?;
    std::println!(
        "Stage B RVM: {} bytes in {:?}",
        proved.bytes.len(),
        now.elapsed()
    );
    assert!(proved.bytes.len() < MAX_BYTES);
    let publics = verify(outer, &proved.bytes)?;
    // The outer statement carries the adapter's zkVM and output through.
    assert_eq!(outer.zkvm_id, ZkVmId::LeanVm);
    assert_eq!(outer.public_values_hash, public.public_values_hash);
    assert_eq!(publics, proved.publics);
    Ok(())
}

/// A dedicated relation in place of the generic adapter: its n24 proof is
/// shrunk onto the fixed n20 machine, whose proof the unchanged core
/// program verifies, and Stage B wraps the core proof below the bound.
#[test]
#[ignore = "proves a dedicated n24 relation, its n20 shrink, the core and production Stage B"]
fn pipeline_from_a_dedicated_air() -> Result {
    use starkryoshka_rvm::{
        example::{Counter, statement, trace},
        layout::Layout,
        recursion::{ProofReader, complete, shrink},
    };
    let inner = Key {
        policy: Policy::ADAPTER_N24,
        layout: Counter { row_log: 18 },
        program: Counter::PROGRAM,
    };
    let public = statement(5, 1 << 18);
    let now = std::time::Instant::now();
    let bytes = starkryoshka_rvm::prove(&inner, public, &trace(inner.layout, 5))?;
    std::println!(
        "dedicated n24: {} bytes in {:?}",
        bytes.len(),
        now.elapsed()
    );
    starkryoshka_rvm::verify(&inner, public, &bytes)?;
    let (middle, circuit) = shrink(&inner, public, &mut ProofReader::new(&bytes))?;
    let finished = complete(Policy::SHRINK_N20, circuit)?;
    let shrink_key = Key {
        policy: Policy::SHRINK_N20,
        layout: finished.layout,
        program: finished.program_digest(),
    };
    assert_eq!(shrink_key.layout, Layout::SHRINK_N20);
    let now = std::time::Instant::now();
    let bytes = starkryoshka_rvm::prove(&shrink_key, middle, &finished.trace())?;
    std::println!("shrink n20: {} bytes in {:?}", bytes.len(), now.elapsed());
    starkryoshka_rvm::verify(&shrink_key, middle, &bytes)?;
    let (outer, circuit) = shrink(&shrink_key, middle, &mut ProofReader::new(&bytes))?;
    let finished = complete(Policy::CORE_SHRINK_N19, circuit)?;
    let core_key = Key {
        policy: Policy::CORE_SHRINK_N19,
        layout: finished.layout,
        program: finished.program_digest(),
    };
    assert_eq!(core_key, Key::CORE_SHRINK);
    let core = starkryoshka_rvm::prove(&core_key, outer, &finished.trace())?;
    let now = std::time::Instant::now();
    let proved = prove(PRODUCTION, &core_key, outer, &core)?;
    std::println!(
        "Stage B RVM: {} bytes in {:?}",
        proved.bytes.len(),
        now.elapsed()
    );
    assert!(proved.bytes.len() < MAX_BYTES);
    assert_eq!(verify(outer, &proved.bytes)?, proved.publics);
    assert_eq!(outer.public_values_hash, public.public_values_hash);
    if let Some(path) = std::env::var_os("STAGE_B_RVM_COUNTER_OUTPUT") {
        let path = std::path::PathBuf::from(path);
        std::fs::write(path.with_extension("bin"), &proved.bytes)?;
        std::fs::write(path.with_extension("statement"), statement_bytes(outer))?;
    }
    Ok(())
}

/// A statement as 65 bytes: the zkVM, the program key and the public values
/// hash.
fn statement_bytes(p: PublicInputs) -> Vec<u8> {
    let mut out = vec![p.zkvm_id as u8];
    out.extend(p.program_vkey);
    out.extend(p.public_values_hash);
    out
}

fn own_fixture(name: &str) -> Result<Vec<u8>> {
    let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("fixtures")
        .join(name);
    Ok(std::fs::read(path)?)
}

fn statement_of(b: &[u8]) -> Result<PublicInputs> {
    if b.len() != 65 || b[0] != ZkVmId::LeanVm as u8 {
        return Err("statement fixture".into());
    }
    Ok(PublicInputs {
        zkvm_id: ZkVmId::LeanVm,
        program_vkey: b[1..33].try_into()?,
        public_values_hash: b[33..].try_into()?,
    })
}

/// The checked-in production proofs, which L1 must accept as well: the
/// generic chain (`production.bin`, 39,360 bytes) and the dedicated
/// `Counter` chain (`counter.bin`, 39,776 bytes). Regenerate them with the
/// ignored `production` and `pipeline_from_a_dedicated_air` tests and
/// `STAGE_B_RVM_OUTPUT` / `STAGE_B_RVM_COUNTER_OUTPUT`.
#[test]
fn the_production_fixtures_verify() -> Result {
    for (name, len) in [("production", 39_360), ("counter", 39_776)] {
        let proof = own_fixture(&format!("{name}.bin"))?;
        let public = statement_of(&own_fixture(&format!("{name}.statement"))?)?;
        assert_eq!(proof.len(), len);
        verify(public, &proof)?;
        let mut other = public;
        other.public_values_hash[31] ^= 1;
        assert!(verify(other, &proof).is_err());
    }
    Ok(())
}

/// The public verifier refuses 40,000 bytes before reading them and reads
/// 39,999: a valid proof padded to that length fails as trailing bytes.
#[test]
fn the_verifier_bounds_the_length() -> Result {
    let proof = own_fixture("production.bin")?;
    let public = statement_of(&own_fixture("production.statement")?)?;
    for len in [MAX_BYTES - 1, MAX_BYTES, MAX_BYTES + 1] {
        let mut padded = proof.clone();
        padded.resize(len, 0);
        let got = verify(public, &padded);
        if len < MAX_BYTES {
            // Trailing bytes after the opening.
            assert_eq!(
                got.err(),
                Some(Error::Beep(starkryoshka_beep::Error::Encoding))
            );
        } else {
            assert_eq!(
                got.err(),
                Some(Error::ProofTooLarge {
                    len,
                    max: MAX_BYTES
                })
            );
        }
    }
    // Any 40,000 bytes are refused for their length alone.
    let junk = vec![0xa5; MAX_BYTES];
    assert_eq!(
        verify(public, &junk).err(),
        Some(Error::ProofTooLarge {
            len: MAX_BYTES,
            max: MAX_BYTES
        })
    );
    Ok(())
}

/// `tarn/stage-b-rvm/src/RvmParams.lean`, which the kernel-checked
/// soundness instance reads, states the parameters of this crate.
#[test]
fn the_lean_parameters_match_the_crate() -> Result {
    use crate::layout::{LOG, OPENINGS, ROW_LOG};
    use crate::verifier::Outer;
    use starkryoshka_beep::{DEEP, FOLD};
    let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../tarn/stage-b-rvm/src/RvmParams.lean");
    let src = std::fs::read_to_string(path).map_err(|_| Error::Statement)?;
    // `def name : Nat := a + b + ...` with literal summands only.
    let value = |name: &str| -> Result<usize> {
        let prefix = format!("def {name} : Nat := ");
        let line = src.lines().find_map(|l| l.strip_prefix(prefix.as_str()));
        let mut sum = 0;
        for term in line.ok_or(Error::Statement)?.split('+') {
            sum += term.trim().parse::<usize>().map_err(|_| Error::Statement)?;
        }
        Ok(sum)
    };
    assert_eq!(value("logDegree")?, LOG);
    assert_eq!(value("fold0")?, Outer::K0);
    assert_eq!(value("fold1")?, FOLD);
    assert_eq!([value("queries0")?, value("queries1")?], PRODUCTION.queries);
    assert_eq!(
        [value("work0")?, value("work1")?].map(u32::try_from),
        PRODUCTION.work.map(Ok)
    );
    // Domains: row length plus inverse rate.
    let rows = [LOG - Outer::K0, LOG - Outer::K0 - FOLD];
    assert_eq!(
        [rows[0] + value("invRate0")?, rows[1] + value("invRate1")?].map(u32::try_from),
        PRODUCTION.domain_log.map(Ok)
    );
    assert_eq!(value("deep")?, DEEP);
    assert_eq!(value("airRowLog")?, ROW_LOG);
    assert_eq!(value("airConstraints")?, air::CONSTRAINTS);
    // The zerocheck messages carry every coefficient but the constant.
    assert_eq!(value("airDegree")?, crate::DEGREE);
    assert_eq!(value("openings")?, OPENINGS);
    assert_eq!(
        u64::try_from(value("functionalDegree")?),
        Ok(crate::FUNCTIONAL_DEGREE)
    );
    Ok(())
}

/// Records the intermediate values of the verifier as hex strings: an
/// extension element as its 24-byte wire form, bytes as they are.
#[derive(Default)]
struct Recorder(Vec<(&'static str, Vec<String>)>);

impl crate::verifier::Probe for Recorder {
    fn fields(&mut self, name: &'static str, values: &[Ef]) {
        let hex = values.iter().map(|v| hex(&v.to_be_bytes())).collect();
        self.0.push((name, hex));
    }
    fn bytes(&mut self, name: &'static str, values: &[u8]) {
        self.0.push((name, vec![hex(values)]));
    }
}

pub(crate) fn hex(bytes: &[u8]) -> String {
    use core::fmt::Write as _;
    let mut out = String::with_capacity(2 * bytes.len());
    for b in bytes {
        let _ = out.write_fmt(format_args!("{b:02x}"));
    }
    out
}

/// The call that `ProgramChainRegistry` makes to the core for a statement
/// and a proof: `verify(bytes)` of the 96-byte header
/// `abi.encode(uint256(zkvmId), V, publicValuesHash)` and the proof.
fn core_calldata(statement: &[u8], proof: &[u8]) -> Vec<u8> {
    let mut input = vec![0; 31];
    input.extend(statement);
    input.extend(proof);
    let mut out = vec![0x8e, 0x76, 0x0a, 0xfe];
    let mut word = [0u8; 32];
    word[31] = 32;
    out.extend(word);
    let mut length = [0u8; 32];
    length[24..].copy_from_slice(&(input.len() as u64).to_be_bytes());
    out.extend(length);
    out.extend(&input);
    out.resize(out.len() + (32 - input.len() % 32) % 32, 0);
    out
}

/// Gate G1 of the Tarn port: the intermediate values of the verifier on both
/// production fixtures, written as JSON next to the core calldata to
/// `$STAGE_B_RVM_G1_OUTPUT/<name>.{json,calldata}` when that is set. The
/// Lean harness of `tarn/stage-b-rvm` computes the same values from the
/// calldata and `scripts/stage_b_rvm.py replay` compares them.
#[test]
fn intermediates_for_the_lean_port() -> Result {
    let out = std::env::var_os("STAGE_B_RVM_G1_OUTPUT").map(std::path::PathBuf::from);
    for name in ["production", "counter"] {
        let proof = own_fixture(&format!("{name}.bin"))?;
        let statement = own_fixture(&format!("{name}.statement"))?;
        let public = statement_of(&statement)?;
        let mut recorder = Recorder::default();
        crate::verifier::verify_probed(&PRODUCTION, public, &proof, &mut recorder)?;
        assert_eq!(recorder.0.len(), 28);
        if let Some(dir) = &out {
            let body: Vec<String> = recorder
                .0
                .iter()
                .map(|(k, v)| {
                    let list: Vec<String> = v.iter().map(|x| format!("\"{x}\"")).collect();
                    format!("  \"{k}\": [{}]", list.join(", "))
                })
                .collect();
            std::fs::create_dir_all(dir)?;
            std::fs::write(
                dir.join(format!("{name}.json")),
                format!("{{\n{}\n}}\n", body.join(",\n")),
            )?;
            std::fs::write(
                dir.join(format!("{name}.calldata")),
                core_calldata(&statement, &proof),
            )?;
        }
    }
    Ok(())
}

/// One mutation: name, fixture, zkVM word, offset, bytes put there, length.
type Mutation = (String, usize, [u8; 32], usize, Vec<u8>, usize);

/// Mutation vectors for the L1 parity of `tarn/stage-b-rvm` (M2B.4): each
/// case changes one fixture by writing `put` at byte `at` of the proof,
/// then resizing the proof to `len` (zero filled), and calls the core with
/// the zkVM word `zkvm`. Rust rejects every case; the Foundry suite and the
/// Lean harness replay the file and must reject them too. Words of 256 and
/// more have no Rust statement (`ZkVmId` is a byte), so Rust checks those
/// cases with the fixture's own zkVM changed to `Sp1`.
/// `STAGE_B_RVM_MUTATIONS_OUTPUT=<path>` rewrites the file; otherwise the
/// checked-in file must match.
#[test]
#[cfg_attr(debug_assertions, ignore = "slow without optimisation")]
#[expect(clippy::too_many_lines, reason = "one list of cases")]
fn mutation_vectors_for_the_l1_parity() -> Result {
    use crate::verifier::ZERO_BYTES;
    use core::fmt::Write as _;
    const P: u64 = 0xffff_ffff_0000_0001;
    let names = ["production", "counter"];
    let fixtures: Vec<(PublicInputs, Vec<u8>)> = names
        .iter()
        .map(|n| -> Result<_> {
            Ok((
                statement_of(&own_fixture(&format!("{n}.statement"))?)?,
                own_fixture(&format!("{n}.bin"))?,
            ))
        })
        .collect::<Result<_>>()?;
    let fields = 32 + 72;
    let deep = 32 + Publics::LEN;
    let zero = deep + 96;
    let openings = zero + ZERO_BYTES - crate::layout::OPENINGS * 24;
    let pcs = deep + 96 + ZERO_BYTES;
    let mut cases: Vec<Mutation> = Vec::new();
    let word = |v: u8| {
        let mut w = [0u8; 32];
        w[31] = v;
        w
    };
    let leanvm = word(ZkVmId::LeanVm as u8);
    for (f, (_, proof)) in fixtures.iter().enumerate() {
        let len = proof.len();
        let flip = |at: usize| alloc::vec![proof[at] ^ 1];
        let places = [
            ("root", 5),
            ("publics.roots", 32 + 7),
            ("publics.first", 32 + 64 + 7),
            ("publics.fields", fields + 24 * 64 + 3),
            ("publics.last", deep - 1),
            ("y0", deep + 30),
            ("zerocheck", zero + 50),
            ("zerocheck.last", openings - 1),
            ("openings", openings + 24 * 45 + 9),
            ("openings.last", pcs - 1),
            ("beep.sumcheck0", pcs + 1),
            ("beep.split0", pcs + 144 * 5 + 100),
            ("beep.root1", pcs + 864 + 3),
            ("beep.y1", pcs + 896 + 70),
            ("beep.nonce0", pcs + 992 + 7),
            ("beep.leaf0", pcs + 1000 + 300),
            ("last", len - 1),
        ];
        for (name, at) in places {
            cases.push((format!("{}.{name}", names[f]), f, leanvm, at, flip(at), len));
        }
        if f == 0 {
            // A flip every 1,009 bytes reaches every region of the opening.
            for at in (3..len).step_by(1009) {
                cases.push((
                    format!("production.grid.{at}"),
                    f,
                    leanvm,
                    at,
                    flip(at),
                    len,
                ));
            }
        }
        cases.push((
            format!("{}.truncated", names[f]),
            f,
            leanvm,
            0,
            alloc::vec![],
            len - 1,
        ));
        cases.push((
            format!("{}.trailing", names[f]),
            f,
            leanvm,
            0,
            alloc::vec![],
            len + 1,
        ));
        cases.push((
            format!("{}.39999", names[f]),
            f,
            leanvm,
            0,
            alloc::vec![],
            MAX_BYTES - 1,
        ));
        cases.push((
            format!("{}.40000", names[f]),
            f,
            leanvm,
            0,
            alloc::vec![],
            MAX_BYTES,
        ));
        cases.push((
            format!("{}.zkvm.sp1", names[f]),
            f,
            word(ZkVmId::Sp1 as u8),
            0,
            alloc::vec![],
            len,
        ));
        let mut big = word(ZkVmId::LeanVm as u8);
        big[30] = 1;
        cases.push((
            format!("{}.zkvm.256+3", names[f]),
            f,
            big,
            0,
            alloc::vec![],
            len,
        ));
        big = [0; 32];
        big[0] = 0x80;
        big[31] = ZkVmId::LeanVm as u8;
        cases.push((
            format!("{}.zkvm.2^255+3", names[f]),
            f,
            big,
            0,
            alloc::vec![],
            len,
        ));
        // x + p for a canonical limb x < 2^32 - 1, the first of each region
        // that has one (random coins and digests have none).
        let regions = [
            ("first", 32 + 64, fields),
            ("publics", fields, deep),
            ("openings", openings, pcs),
            ("leaf0", pcs + 1000, pcs + 1000 + 512),
        ];
        let mut found = 0;
        for (name, from, to) in regions {
            let small = (from..to).step_by(8).find_map(|at| {
                let x = u64::from_be_bytes(proof[at..at + 8].try_into().ok()?);
                (x < 0xffff_ffff).then_some((at, x))
            });
            if let Some((at, x)) = small {
                found += 1;
                cases.push((
                    format!("{}.noncanonical.{name}", names[f]),
                    f,
                    leanvm,
                    at,
                    (x + P).to_be_bytes().to_vec(),
                    len,
                ));
            }
        }
        assert!(found >= 1, "{}: no limb below 2^32 - 1", names[f]);
        // A limb of 2^64 - 1, the largest noncanonical value, in each region
        // of field elements.
        for (name, at) in [
            ("publics", fields + 24 * 7),
            ("y0", deep + 24),
            ("zerocheck", zero + 24 * 9 + 8),
            ("openings", openings + 24 * 3 + 16),
            ("beep.sumcheck0", pcs + 24),
            ("beep.y1", pcs + 896 + 48),
            ("beep.leaf0", pcs + 1000 + 8 * 9),
        ] {
            cases.push((
                format!("{}.noncanonical.max.{name}", names[f]),
                f,
                leanvm,
                at,
                alloc::vec![0xff; 8],
                len,
            ));
        }
    }
    // Rust rejects every case.
    for (name, f, zkvm, at, put, len) in &cases {
        let (mut public, proof) = fixtures[*f].clone();
        let mut bad = proof.clone();
        bad[*at..*at + put.len()].copy_from_slice(put);
        bad.resize(*len, 0);
        if zkvm[..31] != [0; 31] || zkvm[31] != public.zkvm_id as u8 {
            public.zkvm_id = ZkVmId::Sp1;
        }
        assert!(verify(public, &bad).is_err(), "Rust accepts {name}");
    }
    for (public, proof) in &fixtures {
        verify(*public, proof)?;
    }
    let hex = |b: &[u8]| {
        b.iter().fold(String::from("0x"), |mut s, x| {
            let _ = write!(s, "{x:02x}");
            s
        })
    };
    let list = |items: Vec<String>| format!("[{}]", items.join(", "));
    let mut json = String::from("{\n");
    let _ = writeln!(
        json,
        "  \"names\": {},",
        list(cases.iter().map(|c| format!("\"{}\"", c.0)).collect())
    );
    let _ = writeln!(
        json,
        "  \"fixtures\": {},",
        list(cases.iter().map(|c| c.1.to_string()).collect())
    );
    let _ = writeln!(
        json,
        "  \"zkvm\": {},",
        list(cases.iter().map(|c| format!("\"{}\"", hex(&c.2))).collect())
    );
    let _ = writeln!(
        json,
        "  \"at\": {},",
        list(cases.iter().map(|c| c.3.to_string()).collect())
    );
    let _ = writeln!(
        json,
        "  \"put\": {},",
        list(cases.iter().map(|c| format!("\"{}\"", hex(&c.4))).collect())
    );
    let _ = writeln!(
        json,
        "  \"len\": {}",
        list(cases.iter().map(|c| c.5.to_string()).collect())
    );
    json += "}\n";
    let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../tarn/stage-b-rvm/contracts/test/fixtures/mutations.json");
    if let Some(out) = std::env::var_os("STAGE_B_RVM_MUTATIONS_OUTPUT") {
        std::fs::write(out, &json)?;
    } else {
        assert_eq!(std::fs::read_to_string(path)?, json);
    }
    Ok(())
}

mod track2;
