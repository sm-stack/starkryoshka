use crate::{
    Error, PRODUCTION, Publics, Q, Witness,
    air::{self, Consts},
    build,
    claims::{self, Pattern, Sink},
    layout::{COLS, NEXT, NP, NT, ROWS, SHIFT, USED, block, sel, selectors, slot},
    native, prove,
    script::{Positions, RATE},
    select, verify,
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
    assert_eq!(p.log_inv_rate, 10);
    assert_eq!(p.folding_factors, [5, 5]);
    assert_eq!(p.domain_shrink, [2, 1]);
    assert_eq!(p.num_queries, Q.map(|q| u8::try_from(q).unwrap_or(0)));
    assert_eq!(p.grinding_bits_queries, [22, 20]);
    assert_eq!(Positions::new().blocks, NT);
    assert_eq!((NT, NP, USED), (241, 1273, 3948));
    assert_eq!(air::CONSTRAINTS, 258);
    Ok(())
}

/// Rows whose constraints do not vanish.
fn failures(table: &[Fp], consts: &Consts) -> Vec<usize> {
    let get = |row: usize, col: usize| {
        if row < ROWS {
            Ef::from_base(table[slot(row, col)])
        } else {
            Ef::ZERO
        }
    };
    let alpha = Ef([Fp::from_u64(3), Fp::from_u64(5), Fp::from_u64(7)]);
    let aps = selectors();
    (0..ROWS)
        .filter(|&row| {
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
    let replay = native::replay(&Key::CORE_SHRINK, &public_words(public)?, p)?;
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
        (3 * NT, 3),              // first aux leaf block
        (3 * (NT + 20) + 2, 48),  // chain index
        (block(0, 0), 7),         // aux leaf lane
        (block(0, 0) + 1, 54),    // main fold value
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

fn check_rejections(params: &Params, public: PublicInputs, proof: &[u8]) {
    assert!(verify(params, public, proof).is_ok());
    let mut changed = public;
    changed.program_vkey[31] ^= 1;
    assert!(verify(params, changed, proof).is_err());
    changed = public;
    changed.public_values_hash[0] ^= 1;
    assert!(verify(params, changed, proof).is_err());
    changed = public;
    changed.zkvm_id = ZkVmId::Sp1;
    assert!(verify(params, changed, proof).is_err());
    assert!(verify(params, public, &proof[..proof.len() - 1]).is_err());
    let mut long = proof.to_vec();
    long.push(0);
    assert!(verify(params, public, &long).is_err());
    let mut bad = proof.to_vec();
    // Root, roots and values of the publics, row answers, zerocheck,
    // openings and the BEEP body.
    let start = 32 + Publics::LEN;
    for i in [
        5,
        40,
        32 + 112 + 7,
        32 + 112 + 24 * 100 + 1,
        start - 1,
        start + 30,
        start + 96 + 50,
        start + 96 + 24 * 96 + 10,
        proof.len() / 2,
        proof.len() - 9,
    ] {
        bad[i] ^= 1;
        assert!(
            verify(params, public, &bad).is_err(),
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
        verify(&Params::TEST, public, &proved.bytes)?,
        proved.publics
    );
    check_rejections(&Params::TEST, public, &proved.bytes);
    assert!(verify(&PRODUCTION, public, &proved.bytes).is_err());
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
    let now = std::time::Instant::now();
    verify(&PRODUCTION, public, &proved.bytes)?;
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
    let edits: [Edit; 13] = [
        ("root", |p| p.roots[2][1] += Fp::ONE),
        ("first", |p| p.first[1] += Fp::ONE),
        ("bus", |p| p.bus[1] += Ef::ONE),
        ("rho", |p| p.rho[4] += Ef::ONE),
        ("point", |p| p.point[7] += Ef::ONE),
        ("main opening", |p| p.main[70] += Ef::ONE),
        ("aux opening", |p| p.aux[20] += Ef::ONE),
        ("eta", |p| p.eta += Ef::ONE),
        ("whir alpha", |p| p.wa += Ef::ONE),
        ("coin", |p| p.coins[17] += Ef::ONE),
        ("ood", |p| p.ood += Ef::ONE),
        ("gamma", |p| p.gamma0 += Ef::ONE),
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
    let replay = native::replay(&Key::CORE_SHRINK, &public_words(public)?, &w.publics)?;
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
#[ignore = "proves the core machine (about 20 s, 0.7 GB) and production Stage B"]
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
    let publics = verify(&PRODUCTION, outer, &proved.bytes)?;
    // The outer statement carries the adapter's zkVM and output through.
    assert_eq!(outer.zkvm_id, ZkVmId::LeanVm);
    assert_eq!(outer.public_values_hash, public.public_values_hash);
    assert_eq!(publics, proved.publics);
    Ok(())
}
