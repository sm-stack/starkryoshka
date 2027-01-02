//! Bridges of client proofs, and aggregates of them: vectors, and proofs for the other language. `interop/bridges.blood` has
//! the same halves, and writes the same bytes.
use crate::{
    client_proofs, cores, entropy,
    exchange::record,
    machine::{Wrapped, wrap},
    rvm::{
        cubics, digests, generic_record, lanes, late_bytes, read_late_key, read_statement, sizes,
        statement_bytes, words,
    },
    vectors::{Rng, encode, hashed, line},
};
use rayon::prelude::*;
use starkryoshka_adapter_common::{PublicInputs, ZkVmId};
use starkryoshka_field::{Ef, Fp};
use starkryoshka_gkr_keccak::{KeccakMode, prover::prove as prove_membership};
use starkryoshka_l1_verifier::vmless;
use starkryoshka_leanpcs::{Poseidon2, Poseidon2Rate4};
use starkryoshka_leanvm_verifier::{AggregateClaims, opening::Guest, vectors as guest};
use starkryoshka_membership::{Index, prove as prove_secret, v5z::transcript::AppSuite};
use starkryoshka_rvm::{
    Key, Policy, RvmError,
    aggregate::{
        self, AGG_SHRINK_N26_PROGRAM, AGG_SHRINK_PROGRAM, Aggregate, Aggregate4, AggregateLeaf,
        Child, aggregate, aggregate_l1_statement, aggregate_public_hash, aggregate_statement,
        aggregate4, leaf_programs4,
    },
    air::{self, Air, Arith, Native, PUBLIC_WORDS, Relation, Row, lift},
    fixed,
    gkr_keccak::{self, BlueprintExecution, BlueprintSchedule, GkrKeccakMembership, PublicHash},
    layout::{Layout, sel},
    leanpcs::{self, LeanPcsMembership, RateProfile},
    leanvm::{self, LeanVm},
    proof::{
        late::{
            self, Commitment, FixedCommitment, MoreWork, Openings, Prover, Schedule,
            fixed_commitment, prove_with_fixed,
        },
        prove, verify,
    },
    recursion::{ProofReader, complete, late::bridge, outer_statement, shrink, shrink_key},
    witness::Trace,
};

/// The relation of every verifier with a bridge, by its place in this list.
enum App {
    LeanVm(LeanVm),
    LeanPcs(LeanPcsMembership),
    Gkr(GkrKeccakMembership),
}
const APPS: [App; 7] = {
    use {BlueprintSchedule::*, RateProfile::*};
    [
        App::LeanVm(LeanVm),
        App::LeanPcs(LeanPcsMembership(Rate16)),
        App::LeanPcs(LeanPcsMembership(Rate4)),
        App::Gkr(GkrKeccakMembership(Rate16, N25)),
        App::Gkr(GkrKeccakMembership(Rate16, N26)),
        App::Gkr(GkrKeccakMembership(Rate4, N25)),
        App::Gkr(GkrKeccakMembership(Rate4, N26)),
    ]
};
/// Added to a place for the same relation with [`MoreWork`].
const MORE: u8 = 8;

impl late::Air for &App {
    type Shape = Vec<u8>;
    fn zkvm_id(&self) -> ZkVmId {
        match self {
            App::LeanVm(a) => a.zkvm_id(),
            App::LeanPcs(a) => a.zkvm_id(),
            App::Gkr(a) => a.zkvm_id(),
        }
    }
    fn schedule(&self) -> Schedule {
        match self {
            App::LeanVm(a) => a.schedule(),
            App::LeanPcs(a) => a.schedule(),
            App::Gkr(a) => a.schedule(),
        }
    }
    fn shape(&self) -> Vec<u8> {
        match self {
            App::LeanVm(a) => a.shape().as_ref().to_vec(),
            App::LeanPcs(a) => a.shape().as_ref().to_vec(),
            App::Gkr(a) => a.shape().as_ref().to_vec(),
        }
    }
    fn evaluate<A: Arith>(
        &self,
        a: &mut A,
        row: &Openings<A::V>,
        r: &late::Relation<A::V>,
    ) -> A::V {
        match self {
            App::LeanVm(x) => x.evaluate(a, row, r),
            App::LeanPcs(x) => x.evaluate(a, row, r),
            App::Gkr(x) => x.evaluate(a, row, r),
        }
    }
}

/// Deterministic results: the programs and keys above every relation, and everything about both aggregates.
pub fn vectors() {
    let mut rng = Rng(0x62_7269_6467_65);
    let keys = [(); APPS.len()].map(|()| late::Key {
        bytecode: lanes(&mut rng),
        iv: rng.digest(),
        fixed: (lanes(&mut rng), rng.fp()),
    });
    let made: Vec<Vec<(String, Vec<u8>)>> = (0..2 * APPS.len())
        .into_par_iter()
        .map(|job| {
            let (i, app) = (job / 2, &APPS[job / 2]);
            if job % 2 == 0 {
                programs(format!("bridge.{i}"), &app, &keys[i], true)
            } else {
                let air = MoreWork::new(app).unwrap();
                programs(format!("bridge.{i}.more"), &air, &keys[i], false)
            }
        })
        .collect();
    for (name, bytes) in made.iter().flatten() {
        line(name, bytes);
    }
    machines(&mut rng);
    leaves(&mut rng);
}

/// Key and program of the first proof, the programs of a leaf of four, and with `both` the two bridges with the machines
/// above them.
pub fn programs(
    name: String,
    air: &impl late::Air,
    key: &late::Key,
    both: bool,
) -> Vec<(String, Vec<u8>)> {
    let vk = key.vk(air).unwrap();
    let program = key.program(air).unwrap();
    let mut out = vec![(name.clone(), [&vk[..], &digests(&[program])].concat())];
    let four = leaf_programs4(air, key);
    assert_eq!(four.is_ok(), Aggregate4::admits(air));
    out.push((
        format!("{name}.leaf4"),
        four.map_or(vec![0], |p| digests(&p)),
    ));
    if !both {
        return out;
    }
    let public = PublicInputs {
        zkvm_id: air.zkvm_id(),
        program_vkey: vk,
        public_values_hash: [0; 32],
    };
    for (kind, policy, above) in [
        ("single", Policy::BRIDGE_N22, Policy::SHRINK_N20),
        ("aggregate", Policy::AGG_BRIDGE_N22, Policy::AGG_SHRINK_N20),
    ] {
        let (_, circuit) = bridge(air, key, public, None).unwrap();
        let f = complete(policy, circuit).unwrap();
        let inner = Key {
            policy,
            layout: f.layout,
            program: f.program_digest(),
        };
        let shrink = shrink_key(above, &inner).unwrap();
        assert_eq!(shrink.layout, Layout::SHRINK_N20);
        let programs = digests(&[inner.program, shrink.program]);
        out.push((
            format!("{name}.{kind}"),
            [sizes(&inner.layout), programs].concat(),
        ));
    }
    out
}

/// Keys, selectors and constraints of both aggregates.
fn machines(rng: &mut Rng) {
    line(
        "aggregate.leaf",
        &digests(&[AGG_SHRINK_PROGRAM, AGG_SHRINK_N26_PROGRAM]),
    );
    machine(
        "aggregate",
        &aggregate::key().unwrap(),
        &Aggregate::KEY,
        Aggregate::SHRINK_PROGRAM,
        rng,
    );
    machine(
        "aggregate4",
        &aggregate::key4().unwrap(),
        &Aggregate4::KEY,
        Aggregate4::SHRINK_PROGRAM,
        rng,
    );
}
fn machine<M: Air>(
    name: &str,
    compiled: &Key<M>,
    registered: &Key<M>,
    shrink: [Fp; 4],
    rng: &mut Rng,
) {
    // The registered constants and what the compiler gives, separately.
    for (kind, key, program) in [
        ("registered", registered, shrink),
        (
            "compiled",
            compiled,
            shrink_key(Policy::SHRINK_N20, compiled).unwrap().program,
        ),
    ] {
        let id = key.layout.id();
        let rest = digests(&[key.program, program, key.description().unwrap()]);
        line(
            &format!("{name}.{kind}"),
            &[id.as_ref(), &rest[..]].concat(),
        );
    }
    let layout = &registered.layout;
    let rows: Vec<Ef> = (0..1 << layout.row_log())
        .flat_map(|r| layout.selectors_at_row(r))
        .collect();
    hashed(&format!("{name}.selectors"), &encode(&rows));
    let mut out = Vec::new();
    for _ in 0..16 {
        let point: Vec<Ef> = (0..layout.row_log()).map(|_| rng.ef()).collect();
        out.extend(layout.selectors_at_point(&mut Native, &point));
        let values: [Ef; 64 + 20 + 3 + 36 + 3] = cubics(rng);
        let row = Row {
            main: core::array::from_fn(|i| values[i]),
            next: core::array::from_fn(|i| values[64 + i]),
            sum: core::array::from_fn(|i| values[84 + i]),
            pairs: core::array::from_fn(|k| core::array::from_fn(|i| values[87 + 3 * k + i])),
            sum_next: core::array::from_fn(|i| values[123 + i]),
        };
        let s: [Ef; sel::COUNT] = cubics(rng);
        let public: [Fp; PUBLIC_WORDS] = core::array::from_fn(|_| rng.fp());
        let (program, bus, alpha) = (lanes(rng), cubics(rng), rng.ef());
        let r = Relation::new(
            &mut Native,
            layout,
            lift(program),
            &public.map(Ef::from_base),
            bus,
            alpha,
            |_, x| x.inv(),
        )
        .unwrap();
        out.push(r.public);
        let terms = air::terms(layout, &row, &s, &r);
        out.extend(terms.num);
        out.extend(terms.den);
        out.push(air::evaluate(layout, &mut Native, &row, &s, &r));
    }
    hashed(&format!("{name}.relation"), &encode(&out));
}

/// Commitments to random batches, with the statements of both aggregates and of the L1 verifier.
fn leaves(rng: &mut Rng) {
    let ids = [
        ZkVmId::Zisk,
        ZkVmId::Sp1,
        ZkVmId::Airbender,
        ZkVmId::LeanVm,
        ZkVmId::Aggregate,
    ];
    for i in 0..8 {
        let batch: [AggregateLeaf; 4] = core::array::from_fn(|_| {
            let public = PublicInputs {
                zkvm_id: ids[(rng.next() % if i == 7 { 5 } else { 4 }) as usize],
                program_vkey: rng.digest(),
                public_values_hash: rng.digest(),
            };
            AggregateLeaf::new(&lanes(rng), public)
        });
        let mut out = Vec::new();
        for n in 0..=4 {
            out.extend(aggregate_public_hash(&batch[..n]).unwrap_or_default());
        }
        let two = [batch[0], batch[1]];
        for s in [
            aggregate_statement(&two),
            aggregate_l1_statement(&two),
            Aggregate4::statement(&batch),
            Aggregate4::l1_statement(&batch),
        ] {
            out.extend(s.as_ref().map_or(vec![0], statement_bytes));
        }
        hashed(&format!("aggregate.leaves.{i}"), &out);
    }
}

/// A normalized proof and its statement.
struct Leaf(Wrapped);
impl Leaf {
    fn child(&self) -> Child<'_> {
        Child {
            program: self.0.key.program,
            public: self.0.public,
            proof: ProofReader::new(&self.0.bytes),
        }
    }
    fn bytes(&self) -> Vec<u8> {
        let l = AggregateLeaf::new(&self.0.key.program, self.0.public);
        statement_bytes(&PublicInputs {
            zkvm_id: l.zkvm_id,
            program_vkey: l.chain_vkey,
            public_values_hash: l.public_values_hash,
        })
    }
}

/// Proofs of each bridge, and of both aggregates up to the fixed core of the L1 verifier.
pub fn proofs(rng: &mut Rng) {
    let one = leanvm_leaf(rng);
    let two = leanpcs_leaf(rng);
    let three = gkr_leaf(rng);
    programs_of(rng);
    let (claim, machine) = aggregate([one.child(), two.child()]).unwrap();
    let batch = [one.bytes(), two.bytes()].concat();
    let trace = machine.trace();
    top(&batch, &Aggregate::KEY, claim, &trace);
    drop(trace);
    let children = [three.child(), one.child(), two.child(), three.child()];
    let (claim, machine) = aggregate4(children).unwrap();
    let batch = [three.bytes(), one.bytes(), two.bytes(), three.bytes()].concat();
    top(&batch, &Aggregate4::KEY, claim, &machine.trace());
}

/// One of the two aggregate proofs from upstream, with an opening of the guest's program.
fn leanvm_leaf(rng: &mut Rng) -> Leaf {
    let (proof, claims) = if rng.next() % 2 == 0 {
        (guest::PROOF, guest::CLAIMS)
    } else {
        (guest::SECOND_PROOF, guest::SECOND_CLAIMS)
    };
    let program = Guest::new(guest::guest_words().unwrap(), *guest::GUEST_IV).unwrap();
    let claims = AggregateClaims::from_bytes(claims).unwrap();
    let (exec, opening) = leanvm::Execution::with_guest(proof, &claims, &program).unwrap();
    let root = program.root();
    drop(program);
    hashed("bridge.opening", &opening);
    first(0, &LeanVm, &exec, exec.pvh, |fixed| late::Key {
        bytecode: root,
        iv: *guest::GUEST_IV,
        fixed,
    })
}

/// A membership with its commitments at rate 1/16.
fn leanpcs_leaf(rng: &mut Rng) -> Leaf {
    let exec = member::<false>(rng);
    first(1, &exec.air(), &exec, exec.pvh, |fixed| exec.key(fixed))
}
fn member<const LIGHT: bool>(rng: &mut Rng) -> leanpcs::Execution
where
    Poseidon2<LIGHT>: AppSuite,
{
    entropy::stream(rng.next());
    let (secret, s) = cores::member(rng, 0);
    let index = Index::<Poseidon2<LIGHT>>::new(18, 0).unwrap();
    let proof = prove_secret(&index, &s, &secret).unwrap();
    leanpcs::Execution::new(&index.verifying_key(), &s, &proof).unwrap()
}

/// An indexed transfer at rate 1/4 for contracts that hash its public words, with the work for a batch of four.
fn gkr_leaf(rng: &mut Rng) -> Leaf {
    let exec = blueprint::<true>(rng, PublicHash::Keccak256);
    let air = MoreWork::new(exec.air()).unwrap();
    first(MORE + 5, &air, &exec, exec.pvh, |fixed| exec.key(fixed))
}
fn blueprint<const LIGHT: bool>(rng: &mut Rng, hash: PublicHash) -> BlueprintExecution<LIGHT> {
    entropy::set(rng.next());
    let (inputs, public) = client_proofs::transfer(rng);
    let circuit = &client_proofs::circuits()[0];
    let key = circuit.preprocess::<Poseidon2<LIGHT>>().unwrap();
    let proof = key.prove_succinct(&inputs, &public).unwrap();
    BlueprintExecution::with_schedule(key.vk(), &public, &proof, hash, None).unwrap()
}

/// Prove the first machine, its bridge and the normalized one.
fn first<A: late::Air + Sync>(
    code: u8,
    air: &A,
    exec: &(impl Prover + Sync),
    public_values_hash: [u8; 32],
    key: impl FnOnce(Commitment) -> late::Key,
) -> Leaf {
    let base = exec.base().unwrap();
    line("bridge.rows", &words([base.rows as u64]));
    let [fixed, _] = base.columns;
    let handle = FixedCommitment::new(air, fixed).unwrap();
    let key = key(handle.commitment());
    let public = PublicInputs {
        zkvm_id: air.zkvm_id(),
        program_vkey: key.vk(air).unwrap(),
        public_values_hash,
    };
    let bytes = prove_with_fixed(air, &key, public, exec, &handle).unwrap();
    drop(handle);
    record(
        "bridge.first",
        &[
            &[code],
            &statement_bytes(&public),
            &late_bytes(&key),
            &bytes,
        ],
    );
    let (public, circuit) = bridge(air, &key, public, Some(&bytes)).unwrap();
    let policy = Policy::AGG_BRIDGE_N22;
    let f = complete(policy, circuit).unwrap();
    let key = Key {
        policy,
        layout: f.layout,
        program: f.program_digest(),
    };
    let bytes = prove(&key, public, &f.trace()).unwrap();
    generic_record("agg_bridge", &key, &public, &bytes);
    let inner = Wrapped { key, public, bytes };
    let (key, public, trace) = wrap(Policy::AGG_SHRINK_N20, &inner).unwrap();
    let bytes = prove(&key, public, &trace).unwrap();
    generic_record("agg_shrink", &key, &public, &bytes);
    Leaf(Wrapped { key, public, bytes })
}

/// Registered keys of the other client programs. The fixed columns depend on the circuit and not on the proof.
fn programs_of(rng: &mut Rng) {
    let secret = client_proofs::secret(rng, 5);
    let s = starkryoshka_sdk::GkrKeccakMembership::statement(KeccakMode::Shake256_320, &secret);
    let s = s.unwrap();
    entropy::set(rng.next());
    let proof = prove_membership::<Poseidon2Rate4>(&s, &secret).unwrap();
    let exec = gkr_keccak::Execution::new(&s, &proof).unwrap();
    registered("direct4", &exec.air(), &exec, |f| exec.key(f));
    let exec = blueprint::<false>(rng, PublicHash::Poseidon2);
    registered("indexed16", &exec.air(), &exec, |f| exec.key(f));
    let exec = blueprint::<false>(rng, PublicHash::Keccak256);
    registered("indexed16.keccak", &exec.air(), &exec, |f| exec.key(f));
    let exec = blueprint::<true>(rng, PublicHash::Poseidon2);
    registered("indexed4", &exec.air(), &exec, |f| exec.key(f));
    let exec = member::<true>(rng);
    registered("membership4", &exec.air(), &exec, |f| exec.key(f));
}
fn registered(
    name: &str,
    air: &impl late::Air,
    exec: &impl Prover,
    key: impl FnOnce(Commitment) -> late::Key,
) {
    let base = exec.base().unwrap();
    let key = key(fixed_commitment(air, &base.columns[0]).unwrap());
    let out = [
        words([base.rows as u64]),
        late_bytes(&key),
        key.vk(air).unwrap().to_vec(),
    ];
    line(&format!("bridge.key.{name}"), &out.concat());
}

/// An aggregate, the machine above it, and the fixed core.
fn top<M: Air>(batch: &[u8], key: &Key<M>, claim: PublicInputs, trace: &Trace<M>) {
    let bytes = prove(key, claim, trace).unwrap();
    record("bridge.aggregate", &[batch, &bytes]);
    let (outer, circuit) = shrink(key, claim, &mut ProofReader::new(&bytes)).unwrap();
    let f = complete(Policy::SHRINK_N20, circuit).unwrap();
    let key = Key {
        policy: Policy::SHRINK_N20,
        layout: f.layout,
        program: f.program_digest(),
    };
    let bytes = prove(&key, outer, &f.trace()).unwrap();
    record("bridge.normalized", &[batch, &bytes]);
    let (public, table) = fixed::materialize(key.program, outer, &bytes).unwrap();
    hashed("bridge.core", &encode(&table));
    let bytes = vmless::prove_core(public, &table).unwrap();
    record("bridge.l1", &[batch, &bytes]);
}

/// Whether a record of this module holds. `None` for a malformed one.
pub fn holds(kind: &str, f: &[Vec<u8>]) -> Option<bool> {
    match (kind.strip_prefix("bridge.")?, f) {
        ("first", [code, public, key, proof]) => {
            let &[code] = code.as_slice() else {
                return None;
            };
            let app = APPS.get(usize::from(code % MORE))?;
            let (public, key) = (read_statement(public)?, read_late_key(key)?);
            Some(match code / MORE {
                0 => late::verify(&app, &key, public, proof).is_ok(),
                1 => late::verify(&MoreWork::new(app)?, &key, public, proof).is_ok(),
                _ => return None,
            })
        }
        (level, [batch, proof]) => {
            let (batch, rest) = batch.as_chunks::<65>();
            let leaves: Option<Vec<AggregateLeaf>> = batch.iter().map(|b| leaf(b)).collect();
            let leaves = leaves.filter(|_| rest.is_empty())?;
            if let Ok(two) = <[AggregateLeaf; 2]>::try_from(&leaves[..]) {
                let statements = (aggregate_statement(&two), aggregate_l1_statement(&two));
                top_holds(
                    level,
                    &Aggregate::KEY,
                    Aggregate::SHRINK_PROGRAM,
                    statements,
                    proof,
                )
            } else {
                let four = <[AggregateLeaf; 4]>::try_from(&leaves[..]).ok()?;
                let statements = (
                    Aggregate4::statement(&four),
                    Aggregate4::l1_statement(&four),
                );
                top_holds(
                    level,
                    &Aggregate4::KEY,
                    Aggregate4::SHRINK_PROGRAM,
                    statements,
                    proof,
                )
            }
        }
        _ => None,
    }
}
fn leaf(bytes: &[u8]) -> Option<AggregateLeaf> {
    let s = read_statement(bytes)?;
    Some(AggregateLeaf {
        zkvm_id: s.zkvm_id,
        chain_vkey: s.program_vkey,
        public_values_hash: s.public_values_hash,
    })
}
type Claim = Result<PublicInputs, RvmError>;
fn top_holds<M: Air>(
    level: &str,
    key: &Key<M>,
    program: [Fp; 4],
    (claim, l1): (Claim, Claim),
    proof: &[u8],
) -> Option<bool> {
    let claim = claim.ok()?;
    Some(match level {
        "aggregate" => verify(key, claim, proof).is_ok(),
        "normalized" => {
            let above = Key {
                policy: Policy::SHRINK_N20,
                layout: Layout::SHRINK_N20,
                program,
            };
            verify(&above, outer_statement(key, claim), proof).is_ok()
        }
        "l1" => vmless::verify_core(l1.ok()?, proof).is_ok(),
        _ => return None,
    })
}
