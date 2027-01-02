//! Programs and relations of the recursive machine, from its public interface alone: a program with every kind of row, the
//! chain of machines above it, and a relation of four late tables. `interop/machine.blood` has the same ones. Vectors,
//! proofs and benchmarks share them.
use crate::entropy::split_mix;
use starkryoshka_adapter_common::{PublicInputs, ZkVmId};
use starkryoshka_field::{Ef, Fp};
use starkryoshka_merkle::quaternary;
use starkryoshka_rvm::{
    Key, Policy, RvmError,
    air::Arith,
    circuit::{Circuit, Opening, Round, Var, leaf_digest},
    gadgets::{U, U2},
    layout::{COLS, Layout},
    proof::{
        late::{
            self, Air, BaseTables, Commitment, Early, Lookup, N26, Openings, Point, Prover,
            QUOTIENT, Relation, Schedule, fixed_commitment,
        },
        public_words,
    },
    recursion::{ProofReader, complete, shrink},
    witness::Trace,
};
use starkryoshka_transcript::poseidon2::Digest;
use starkryoshka_whir::WhirParams;

pub fn base(rng: &mut u64) -> Fp {
    Fp::from_u64(split_mix(rng))
}
pub fn ext(rng: &mut u64) -> Ef {
    Ef([base(rng), base(rng), base(rng)])
}

/// Any bytes. A word at or above the modulus is an alias.
pub fn statement(rng: &mut u64) -> PublicInputs {
    let mut word = || {
        let mut out = [0; 32];
        for part in out.as_chunks_mut::<8>().0 {
            *part = split_mix(rng).to_be_bytes();
        }
        out
    };
    PublicInputs {
        zkvm_id: ZkVmId::LeanVm,
        program_vkey: word(),
        public_values_hash: word(),
    }
}

const LEVELS: usize = 9;

/// A leaf below made-up siblings, and the root. The reader of a base leaf already hashed its path.
fn opening(rng: &mut u64, leaf: Vec<Ef>, index: u64) -> (Opening, Digest) {
    let known = leaf.len() == 6;
    let mut digest = if known {
        let lanes: [Fp; 16] = core::array::from_fn(|i| leaf[i / 3].0[i % 3]);
        quaternary::leaf(0, &lanes).unwrap()
    } else {
        leaf_digest(&leaf)
    };
    let (mut nodes, mut path) = (vec![digest], Vec::new());
    for level in 0..LEVELS {
        let siblings: [Digest; 3] = core::array::from_fn(|_| core::array::from_fn(|_| base(rng)));
        let at = (index >> (2 * level) & 3) as usize;
        let mut others = siblings.iter();
        digest = quaternary::node(core::array::from_fn(|i| {
            if i == at {
                digest
            } else {
                *others.next().unwrap()
            }
        }));
        nodes.push(digest);
        path.push(siblings);
    }
    if !known {
        nodes.clear();
    }
    let blocks = leaf.len() / 4;
    (
        Opening {
            leaf,
            blocks,
            path,
            nodes,
        },
        digest,
    )
}

/// A statement and a program with every kind of row.
pub fn program(rng: &mut u64) -> (PublicInputs, Circuit) {
    let public = statement(rng);
    let mut c = Circuit::new(public_words(public));
    let message: [Ef; 5] = core::array::from_fn(|_| ext(rng));
    let head = c.absorb(&message);
    let draws: Vec<Var> = (0..6).map(|_| c.draw()).collect();
    let x = c.fma(draws[0], draws[1], head);
    let pairs = [
        (x, draws[2]),
        (draws[3], x),
        (head.at(1), head.at(4)),
        (x, x),
    ];
    let y = c.dot(&pairs, draws[4]);
    let z = c.seventh(y, base(rng));
    c.inverse(z);
    c.equal(Var::public(3), Var::public(3));
    let scales: [Fp; 3] = core::array::from_fn(|_| base(rng));
    let mixed = c.linear([(scales[0], x), (scales[1], y), (scales[2], z)], head);
    let sum = c.sum(&[mixed, x, y]);

    // Range checks: a canonical word, sixteen bits, and zeros in front.
    let word = c.witness(Ef::from_base(base(rng)));
    c.base_element(word);
    c.base_power(word);
    let limb = c.witness(Ef::from_u64(split_mix(rng) & 0xffff));
    c.short(limb);
    let even = c.witness(Ef::from_u64((split_mix(rng) & 0xffff_ffff) << 18));
    c.work(even, 9);
    c.index(draws[5], 7);
    let place = c.reserve(1);
    c.assign(place, limb);

    let index = c.index(draws[5], LEVELS);
    let position = c.get(index).0[0].as_u64();
    let coins = c.gather(&draws[..4]);
    let root = Fp::two_adic_root_of_unity(2 * LEVELS as u32 + 4).unwrap();
    let generator = c.base(root);
    let [main, setup, other] = [6, 6, 16].map(|cells| {
        let mut leaf: Vec<Ef> = (0..cells).map(|_| ext(rng)).collect();
        if cells == 6 {
            leaf[5] = Ef::from_base(leaf[5].0[0]);
        }
        let (opening, [x, y, z, w]) = opening(rng, leaf, position);
        (opening, c.absorb(&[Ef([x, y, z]), Ef::from_base(w)]))
    });
    let round = Round {
        coins,
        generator,
        batch: draws[1],
        roots: [Some(main.1), Some(setup.1)],
    };
    let v = c.query(&round, index, [Some(&main.0), Some(&setup.0)]);
    let round = Round {
        roots: [Some(other.1), None],
        ..round
    };
    let w = c.query(&round, index, [Some(&other.0), None]);
    let digest = c.compress([head, head.at(1), head.at(2), v, v, v, v, sum]);
    let mut coins = vec![x, y, z, w, digest];
    coins.extend([Var::ZERO; 11]);
    let coins = c.gather(&coins);
    c.equality(coins, 5, draws[0], y);
    c.equality(coins, 13, draws[0], y);
    c.constant(ext(rng));
    (public, c)
}

/// A proof of a generic machine with its statement.
pub struct Wrapped {
    pub key: Key,
    pub public: PublicInputs,
    pub bytes: Vec<u8>,
}

/// The program on a machine of `2^row_log` rows. The policy follows from the number of rows.
pub fn sample(
    rng: &mut u64,
    row_log: usize,
    policy: impl FnOnce(usize) -> Policy,
) -> (Key, PublicInputs, Trace) {
    let (public, circuit) = program(rng);
    let f = circuit.finish(row_log).unwrap();
    let key = Key {
        policy: policy(f.layout.row_log),
        layout: f.layout,
        program: f.program_digest(),
    };
    (key, public, f.trace())
}

/// The machine that verifies `inner`, its statement and its trace.
pub fn wrap(policy: Policy, inner: &Wrapped) -> Result<(Key, PublicInputs, Trace), RvmError> {
    let mut reader = ProofReader::new(&inner.bytes);
    let (public, circuit) = shrink(&inner.key, inner.public, &mut reader)?;
    let f = complete(policy, circuit)?;
    let key = Key {
        policy,
        layout: f.layout,
        program: f.program_digest(),
    };
    Ok((key, public, f.trace()))
}

/// Block sizes in the order of [`Layout::sizes`].
pub fn layout(s: [u64; 13]) -> Layout {
    let [
        row_log,
        hash,
        transcript,
        chain,
        base_folds,
        ext_folds,
        digits,
        equality,
        dots,
        sboxes,
        gates,
        constants,
        memory,
    ] = s.map(|x| x as usize);
    Layout {
        row_log,
        hash,
        transcript,
        chain,
        base_folds,
        ext_folds,
        digits,
        equality,
        dots,
        sboxes,
        gates,
        constants,
        memory,
    }
}

/// A relation of four tables with its shape and its schedule.
pub struct Late(pub [u8; 1], pub Schedule);

pub const SMALL: Schedule = WhirParams {
    log_degree: 14,
    log_inv_rate: 8,
    folding_factors: &[4; 2],
    domain_shrink: &[2, 1],
    num_queries: &[4, 3],
    grinding_bits_queries: &[16; 2],
    num_ood_samples: &[1],
    ..N26
};
const ROWS: usize = 256;

fn pack(generate: impl Fn(usize) -> Ef) -> Vec<Fp> {
    let mut table = vec![Fp::ZERO; COLS * ROWS];
    for i in 0..ROWS {
        for (j, lane) in generate(i).0.into_iter().enumerate() {
            table[j * ROWS + i] = lane;
        }
    }
    table
}
pub fn counters() -> Vec<Fp> {
    pack(|i| Ef::from_u64(i as u64))
}

/// Main and fixed hold the same counter. Each late table holds the tuple of the one before.
impl Air for Late {
    type Shape = [u8; 1];
    fn shape(&self) -> [u8; 1] {
        self.0
    }
    fn zkvm_id(&self) -> ZkVmId {
        ZkVmId::LeanVm
    }
    fn schedule(&self) -> Schedule {
        self.1
    }
    fn evaluate<A: Arith>(
        &self,
        a: &mut A,
        [fixed, main, one, two]: &Openings<A::V>,
        r: &Relation<A::V>,
    ) -> A::V {
        let p = &r.point;
        let z2 = a.mul(p.z, p.z);
        let z3 = a.mul(z2, p.z);
        let z4 = a.mul(z2, z2);
        let z64 = (0..4).fold(z4, |v, _| a.mul(v, v));
        let unit = a.one();
        let modulus = a.sum(&[z64, z4, z3, p.z, unit]);
        let expected = a.mul(p.early.rho, modulus);
        let (u, square) = (a.constant(U), a.constant(U2));
        let first = a.dot(&[(one[1], u), (one[2], square)], one[0]);
        let second = a.dot(&[(two[1], u), (two[2], square)], two[0]);
        let bus = &p.early.bus;
        let offset = a.sum(&[bus.gamma, p.w, p.quotient]);
        let lhs = a.fma(main[0], bus.powers[192], offset);
        let rhs = a.fma(first, r.bus.powers[192], r.bus.gamma);
        let c0 = a.sub(main[0], fixed[0]);
        let c1 = a.sub(main[COLS], fixed[COLS]);
        let c2 = a.sub(p.quotient, expected);
        let c3 = a.sub(first, lhs);
        let c4 = a.sub(second, rhs);
        let zero = a.zero();
        [c4, c3, c2, c1, c0]
            .into_iter()
            .fold(zero, |sum, x| a.fma(sum, r.alpha, x))
    }
}
impl Prover for Late {
    fn base(&self) -> Result<BaseTables, RvmError> {
        Ok(BaseTables {
            columns: [counters().into(), counters().into()],
            rows: ROWS,
        })
    }
    fn quotient(&self, early: &Early) -> Result<[Ef; QUOTIENT], RvmError> {
        let mut q = [Ef::ZERO; QUOTIENT];
        q[0] = early.rho;
        Ok(q)
    }
    fn first(&self, _: &BaseTables, p: &Point) -> Result<Vec<Fp>, RvmError> {
        let bus = &p.early.bus;
        let offset = bus.gamma + p.w + p.quotient;
        Ok(pack(|i| bus.powers[192] * Ef::from_u64(i as u64) + offset))
    }
    fn second(
        &self,
        _: &BaseTables,
        _: &Point,
        first: &[Fp],
        bus: &Lookup,
    ) -> Result<Vec<Fp>, RvmError> {
        Ok(pack(|i| {
            Ef(core::array::from_fn(|k| first[ROWS * k + i])) * bus.powers[192] + bus.gamma
        }))
    }
}

/// A key with this fixed commitment, and a statement behind it.
pub fn late_key(
    air: &Late,
    rng: &mut u64,
    fixed: Option<Commitment>,
) -> Result<(late::Key, PublicInputs), RvmError> {
    let draw = statement(rng);
    let key = late::Key {
        bytecode: core::array::from_fn(|_| base(rng)),
        iv: draw.program_vkey,
        fixed: match fixed {
            Some(fixed) => fixed,
            None => fixed_commitment(air, &counters())?,
        },
    };
    let public = PublicInputs {
        program_vkey: key.vk(air)?,
        ..draw
    };
    Ok((key, public))
}
