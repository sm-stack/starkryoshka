//! The verifier of this machine as a program of this machine.

#![allow(
    clippy::many_single_char_names,
    clippy::similar_names,
    reason = "protocol notation"
)]

use crate::gadgets::{U, U2};
use alloc::{collections::BTreeMap, vec, vec::Vec};
use rayon::prelude::*;
use starkryoshka_adapter_common::{PublicInputs, ZkVmId};
use starkryoshka_field::{Ef, Fp};
use starkryoshka_merkle::quaternary::node;
use starkryoshka_transcript::poseidon2::{Digest, encode};
use starkryoshka_whir::WhirParams;

use crate::{
    air::{Air, Arith, FOLD_LOG, PUBLIC_WORDS, Relation, Row, evaluate},
    circuit::{Circuit, Finished, Opening, Round, Var, base_digest, leaf_digest},
    layout::{COL_LOG, COLS, DEGREE, INV, Layout, PAIRS, digits, subgroup},
    proof::{AUX_OPENINGS, Key, MAIN_OPENINGS, Policy, RvmError, public_words},
};

pub mod late;

/// Bytes of a proof in protocol order.
///
/// The circuit does not depend on the values. A blank reader yields zeros, so
/// it determines a program without any proof.
#[derive(Clone, Copy, Debug)]
pub struct ProofReader<'a> {
    bytes: &'a [u8],
    blank: bool,
}

impl<'a> ProofReader<'a> {
    /// Read a proof that the native verifier has accepted.
    #[must_use]
    pub const fn new(bytes: &'a [u8]) -> Self {
        Self {
            bytes,
            blank: false,
        }
    }
    /// A proof of zeros.
    #[must_use]
    pub const fn blank() -> Self {
        Self {
            bytes: &[],
            blank: true,
        }
    }
    fn word<const N: usize>(&mut self) -> [u8; N] {
        match self.bytes.split_first_chunk() {
            Some((head, tail)) => {
                self.bytes = tail;
                *head
            }
            None => [0; N],
        }
    }
    fn base(&mut self) -> Fp {
        Fp::from_be_bytes(&self.word()).unwrap_or_default()
    }
    fn digest(&mut self) -> Digest {
        core::array::from_fn(|_| self.base())
    }
    fn fields(&mut self, count: usize) -> Vec<Ef> {
        (0..count)
            .map(|_| Ef(core::array::from_fn(|_| self.base())))
            .collect()
    }
    /// Leaves of one tree at `draws`, each with its full path. The proof has
    /// every leaf and every sibling once, in ascending order.
    fn openings(&mut self, draws: &[u64], in_base: bool, levels: usize) -> Vec<Opening> {
        let mut indices = draws.to_vec();
        indices.sort_unstable();
        indices.dedup();
        let mut leaves = BTreeMap::new();
        let mut nodes = BTreeMap::new();
        for &i in &indices {
            let leaf = if in_base {
                let mut lanes = [Fp::ZERO; 18];
                lanes[..1 << FOLD_LOG].fill_with(|| self.base());
                lanes.as_chunks().0.iter().map(|&c| Ef(c)).collect()
            } else {
                self.fields(1 << FOLD_LOG)
            };
            leaves.insert(i, leaf);
        }
        if !self.blank {
            let digest = if in_base { base_digest } else { leaf_digest };
            let leaves: Vec<_> = leaves.iter().collect();
            let digests = leaves.into_par_iter().map(|(&i, leaf)| (i, digest(leaf)));
            nodes.extend(digests.collect::<Vec<_>>());
        }
        let mut tree = vec![nodes];
        for _ in 0..levels {
            let mut parents = BTreeMap::new();
            if let Some(level) = tree.last_mut().filter(|_| !self.blank) {
                let mut keys: Vec<u64> = level.keys().map(|i| i / 4).collect();
                keys.dedup();
                let mut children = |parent| {
                    core::array::from_fn(|j| {
                        *level
                            .entry(4 * parent + j as u64)
                            .or_insert_with(|| self.digest())
                    })
                };
                let inputs: Vec<(u64, [Digest; 4])> =
                    keys.into_iter().map(|p| (p, children(p))).collect();
                let hashed = inputs.into_par_iter().with_min_len(8);
                parents.extend(hashed.map(|(p, c)| (p, node(c))).collect::<Vec<_>>());
            }
            tree.push(parents);
        }
        let path = |i: u64| {
            (0..levels)
                .map(|d| {
                    let own = i >> (2 * d);
                    let mut others = (own & !3..=own | 3).filter(|&j| j != own);
                    core::array::from_fn(|_| {
                        others
                            .next()
                            .and_then(|j| tree[d].get(&j))
                            .copied()
                            .unwrap_or_default()
                    })
                })
                .collect()
        };
        let own = |i: u64| {
            let nodes = tree.iter().enumerate();
            nodes
                .filter_map(|(d, level)| level.get(&(i >> (2 * d))).copied())
                .collect()
        };
        draws
            .iter()
            .map(|&i| {
                let leaf: Vec<Ef> = leaves.get(&i).cloned().unwrap_or_default();
                Opening {
                    blocks: if in_base { 1 } else { leaf.len() / 4 },
                    leaf,
                    path: path(i),
                    nodes: own(i),
                }
            })
            .collect()
    }
}

/// Checks of the native verifier that the first recursive verifier left out.
///
/// The native verifier decodes the last lane of each root, the first value of
/// each table and each nonce as base elements. It also draws the points out of
/// the domain again until they avoid two small sets. A circuit has cells of
/// the cubic field and takes the first draw, so it has to constrain both.
///
/// The mode follows from the policy of the proof that a program verifies. It
/// is part of the program and never depends on a proof.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Checks {
    /// Neither check. The fixed core and every chain of a single proof are
    /// compiled with this mode, and the L1 verifier pins the core.
    Legacy,
    /// Both, with the digit rows of [`Circuit::base_element`]. An aggregate has
    /// room for them.
    Digits,
    /// Both, with the squarings of [`Circuit::base_power`]. The verifier of an
    /// n22 proof leaves two digit rows of [`Layout::SHRINK_N20`].
    Powers,
}

impl Checks {
    /// Mode of a shrink program for a proof under `policy`.
    #[must_use]
    pub const fn of_shrink(policy: Policy) -> Self {
        if policy.aggregation() {
            Self::Powers
        } else {
            Self::Legacy
        }
    }
    /// Constrain a cell that the native verifier decodes as a base element.
    fn base(self, c: &mut Circuit, x: Var) {
        match self {
            Self::Legacy => {}
            Self::Digits => c.base_element(x),
            Self::Powers => c.base_power(x),
        }
    }
    /// The filter of `ood` in `starkryoshka_whir`. The point is no root of unity
    /// of order `2^degree` and not in the evaluation domain of the next round,
    /// a coset of size `2^domain`.
    pub(crate) fn outside(self, c: &mut Circuit, point: Var, degree: usize, domain: usize) {
        if self == Self::Legacy {
            return;
        }
        let square = |c: &mut Circuit, x: Var, times: usize| (0..times).fold(x, |x, _| c.mul(x, x));
        let low = square(c, point, degree);
        let high = square(c, low, domain - degree);
        let shift = c.base(Fp::COSET_SHIFT.pow(1 << domain));
        for (power, excluded) in [(low, Var::ONE), (high, shift)] {
            let other = c.sub(power, excluded);
            c.inverse(other);
        }
    }
}

/// Statement of a verified proof.
#[derive(Clone, Copy, Debug)]
pub struct Statement {
    /// Program digest.
    pub program: [Var; 4],
    /// Public words.
    pub public: [Var; PUBLIC_WORDS],
}

/// `sum c[i] x^i`.
fn horner(c: &mut Circuit, terms: &[Var], x: Var) -> Var {
    let Some((&last, rest)) = terms.split_last() else {
        return Var::ZERO;
    };
    rest.iter().rev().fold(last, |v, &t| c.fma(v, x, t))
}

/// Equality weights, least significant variable first.
fn eq_table(c: &mut Circuit, point: &[Var]) -> Vec<Var> {
    let mut t = vec![Var::ONE];
    for &x in point {
        let high: Vec<Var> = t.iter().map(|&v| c.mul(v, x)).collect();
        for (low, &h) in t.iter_mut().zip(&high) {
            *low = c.sub(*low, h);
        }
        t.extend(high);
    }
    t
}

/// Value of a multilinear polynomial given by its table.
fn multilinear(c: &mut Circuit, table: Var, point: &[Var]) -> Var {
    let (low, high) = point.split_at(point.len() / 2);
    let [low, high] = [low, high].map(|p| eq_table(c, p));
    let rows: Vec<(Var, Var)> = high
        .iter()
        .enumerate()
        .map(|(i, &h)| {
            let row = table.at(i * low.len());
            let pairs: Vec<_> = (0..low.len()).map(|j| (low[j], row.at(j))).collect();
            (h, c.dot(&pairs, Var::ZERO))
        })
        .collect();
    c.dot(&rows, Var::ZERO)
}

/// Batched opening functional at the WHIR folding coins, for either table.
/// `eta` holds its powers `eta^(2^i)`.
fn functional(c: &mut Circuit, point: &[Var], eta: &[Var; 7], coins: &[Var]) -> Var {
    let (rows, cols) = coins.split_at(point.len());
    // Equality kernel and its shift by one row, without wrap-around.
    let [mut equal, mut carry] = [Var::ONE; 2];
    let mut shifted = Var::ZERO;
    for (&y, &x) in point.iter().zip(rows) {
        let both = c.mul(y, x);
        let [only_y, only_x] = [c.sub(y, both), c.sub(x, both)];
        let minus = Fp::MINUS_ONE;
        let same = c.linear([(minus, y), (minus, only_x), (Fp::ONE, both)], Var::ONE);
        shifted = c.dot(&[(shifted, same), (carry, only_x)], Var::ZERO);
        carry = c.mul(carry, only_y);
        equal = c.mul(equal, same);
    }
    // `sum_i eq(i, cols) eta^i` over all columns, and over the leading 20.
    let less: Vec<Var> = cols.iter().map(|&x| c.sub(Var::ONE, x)).collect();
    let factors: Vec<Var> = (0..COL_LOG)
        .map(|b| c.fma(cols[b], eta[b], less[b]))
        .collect();
    let four = c.mul(factors[0], factors[1]);
    let sixteen = c.mul(four, factors[2]);
    let sixteen = c.mul(sixteen, factors[3]);
    let all = c.mul(sixteen, factors[4]);
    let all = c.mul(all, factors[5]);
    let first = c.mul(less[4], sixteen);
    let second = c.mul(less[2], less[3]);
    let second = c.mul(second, four);
    let scale = c.mul(cols[4], eta[4]);
    let leading = c.fma(second, scale, first);
    let leading = c.mul(leading, less[5]);
    let leading = c.mul(leading, eta[6]);
    c.dot(&[(equal, all), (shifted, leading)], Var::ZERO)
}

fn lift(d: &Digest) -> [Ef; 4] {
    d.map(Ef::from_base)
}

/// Verify one two-tree proof of the relation `air` with the given schedule.
/// `description` is the digest of its protocol description.
///
/// The program digest and the public words of the proof are read from the
/// transcript, so that the caller constrains them. `checks` covers the cells
/// of the proof alone.
pub fn verify<M: Air>(
    c: &mut Circuit,
    checks: Checks,
    air: M,
    p: &WhirParams,
    description: Digest,
    (program, public): (Digest, [Fp; PUBLIC_WORDS]),
    proof: &mut ProofReader,
) -> Statement {
    let mut message = lift(&description).to_vec();
    message.extend(lift(&program));
    message.extend(public.map(Ef::from_base));
    let head = c.absorb(&message);
    for (i, &d) in description.iter().enumerate() {
        let d = c.base(d);
        c.equal(d, head.at(i));
    }
    let statement = Statement {
        program: core::array::from_fn(|i| head.at(4 + i)),
        public: core::array::from_fn(|i| head.at(8 + i)),
    };

    let commit = |c: &mut Circuit, proof: &mut ProofReader| {
        let ([x, y, z, w], first) = (proof.digest(), proof.base());
        let root = c.absorb(&[Ef([x, y, z]), Ef::from_base(w), Ef::from_base(first)]);
        for i in 1..3 {
            checks.base(c, root.at(i));
        }
        root
    };
    let main_table = commit(c, proof);
    let bus = [c.draw(), c.draw()];
    let aux_table = commit(c, proof);
    let alpha = c.draw();
    let rho: Vec<Var> = (0..air.row_log()).map(|_| c.draw()).collect();

    // Zerocheck. The constant term of a message follows from the claim.
    let mut claim = Var::ZERO;
    let mut point = Vec::with_capacity(air.row_log());
    for &rho in &rho {
        let m = c.absorb(&proof.fields(DEGREE));
        let r = c.draw();
        let cells: [Var; DEGREE] = core::array::from_fn(|i| m.at(i));
        let sum = c.sum(&cells);
        let value = horner(c, &cells, r);
        let minus = c.sub(Var::ZERO, rho);
        claim = c.dot(&[(minus, sum), (r, value)], claim);
        point.push(r);
    }
    let main = c.absorb(&proof.fields(MAIN_OPENINGS));
    let aux = c.absorb(&proof.fields(AUX_OPENINGS));
    let eta = c.draw();
    let relation = Relation::new(
        c,
        &air,
        statement.program,
        &statement.public,
        bus,
        alpha,
        |c, x| Some(c.inverse(x)),
    );
    let row = Row::new(
        |i| main.at(i),
        |i| main.at(COLS + i),
        |i| {
            if i < 3 {
                aux.at(i)
            } else {
                aux.at(3 + i.saturating_sub(INV))
            }
        },
        |i| aux.at(3 + 3 * PAIRS + i),
    );
    if let Some(relation) = relation {
        let selectors = air.selectors_at_point(c, &point);
        let value = evaluate(&air, c, &row, &selectors, &relation);
        c.equal(value, claim);
    }

    // Claims on both tables, batched by powers of `eta`.
    let mut squares = [eta; 7];
    for i in 1..7 {
        squares[i] = c.mul(squares[i - 1], squares[i - 1]);
    }
    let cells = |first: Var, count: usize| (0..count).map(|i| first.at(i)).collect::<Vec<_>>();
    let main_value = horner(c, &cells(main, MAIN_OPENINGS), eta);
    let aux_value = {
        let sum = horner(c, &cells(aux, 3), eta);
        let pairs = horner(c, &cells(aux.at(3), 3 * PAIRS), eta);
        let next = horner(c, &cells(aux.at(3 + 3 * PAIRS), 3), eta);
        let place = c.mul(squares[2], squares[4]);
        let place_next = squares[6];
        c.dot(&[(place, pairs), (place_next, next)], sum)
    };
    whir_with(
        c,
        (checks, p),
        proof,
        [aux_table, main_table],
        [aux_value, main_value],
        |c, coins| functional(c, &point, &squares, coins),
    );
    statement
}

/// [`whir_with`] for the tables of a first proof.
fn whir(
    c: &mut Circuit,
    p: &WhirParams,
    proof: &mut ProofReader,
    tables: [Var; 2],
    values: [Var; 2],
    functional: impl FnOnce(&mut Circuit, &[Var]) -> Var,
) {
    let mode = (Checks::Legacy, p);
    whir_with(c, mode, proof, tables, values, functional);
}

/// Open both tables at one functional.
#[expect(clippy::too_many_lines, reason = "one protocol in order")]
fn whir_with(
    c: &mut Circuit,
    (checks, p): (Checks, &WhirParams),
    proof: &mut ProofReader,
    tables: [Var; 2],
    values: [Var; 2],
    functional: impl FnOnce(&mut Circuit, &[Var]) -> Var,
) {
    for v in values {
        let value = c.get(v);
        let cell = c.absorb(&[value]);
        c.equal(v, cell);
    }
    let [alpha, beta] = [c.draw(), c.draw()];
    let [first, value] =
        [[tables[0].at(2), tables[1].at(2)], values].map(|[w, s]| c.fma(alpha, s, w));
    let mut claim = c.fma(beta, value, first);

    let n = p.log_degree as usize;
    // Folding coins in order. Zeros after them pad the equality products.
    let coins = c.reserve(n + 7);
    for i in n..n + 7 {
        c.equal(Var::ZERO, coins.at(i));
    }
    let fold = |c: &mut Circuit, proof: &mut ProofReader, claim: &mut Var, from: usize, to| {
        for i in from..to {
            let m = c.absorb(&proof.fields(2));
            let r = c.draw();
            c.assign(coins.at(i), r);
            // With `h1 = claim - h0`, interpolate `h` at `0, 1, 2`.
            let half = |x: u64| Fp::from_u64(x) * Fp::HALF;
            let second = c.linear(
                [(half(3), m), (half(1), m.at(1)), (Fp::MINUS_ONE, *claim)],
                Var::ZERO,
            );
            let slope = c.linear(
                [(Fp::TWO, *claim), (-half(7), m), (-half(1), m.at(1))],
                Var::ZERO,
            );
            let slope = c.fma(r, second, slope);
            *claim = c.fma(r, slope, m);
        }
    };

    let mut terms = Vec::new();
    let mut used = 0;
    let mut root = tables[0];
    let mut domain = n + p.log_inv_rate as usize;
    let mut closing = None;
    let rounds = p.folding_factors.len();
    for i in 0..rounds {
        let k = usize::from(p.folding_factors[i]);
        let folding = coins.at(used);
        fold(c, proof, &mut claim, used, used + k);
        used += k;
        let mut answers = Vec::new();
        let next = if i + 1 < rounds {
            let [x, y, z, w] = proof.digest();
            let next = c.absorb(&[Ef([x, y, z]), Ef::from_base(w)]);
            checks.base(c, next.at(1));
            let point = c.draw();
            let domain = domain - usize::from(p.domain_shrink[i]);
            checks.outside(c, point, n - used, domain);
            answers.push((c.absorb(&proof.fields(1)), point));
            Some(next)
        } else {
            closing = Some(c.absorb(&proof.fields(1 << (n - used))));
            None
        };
        let nonce = c.absorb(&[Ef::from_base(proof.base())]);
        checks.base(c, nonce);
        let work = c.draw();
        let bits = usize::from(p.grinding_bits_queries[i]);
        assert!(bits.is_multiple_of(2) && bits >= 2 * digits::MIN);
        c.work(work, bits / 2);
        let levels = (domain - k) / 2;
        let draws: Vec<Var> = (0..p.num_queries[i]).map(|_| c.draw()).collect();
        let generator = subgroup(domain);
        let shared = Round {
            coins: folding,
            generator: c.base(generator),
            batch: alpha,
            roots: [Some(root), (i == 0).then_some(tables[1])],
        };
        let draws: Vec<Var> = draws.into_iter().map(|d| c.index(d, levels)).collect();
        let indices: Vec<u64> = draws.iter().map(|&v| c.get(v).0[0].as_u64()).collect();
        let witness = proof.openings(&indices, i == 0, levels);
        let setup = if i == 0 {
            proof.openings(&indices, true, levels)
        } else {
            Vec::new()
        };
        let sampled = answers.len();
        for (j, index) in draws.into_iter().enumerate() {
            let openings = [witness.get(j), setup.get(j)];
            let out = c.query(&shared, index, openings);
            answers.push((out, out.at(1)));
        }
        let values: Vec<Ef> = answers[sampled..].iter().map(|a| c.get(a.0)).collect();
        let shift = c.absorb(&values);
        for (j, a) in answers[sampled..].iter().enumerate() {
            c.equal(a.0, shift.at(j));
        }
        let gamma = c.draw();
        let mut power = gamma;
        let mut batch = Vec::new();
        for (j, &(value, point)) in answers.iter().enumerate() {
            if j > 0 {
                power = c.mul(power, gamma);
            }
            batch.push((power, value));
            terms.push((point, power, used));
        }
        claim = c.dot(&batch, claim);
        if let Some(next) = next {
            root = next;
        }
        domain -= usize::from(p.domain_shrink[i]);
    }
    fold(c, proof, &mut claim, used, n);

    let all: Vec<Var> = (0..n).map(|i| coins.at(i)).collect();
    let mut sum = Vec::new();
    for (point, weight, start) in terms {
        sum.push(c.equality(coins.at(start), n - start, point, weight));
    }
    let origin = all.iter().fold(Var::ONE, |v, &r| {
        let less = c.sub(Var::ONE, r);
        c.mul(v, less)
    });
    let projection = functional(c, &all);
    let mut total = c.fma(beta, projection, origin);
    for part in sum.chunks(16) {
        let part = c.sum(part);
        total = c.sum(&[total, part]);
    }
    if let Some(table) = closing {
        let value = multilinear(c, table, &all[used..]);
        let check = c.mul(value, total);
        c.equal(check, claim);
    }
}

/// Statement of the proof that verifies a proof for `key`. Its program key
/// commits to the program of `key` and to the inner program key.
#[must_use]
pub fn outer_statement<M: Air>(key: &Key<M>, public: PublicInputs) -> PublicInputs {
    let words = public_words(public);
    let mut cells = [Ef::ZERO; 8];
    let digests = key.program.iter().chain(&words[1..5]);
    for (cell, &lane) in cells.iter_mut().zip(digests) {
        *cell = Ef::from_base(lane);
    }
    PublicInputs {
        program_vkey: encode(leaf_digest(&cells)),
        ..public
    }
}

/// The shrink program: verify one proof for `key` and pass its statement on.
/// Returns the outer statement and the circuit. The relation of `key` is the
/// generic machine or any dedicated [`Air`]; the circuit is the same kind
/// either way, so [`complete`] places both on the same shrink machine.
///
/// The policy of `key` decides the [`Checks`].
///
/// # Errors
/// Rejects an invalid key and one-tree machines.
pub fn shrink<M: Air>(
    key: &Key<M>,
    public: PublicInputs,
    proof: &mut ProofReader,
) -> Result<(PublicInputs, Circuit), RvmError> {
    shrink_with(Checks::of_shrink(key.policy), key, public, proof)
}

/// [`shrink`] with any [`Checks`].
pub(crate) fn shrink_with<M: Air>(
    checks: Checks,
    key: &Key<M>,
    public: PublicInputs,
    proof: &mut ProofReader,
) -> Result<(PublicInputs, Circuit), RvmError> {
    if key.policy.one_tree() {
        return Err(RvmError::Statement);
    }
    let outer = outer_statement(key, public);
    let mut circuit = Circuit::new(public_words(outer));
    let c = &mut circuit;
    let schedule = key.policy.schedule()?;
    let statement = (key.program, public_words(public));
    let inner = verify(
        c,
        checks,
        key.layout,
        &schedule,
        key.description()?,
        statement,
        proof,
    );
    let mut lanes = [Var::ZERO; 8];
    lanes[..4].copy_from_slice(&inner.program);
    lanes[4..].copy_from_slice(&inner.public[1..5]);
    // The other public words equal those of the machine, which are base
    // elements, and so does the second cell of the digest.
    for lane in lanes {
        checks.base(c, lane);
    }
    let digest = c.compress(lanes);
    let word = |i: usize| Var::public(1 + i);
    let [u, u2] = [U, U2].map(|x| c.constant(x));
    let first = c.dot(&[(u, word(1)), (u2, word(2))], word(0));
    c.equal(first, digest);
    c.equal(word(3), digest.at(1));
    for i in [0, 5, 6, 7, 8] {
        c.equal(inner.public[i], Var::public(i));
    }
    Ok((outer, circuit))
}

/// Complete a shrink circuit for its machine.
///
/// # Errors
/// Rejects a circuit that exceeds the machine.
pub fn complete(policy: Policy, circuit: Circuit) -> Result<Finished, RvmError> {
    let finished = if matches!(policy, Policy::SHRINK_N20 | Policy::AGG_SHRINK_N20) {
        circuit.finish_as(&Layout::SHRINK_N20)
    } else {
        circuit.finish(policy.row_log())
    };
    finished
        .filter(|f| f.layout.row_log == policy.row_log())
        .ok_or(RvmError::Statement)
}

/// Key of the machine that verifies proofs for `inner`.
///
/// # Errors
/// Rejects an inner verifier that exceeds the machine.
pub fn shrink_key<M: Air>(policy: Policy, inner: &Key<M>) -> Result<Key, RvmError> {
    let public = PublicInputs {
        zkvm_id: ZkVmId::LeanVm,
        program_vkey: [0; 32],
        public_values_hash: [0; 32],
    };
    let (_, circuit) = shrink(inner, public, &mut ProofReader::blank())?;
    let finished = complete(policy, circuit)?;
    Ok(Key {
        policy,
        layout: finished.layout,
        program: finished.program_digest(),
    })
}
