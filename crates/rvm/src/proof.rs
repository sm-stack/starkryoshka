//! Proof system: one or two committed tables, one zerocheck, one WHIR opening.
//!
//! A two-tree machine, which the recursion program can verify:
//!
//! 0. Absorb the statement: the digest of [`Key::description`], the program
//!    digest and the nine public words, one element each.
//! 1. Commit `main`, which holds every multiplicity. Draw `beta`, `gamma`.
//! 2. Commit `aux`. Draw `alpha` and the zerocheck point.
//! 3. Run the zerocheck and send all openings at its point.
//! 4. Batch the openings with `eta` and open both tables together.
//!
//! The one-tree core, which only Stage B verifies, has no `aux`. After step 1
//! it reduces the lookup argument with [`crate::gkr`] to a claim on the terms
//! at a random row, draws `alpha` and runs the zerocheck at that row.

use starkryoshka_adapter_common::PublicInputs;
use starkryoshka_field::{Ef, Fp};
use starkryoshka_transcript::{
    TranscriptError,
    poseidon2::{Digest, StageATranscript, decode},
    protocol::Coins,
};
use starkryoshka_whir::{StageA, WhirParams, WhirVerifier, WrapMode};

use crate::{
    air::{
        Batch, CHIP_CONSTRAINTS, Native, PUBLIC_WORDS, Relation, Row, TRANSCRIPT_TAG, evaluate,
        evaluate_one_tree, lift,
    },
    gkr::{self, LEAVES},
    layout::{
        COL_LOG, COLS, DEGREE, INV, Layout, MAX_ROW_LOG, NEXT_COLS, PAIRS, TERMS,
        selectors_at_point,
    },
};

const VERSION: &[u8] = b"starkryoshka/rvm/v2";

/// Transmitted openings of `main`: every column, then the leading columns of
/// the next row.
pub const MAIN_OPENINGS: usize = COLS + NEXT_COLS;
/// Transmitted openings of `aux`: the running sum, the pairs, and the running
/// sum of the next row. All other opened columns are zero.
pub const AUX_OPENINGS: usize = 3 + 3 * PAIRS + 3;

/// Proving or verification failure.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RvmError {
    /// Unsupported policy, block sizes or public inputs.
    Statement,
    /// Truncated or noncanonical proof.
    Encoding,
    /// Challenge derivation failed.
    Transcript,
    /// The constraint polynomial does not vanish.
    Relation,
    /// The commitment opening failed.
    Whir,
}
impl core::fmt::Display for RvmError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(f, "RVM {self:?}")
    }
}
impl core::error::Error for RvmError {}
impl From<TranscriptError> for RvmError {
    fn from(_: TranscriptError) -> Self {
        Self::Transcript
    }
}

pub(crate) type Result<T> = core::result::Result<T, RvmError>;

/// Trace height and commitment schedule.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Policy {
    row_log: usize,
    production: bool,
    one_tree: bool,
}

impl Policy {
    /// Core shrink machine, `2^13` rows in one tree.
    pub const CORE_SHRINK_N19: Self = Self {
        row_log: 13,
        production: true,
        one_tree: true,
    };
    /// Shrink machine between the adapter and the core, `2^14` rows.
    pub const SHRINK_N20: Self = Self {
        row_log: 14,
        production: true,
        one_tree: false,
    };
    /// Adapter machine, `2^18` rows.
    pub const ADAPTER_N24: Self = Self {
        row_log: 18,
        production: true,
        one_tree: false,
    };
    /// A schedule with a handful of queries. It has no security.
    #[cfg(any(test, feature = "test-vectors"))]
    #[must_use]
    pub const fn insecure_test_only(row_log: usize) -> Self {
        Self {
            row_log,
            production: false,
            one_tree: false,
        }
    }
    /// The same schedule with one tree, for odd `row_log`. It has no security.
    #[cfg(any(test, feature = "test-vectors"))]
    #[must_use]
    pub const fn insecure_one_tree_test_only(row_log: usize) -> Self {
        Self {
            row_log,
            production: false,
            one_tree: true,
        }
    }
    /// Whether the machine has no `aux` table. The recursion program verifies
    /// two-tree machines only.
    #[must_use]
    pub const fn one_tree(self) -> bool {
        self.one_tree
    }
    /// Logarithm of the trace height.
    #[must_use]
    pub const fn row_log(self) -> usize {
        self.row_log
    }
    /// Commitment schedule, checked by `soundcalc`.
    ///
    /// # Errors
    /// Rejects a height without a schedule.
    pub fn schedule(self) -> Result<WhirParams<'static>> {
        type Schedule = (
            usize,
            &'static [u8],
            &'static [u8],
            &'static [u8],
            &'static [u8],
        );
        let (log_inv_rate, folds, shrink, queries, work): Schedule =
            match (self.production, self.row_log) {
                (true, 13) => (8, &[5, 5], &[2, 1], &[29, 21], &[20, 20]),
                (true, 14) => (8, &[4; 3], &[2, 2, 1], &[29, 23, 20], &[24, 22, 20]),
                (true, 18) => (
                    4,
                    &[4; 4],
                    &[2, 2, 2, 1],
                    &[58, 39, 30, 24],
                    &[24, 24, 22, 20],
                ),
                // Quaternary trees need an even height, and the digit rows of
                // a recursive verifier need eight levels.
                (false, 8..=10) => (16 - self.row_log, &[4; 2], &[2, 1], &[4, 3], &[16; 2]),
                (false, 11..=14) => (18 - self.row_log, &[4; 3], &[2, 2, 1], &[4, 3, 2], &[16; 3]),
                (false, 15..=18) => (
                    20 - self.row_log,
                    &[4; 4],
                    &[2, 2, 2, 1],
                    &[4, 3, 2, 2],
                    &[16; 4],
                ),
                _ => return Err(RvmError::Statement),
            };
        Ok(WhirParams {
            log_degree: u32::try_from(self.row_log + COL_LOG).map_err(|_| RvmError::Statement)?,
            log_inv_rate: u32::try_from(log_inv_rate).map_err(|_| RvmError::Statement)?,
            folding_factors: folds,
            domain_shrink: shrink,
            num_queries: queries,
            grinding_bits_queries: work,
            num_ood_samples: &[1; 3][..folds.len() - 1],
            batch_size: if self.one_tree { 1 } else { 2 },
            constraint_degree: 3,
            hash_size_bits: 256,
            wrap_mode: WrapMode::NonZk,
            frontier_depth: 0,
            min_zk_blinding_dof: 0,
        })
    }
}

/// Verification key: a machine and its program.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Key {
    /// Trace height and commitment schedule.
    pub policy: Policy,
    /// Block sizes.
    pub layout: Layout,
    /// Program digest.
    pub program: Digest,
}

impl Key {
    /// The immutable machine that verifies every shrink proof. Its program
    /// follows from the verifier and [`Layout::SHRINK_N20`].
    pub const CORE_SHRINK: Self = Self {
        policy: Policy::CORE_SHRINK_N19,
        layout: Layout {
            row_log: 13,
            hash: 472,
            transcript: 200,
            chain: 1439,
            base_folds: 29,
            ext_folds: 44,
            digits: 75,
            equality: 128,
            dots: 481,
            sboxes: 38,
            gates: 484,
            constants: 16,
            memory: 395,
        },
        program: [
            Fp::from_u64(16_845_064_282_171_655_817),
            Fp::from_u64(15_772_236_519_494_257_250),
            Fp::from_u64(416_730_735_348_687_356),
            Fp::from_u64(17_155_344_339_724_800_865),
        ],
    };

    /// Digest of the protocol, its parameters and the block sizes. The
    /// transcript has no labels, so this binds the script. A recursive
    /// verifier has it as a constant.
    ///
    /// # Errors
    /// Rejects block sizes that do not match the policy.
    pub fn description(&self) -> Result<Digest> {
        let p = self.policy.schedule()?;
        if self.layout.row_log != self.policy.row_log || !self.layout.is_valid() {
            return Err(RvmError::Statement);
        }
        let shape = [COLS, NEXT_COLS, PAIRS, DEGREE, PUBLIC_WORDS];
        let shape = shape.map(|x| (x as u64).to_be_bytes());
        let sizes = self.layout.sizes().map(|x| (x as u64).to_be_bytes());
        // Two-tree descriptions are constants of the recursion programs.
        let suffix: &[&[u8]] = if self.policy.one_tree {
            &[b"gkr4", &[gkr::LEAVES.ilog2().to_be_bytes()[3]]]
        } else {
            &[]
        };
        let base: [&[u8]; 11] = [
            VERSION,
            &[u8::from(self.policy.production), p.batch_size],
            shape.as_flattened(),
            sizes.as_flattened(),
            &p.log_degree.to_be_bytes(),
            &p.log_inv_rate.to_be_bytes(),
            p.folding_factors,
            p.domain_shrink,
            p.num_queries,
            p.grinding_bits_queries,
            p.num_ood_samples,
        ];
        let mut parts: [&[u8]; 13] = [&[]; 13];
        let len = base.len() + suffix.len();
        parts[..base.len()].copy_from_slice(&base);
        parts[base.len()..len].copy_from_slice(suffix);
        Ok(StageATranscript::description(&parts[..len])?)
    }
}

/// The public words of a statement: the zkVM identifier, then the two
/// digests as four lanes each. A lane is eight big-endian bytes, the same
/// layout as [`encode`](starkryoshka_transcript::poseidon2::encode), reduced modulo `p`, so every byte string has words.
/// An outer verifier (the L1 contract) reduces the same way.
#[must_use]
pub fn public_words(public: PublicInputs) -> [Fp; PUBLIC_WORDS] {
    let mut out = [Fp::from_u64(public.zkvm_id as u64); PUBLIC_WORDS];
    let mut bytes = [0; 64];
    bytes[..32].copy_from_slice(&public.program_vkey);
    bytes[32..].copy_from_slice(&public.public_values_hash);
    for (word, lane) in out[1..].iter_mut().zip(bytes.as_chunks::<8>().0) {
        *word = Fp::from_u64(u64::from_be_bytes(*lane));
    }
    out
}

fn start(key: &Key, public: &[Fp; PUBLIC_WORDS]) -> Result<StageATranscript> {
    let mut message = [Ef::ZERO; 8 + PUBLIC_WORDS];
    message[..4].copy_from_slice(&lift(key.description()?));
    message[4..8].copy_from_slice(&lift(key.program));
    message[8..].copy_from_slice(&public.map(Ef::from_base));
    let mut t = StageATranscript::new([TRANSCRIPT_TAG, Fp::ZERO, Fp::ZERO, Fp::ZERO]);
    t.absorb_fields(b"statement", 0, &message)?;
    Ok(t)
}

/// Bind one root and the first value of its table.
fn commit(t: &mut StageATranscript, root: &Digest, first: Fp) -> Result<()> {
    let message = [
        Ef([root[0], root[1], root[2]]),
        Ef::from_base(root[3]),
        Ef::from_base(first),
    ];
    Ok(t.absorb_fields(b"commit", 0, &message)?)
}

fn horner(c: &[Ef], x: Ef) -> Ef {
    c.iter().rev().fold(Ef::ZERO, |v, &c| v * x + c)
}

/// One sumcheck round. The message holds the coefficients from one on of the
/// round polynomial `p` without its equality factor. The constant term
/// follows from `(1 - rho) p(0) + rho p(1) = claim`.
pub(crate) fn sumcheck_round(
    t: &mut StageATranscript,
    label: &[u8],
    round: usize,
    message: &[Ef],
    rho: Ef,
    claim: &mut Ef,
) -> Result<Ef> {
    let round = u32::try_from(round).map_err(|_| RvmError::Statement)?;
    t.absorb_fields(label, round, message)?;
    let r = t.challenge_field(label, round)?;
    *claim = *claim - rho * message.iter().copied().sum::<Ef>() + r * horner(message, r);
    Ok(r)
}

fn challenges<const N: usize>(t: &mut StageATranscript, label: &[u8]) -> Result<[Ef; N]> {
    let mut out = [Ef::ZERO; N];
    for (i, x) in (0..).zip(&mut out) {
        *x = t.challenge_field(label, i)?;
    }
    Ok(out)
}

/// Equality kernel and its shift by one row, for `point` and folding `coins`.
/// The shifted kernel is the extension of `y + 1 = x` without wrap-around.
fn kernels(point: &[Ef], coins: &[Ef]) -> [Ef; 2] {
    let [mut equal, mut carry] = [Ef::ONE; 2];
    let mut shifted = Ef::ZERO;
    for (&y, &x) in point.iter().zip(coins) {
        let (ny, nx) = (Ef::ONE - y, Ef::ONE - x);
        let same = ny * nx + y * x;
        // A pending carry is absorbed by a zero bit and passed on by a one.
        shifted = shifted * same + carry * ny * x;
        carry *= y * nx;
        equal *= same;
    }
    [equal, shifted]
}

/// Batched opening functional at the WHIR folding coins, for either table.
fn functional(point: &[Ef], eta: Ef, coins: &[Ef]) -> Ef {
    let (rows, cols) = coins.split_at(point.len());
    let mut columns = [Ef::ONE; COLS];
    for (b, &c) in cols.iter().enumerate() {
        for (i, x) in columns.iter_mut().enumerate() {
            *x *= if i >> b & 1 == 1 { c } else { Ef::ONE - c };
        }
    }
    let [equal, shifted] = kernels(point, rows);
    equal * horner(&columns, eta)
        + shifted * eta.pow(COLS as u64) * horner(&columns[..NEXT_COLS], eta)
}

fn opened_row(main: &[Ef; MAIN_OPENINGS], aux: &[Ef; AUX_OPENINGS]) -> Row<Ef> {
    Row::new(
        |c| main[c],
        |c| main[COLS + c],
        |c| aux[if c < 3 { c } else { c - INV + 3 }],
        |c| aux[3 + 3 * PAIRS + c],
    )
}

/// Batched openings of `aux`, including the columns known to be zero.
fn aux_value(aux: &[Ef; AUX_OPENINGS], eta: Ef) -> Ef {
    let (now, next) = aux.split_at(3 + 3 * PAIRS);
    horner(&now[..3], eta)
        + eta.pow(INV as u64) * horner(&now[3..], eta)
        + eta.pow(COLS as u64) * horner(next, eta)
}

fn relation(
    key: &Key,
    public: &[Fp; PUBLIC_WORDS],
    bus: [Ef; 2],
    alpha: Ef,
) -> Result<Relation<Ef>> {
    Relation::new(
        &mut Native,
        key.layout,
        lift(key.program),
        &public.map(Ef::from_base),
        bus,
        alpha,
        |_, x| x.inv(),
    )
    .ok_or(RvmError::Relation)
}

pub(crate) struct Reader<'a>(&'a [u8]);
impl Reader<'_> {
    fn word<const N: usize>(&mut self) -> Result<[u8; N]> {
        let (head, tail) = self.0.split_first_chunk().ok_or(RvmError::Encoding)?;
        self.0 = tail;
        Ok(*head)
    }
    fn base(&mut self) -> Result<Fp> {
        Fp::from_be_bytes(&self.word()?).ok_or(RvmError::Encoding)
    }
    fn digest(&mut self) -> Result<Digest> {
        decode(&self.word()?).ok_or(RvmError::Encoding)
    }
    pub(crate) fn fields<const N: usize>(&mut self) -> Result<[Ef; N]> {
        let mut out = [Ef::ZERO; N];
        for x in &mut out {
            *x = Ef::from_be_bytes(&self.word()?).ok_or(RvmError::Encoding)?;
        }
        Ok(out)
    }
}

/// Verify that the program of `key` accepts `public`. Allocation free.
///
/// # Errors
/// Rejects an unsupported key, a malformed proof or a false claim.
pub fn verify(key: &Key, public: PublicInputs, proof: &[u8]) -> Result<()> {
    if key.policy.one_tree {
        return verify_one_tree(key, public, proof);
    }
    let schedule = key.policy.schedule()?;
    let public = public_words(public);
    let mut input = Reader(proof);
    let mut t = start(key, &public)?;
    let (main_root, main_first) = (input.digest()?, input.base()?);
    commit(&mut t, &main_root, main_first)?;
    let bus = challenges::<2>(&mut t, b"bus")?;
    let (aux_root, aux_first) = (input.digest()?, input.base()?);
    commit(&mut t, &aux_root, aux_first)?;
    let [alpha] = challenges(&mut t, b"alpha")?;
    let mut point = [Ef::ZERO; MAX_ROW_LOG];
    let point = &mut point[..key.layout.row_log];
    for (i, x) in (0..).zip(&mut *point) {
        *x = t.challenge_field(b"rho", i)?;
    }
    let mut claim = Ef::ZERO;
    for (j, x) in point.iter_mut().enumerate() {
        let message: [Ef; DEGREE] = input.fields()?;
        *x = sumcheck_round(&mut t, b"zerocheck", j, &message, *x, &mut claim)?;
    }
    let main = input.fields()?;
    let aux = input.fields()?;
    t.absorb_fields(b"main", 0, &main)?;
    t.absorb_fields(b"aux", 0, &aux)?;
    let relation = relation(key, &public, bus, alpha)?;
    let selectors = selectors_at_point(&mut Native, &key.layout, point);
    let value = evaluate(&mut Native, &opened_row(&main, &aux), &selectors, &relation);
    if value != claim {
        return Err(RvmError::Relation);
    }
    let [eta] = challenges(&mut t, b"eta")?;
    WhirVerifier::<StageA>::verify_direct_dual(
        schedule,
        t.state(),
        aux_root,
        main_root,
        Ef::from_base(aux_first),
        Ef::from_base(main_first),
        aux_value(&aux, eta),
        horner(&main, eta),
        input.0,
        |coins, poly| Ok(functional(point, eta, coins) * poly[0]),
    )
    .map_err(|_| RvmError::Whir)
}

/// Weights of the lookup terms in the claim that ends the lookup argument.
fn batch(term: &[Ef; gkr::TERM_LOG], lambda: Ef) -> Batch<Ef> {
    let mut eq = [Ef::ONE; LEAVES];
    for (b, &c) in term.iter().enumerate() {
        for (i, x) in eq.iter_mut().enumerate() {
            *x *= if i >> b & 1 == 1 { c } else { Ef::ONE - c };
        }
    }
    Batch {
        num: core::array::from_fn(|i| eq[i]),
        den: core::array::from_fn(|i| lambda * eq[i]),
        rest: lambda * eq[TERMS..].iter().copied().sum::<Ef>(),
    }
}

/// The openings of a one-tree machine as a row.
fn one_tree_row(main: &[Ef; MAIN_OPENINGS]) -> Row<Ef> {
    opened_row(main, &[Ef::ZERO; AUX_OPENINGS])
}

/// [`verify`] for a machine without an `aux` table.
fn verify_one_tree(key: &Key, public: PublicInputs, proof: &[u8]) -> Result<()> {
    let schedule = key.policy.schedule()?;
    let public = public_words(public);
    let mut input = Reader(proof);
    let mut t = start(key, &public)?;
    let (root, first) = (input.digest()?, input.base()?);
    commit(&mut t, &root, first)?;
    let bus = challenges::<2>(&mut t, b"bus")?;
    let sum = relation(key, &public, bus, Ef::ZERO)?.public;
    let leaf = gkr::verify(&mut t, &mut input, key.layout.row_log, sum)?;
    let [alpha] = challenges(&mut t, b"alpha")?;
    let relation = relation(key, &public, bus, alpha)?;
    let mut point = leaf.row;
    let point = &mut point[..key.layout.row_log];
    let mut claim = relation.alpha[CHIP_CONSTRAINTS] * leaf.claim;
    for (j, x) in point.iter_mut().enumerate() {
        let message: [Ef; DEGREE] = input.fields()?;
        *x = sumcheck_round(&mut t, b"zerocheck", j, &message, *x, &mut claim)?;
    }
    let main = input.fields()?;
    t.absorb_fields(b"main", 0, &main)?;
    let selectors = selectors_at_point(&mut Native, &key.layout, point);
    let batch = batch(&leaf.term, leaf.lambda);
    let row = one_tree_row(&main);
    if evaluate_one_tree(&mut Native, &row, &selectors, &relation, &batch) != claim {
        return Err(RvmError::Relation);
    }
    let [eta] = challenges(&mut t, b"eta")?;
    WhirVerifier::<StageA>::verify_direct_prefix(
        schedule,
        t.state(),
        root,
        Ef::from_base(first),
        horner(&main, eta),
        input.0,
        None,
        |coins, poly| Ok(functional(point, eta, coins) * poly[0]),
    )
    .map_err(|_| RvmError::Whir)
}

/// The arithmetic of [`verify`] without its hashing, for an outer verifier
/// that receives every challenge and prover value as a public field element
/// and proves the transcript and the Merkle paths itself (Stage B).
pub mod native {
    use super::{
        CHIP_CONSTRAINTS, Ef, Fp, Key, MAIN_OPENINGS, Native, PUBLIC_WORDS, Result, RvmError,
        batch, evaluate_one_tree, lift, one_tree_row, relation, selectors_at_point,
    };
    use crate::gkr::TERM_LOG;

    /// The statement message: description digest, program digest and the
    /// public words, absorbed first from capacity `[TRANSCRIPT_TAG, 0, 0, 0]`.
    ///
    /// # Errors
    /// Rejects an unsupported key.
    pub fn statement(key: &Key, public: &[Fp; PUBLIC_WORDS]) -> Result<[Ef; 8 + PUBLIC_WORDS]> {
        let mut message = [Ef::ZERO; 8 + PUBLIC_WORDS];
        message[..4].copy_from_slice(&lift(key.description()?));
        message[4..8].copy_from_slice(&lift(key.program));
        message[8..].copy_from_slice(&public.map(Ef::from_base));
        Ok(message)
    }

    /// The public terms of the bus: the lookup terms of all rows sum to
    /// their negative.
    ///
    /// # Errors
    /// Rejects degenerate bus challenges.
    pub fn public_sum(key: &Key, public: &[Fp; PUBLIC_WORDS], bus: [Ef; 2]) -> Result<Ef> {
        Ok(relation(key, public, bus, Ef::ZERO)?.public)
    }

    /// Weight of the claim of the lookup argument in the zerocheck.
    #[must_use]
    pub fn leaf_weight(alpha: Ef) -> Ef {
        alpha.pow(CHIP_CONSTRAINTS as u64)
    }

    /// The last claim of the zerocheck: the constraint polynomial at its
    /// point `point` and the openings, with the lookup terms batched at the
    /// coordinates `term` and the weight `lambda`.
    ///
    /// # Errors
    /// Rejects a two-tree key, degenerate bus challenges and a point of the
    /// wrong length.
    #[expect(clippy::too_many_arguments, reason = "one value for each challenge")]
    pub fn air(
        key: &Key,
        public: &[Fp; PUBLIC_WORDS],
        bus: [Ef; 2],
        alpha: Ef,
        term: &[Ef; TERM_LOG],
        lambda: Ef,
        point: &[Ef],
        main: &[Ef; MAIN_OPENINGS],
    ) -> Result<Ef> {
        if !key.policy.one_tree || point.len() != key.layout.row_log {
            return Err(RvmError::Statement);
        }
        let relation = relation(key, public, bus, alpha)?;
        let selectors = selectors_at_point(&mut Native, &key.layout, point);
        Ok(evaluate_one_tree(
            &mut Native,
            &one_tree_row(main),
            &selectors,
            &relation,
            &batch(term, lambda),
        ))
    }

    /// The batched value that opens `main`.
    #[must_use]
    pub fn value(main: &[Ef; MAIN_OPENINGS], eta: Ef) -> Ef {
        super::horner(main, eta)
    }

    /// The opening functional at the WHIR coins, as [`verify`] supplies it.
    #[must_use]
    pub fn functional(point: &[Ef], eta: Ef, coins: &[Ef]) -> Ef {
        super::functional(point, eta, coins)
    }
}

#[cfg(feature = "prover")]
mod prover {
    use super::{
        AUX_OPENINGS, CHIP_CONSTRAINTS, COLS, DEGREE, Digest, Ef, Fp, INV, Key, LEAVES, Layout,
        MAIN_OPENINGS, NEXT_COLS, Native, PAIRS, PublicInputs, Result, Row, RvmError, StageA,
        StageATranscript, aux_value, batch, challenges, commit, evaluate, evaluate_one_tree, gkr,
        horner, one_tree_row, opened_row, public_words, relation, selectors_at_point, start,
        sumcheck_round,
    };
    use crate::{
        air::terms,
        layout::{sel, selectors_at_row, slot},
        poly::{eq_table, interpolate},
        witness::{Trace, auxiliary, row},
    };
    use alloc::{vec, vec::Vec};
    use rayon::prelude::*;
    use starkryoshka_transcript::{poseidon2::encode, protocol::Coins};
    use starkryoshka_whir::{Committed, Tensor};

    type Selectors = [Ef; sel::COUNT];
    /// Zerocheck rounds that are computed from the committed tables.
    const LAZY_ROUNDS: usize = 2;
    /// Columns of the folded evaluation table.
    const WIDTH: usize = COLS + NEXT_COLS + 3 + 3 * PAIRS + 3 + sel::COUNT;

    fn flatten(row: &Row<Ef>, s: &Selectors) -> [Ef; WIDTH] {
        let mut out = [Ef::ZERO; WIDTH];
        let values = (row.main.iter())
            .chain(&row.next)
            .chain(&row.sum)
            .chain(row.pairs.as_flattened())
            .chain(&row.sum_next)
            .chain(s);
        for (o, &v) in out.iter_mut().zip(values) {
            *o = v;
        }
        out
    }
    fn split(v: &[Ef; WIDTH]) -> (Row<Ef>, Selectors) {
        let (main, aux) = v.split_at(MAIN_OPENINGS);
        let row = Row::new(
            |c| main[c],
            |c| main[COLS + c],
            |c| aux[if c < 3 { c } else { c - INV + 3 }],
            |c| aux[3 + 3 * PAIRS + c],
        );
        (row, core::array::from_fn(|c| aux[AUX_OPENINGS + c]))
    }

    fn round_values(
        weights: &[Ef],
        evaluate: &(impl Fn(&Row<Ef>, &Selectors) -> Ef + Sync),
        rows: impl Fn(usize) -> [Ef; WIDTH] + Sync,
    ) -> [Ef; DEGREE + 1] {
        weights
            .par_iter()
            .enumerate()
            .with_min_len(8)
            .map(|(i, &w)| {
                let mut at = rows(2 * i);
                let mut step = rows(2 * i + 1);
                for (d, &v) in step.iter_mut().zip(&at) {
                    *d -= v;
                }
                let mut out = [Ef::ZERO; DEGREE + 1];
                for o in &mut out {
                    let (row, s) = split(&at);
                    *o = w * evaluate(&row, &s);
                    for (v, &d) in at.iter_mut().zip(&step) {
                        *v += d;
                    }
                }
                out
            })
            .reduce(
                || [Ef::ZERO; DEGREE + 1],
                |a, b| core::array::from_fn(|i| a[i] + b[i]),
            )
    }

    /// Openings of the given columns, then of the leading `next` columns one
    /// row further.
    fn openings<const N: usize>(
        table: &[Fp],
        eq: &[Ef],
        l: &Layout,
        columns: &[usize],
        next: usize,
    ) -> [Ef; N] {
        let list: Vec<(usize, usize)> = (columns.iter().map(|&c| (c, 0)))
            .chain((0..next).map(|c| (c, 1)))
            .collect();
        let values: Vec<Ef> = list
            .into_par_iter()
            .map(|(col, skip)| {
                let at = slot(0, col, l.row_log);
                let values = &table[at + skip..at + l.rows()];
                values.iter().zip(eq).map(|(&v, &e)| e * v).sum()
            })
            .collect();
        core::array::from_fn(|i| values[i])
    }

    /// The batched opening functional: the columns of this row, then the
    /// leading columns of the next one.
    fn weights(eq: Vec<Ef>, eta: Ef, l: &Layout) -> [Tensor; 2] {
        let mut next = vec![Ef::ZERO; l.rows()];
        next[1..].copy_from_slice(&eq[..l.rows() - 1]);
        let mut power = Ef::ONE;
        let mut powers = |count| {
            let mut column = || {
                let v = power;
                power *= eta;
                v
            };
            (0..count).map(|_| column()).collect()
        };
        [(eq, COLS), (next, NEXT_COLS)].map(|(rows, count)| Tensor {
            rows,
            cols: powers(count),
        })
    }

    /// Prove that `evaluate`, weighted by equality with `rho`, sums to `claim`
    /// and append the messages. Returns the point and the claimed value there.
    #[expect(clippy::too_many_arguments, reason = "the statement and the channel")]
    fn zerocheck(
        t: &mut StageATranscript,
        out: &mut Vec<u8>,
        [main, aux]: [&[Fp]; 2],
        l: &Layout,
        evaluate: &(impl Fn(&Row<Ef>, &Selectors) -> Ef + Sync),
        mut claim: Ef,
        rho: &[Ef],
        honest: bool,
    ) -> Result<(Vec<Ef>, Ef)> {
        let mut point = Vec::with_capacity(l.row_log);
        // The folded table is wide. It is stored only once it is small, and
        // computed from the committed tables before that.
        let mut table: Vec<[Ef; WIDTH]> = Vec::new();
        for j in 0..l.row_log {
            let eq = eq_table(&rho[j + 1..]);
            let folds = eq_table(&point);
            let base = |r: usize| {
                let mut out = [Ef::ZERO; WIDTH];
                for (i, &e) in folds.iter().enumerate() {
                    let r = r * folds.len() + i;
                    let row = row(main, aux, r, l.row_log);
                    let v = flatten(&row, &selectors_at_row(l, r));
                    if j == 0 {
                        return v;
                    }
                    // Every committed value is in the base field.
                    for (o, v) in out.iter_mut().zip(v) {
                        *o += e * v.0[0];
                    }
                }
                out
            };
            let mut values = if j <= LAZY_ROUNDS {
                round_values(&eq, evaluate, base)
            } else {
                round_values(&eq, evaluate, |r| table[r])
            };
            if honest && (Ef::ONE - rho[j]) * values[0] + rho[j] * values[1] != claim {
                return Err(RvmError::Relation);
            }
            interpolate(&mut values).ok_or(RvmError::Statement)?;
            let message: [Ef; DEGREE] = core::array::from_fn(|k| values[k + 1]);
            for c in message {
                out.extend(c.to_be_bytes());
            }
            let r = sumcheck_round(t, b"zerocheck", j, &message, rho[j], &mut claim)?;
            let fold =
                |a: [Ef; WIDTH], b: [Ef; WIDTH]| core::array::from_fn(|c| a[c] + r * (b[c] - a[c]));
            if j >= LAZY_ROUNDS {
                table = (0..eq.len())
                    .into_par_iter()
                    .map(|i| {
                        if j == LAZY_ROUNDS {
                            fold(base(2 * i), base(2 * i + 1))
                        } else {
                            fold(table[2 * i], table[2 * i + 1])
                        }
                    })
                    .collect();
            }
            point.push(r);
        }
        Ok((point, claim))
    }

    /// Prove one execution.
    ///
    /// # Errors
    /// Rejects a trace that does not match the key or violates a constraint.
    pub fn prove(key: &Key, public: PublicInputs, trace: &Trace) -> Result<Vec<u8>> {
        run(key, public, trace, true)
    }

    /// The prover body. Tests disable `honest` to obtain proofs of false
    /// statements.
    pub(crate) fn run(
        key: &Key,
        public: PublicInputs,
        trace: &Trace,
        honest: bool,
    ) -> Result<Vec<u8>> {
        let schedule = key.policy.schedule()?;
        let public = public_words(public);
        let l = &key.layout;
        if honest && (trace.layout, trace.program) != (key.layout, key.program)
            || trace.main.len() != COLS << l.row_log
        {
            return Err(RvmError::Statement);
        }
        if key.policy.one_tree {
            return run_one_tree(key, &public, trace, honest);
        }
        let mut out = Vec::new();
        let mut send = |root: Digest, first: Fp| {
            out.extend(encode(root));
            out.extend(first.to_be_bytes());
        };
        let mut t = start(key, &public)?;
        let staged =
            Committed::<StageA>::commit_setup(schedule, &trace.main).map_err(|_| RvmError::Whir)?;
        let main_first = trace.main[0];
        commit(&mut t, &staged.root(), main_first)?;
        send(staged.root(), main_first);
        let bus = challenges::<2>(&mut t, b"bus")?;
        // The auxiliary table does not depend on alpha.
        let partial = relation(key, &public, bus, Ef::ZERO)?;
        let aux = auxiliary(trace, &partial).ok_or(RvmError::Relation)?;
        let aux_first = aux[0];
        let committed = staged.attach_witness(&aux).map_err(|_| RvmError::Whir)?;
        commit(&mut t, &committed.roots().0, aux_first)?;
        send(committed.roots().0, aux_first);
        let [alpha] = challenges(&mut t, b"alpha")?;
        let relation = relation(key, &public, bus, alpha)?;
        let mut rho = vec![Ef::ZERO; l.row_log];
        t.challenge_fields(b"rho", 0, &mut rho)?;

        let (point, claim) = zerocheck(
            &mut t,
            &mut out,
            [&trace.main, &aux],
            l,
            &|row, s| evaluate(&mut Native, row, s, &relation),
            Ef::ZERO,
            &rho,
            honest,
        )?;
        let eq = eq_table(&point);
        let all: Vec<usize> = (0..COLS).collect();
        let used: Vec<usize> = (0..3).chain(INV..INV + 3 * PAIRS).collect();
        let main: [Ef; MAIN_OPENINGS] = openings(&trace.main, &eq, l, &all, NEXT_COLS);
        let opened: [Ef; AUX_OPENINGS] = openings(&aux, &eq, l, &used, 3);
        if honest {
            let selectors = selectors_at_point(&mut Native, l, &point);
            let row = opened_row(&main, &opened);
            if evaluate(&mut Native, &row, &selectors, &relation) != claim {
                return Err(RvmError::Relation);
            }
        }
        for v in main.iter().chain(&opened) {
            out.extend(v.to_be_bytes());
        }
        t.absorb_fields(b"main", 0, &main)?;
        t.absorb_fields(b"aux", 0, &opened)?;
        let [eta] = challenges(&mut t, b"eta")?;
        let proof = committed
            .prove_direct_dual(
                t.state(),
                &weights(eq, eta, l),
                Ef::from_base(aux_first),
                Ef::from_base(main_first),
                aux_value(&opened, eta),
                horner(&main, eta),
            )
            .map_err(|_| RvmError::Whir)?;
        out.extend(proof.encode());
        Ok(out)
    }

    /// The prover body of a machine without an `aux` table.
    fn run_one_tree(
        key: &Key,
        public: &[Fp; super::PUBLIC_WORDS],
        trace: &Trace,
        honest: bool,
    ) -> Result<Vec<u8>> {
        let l = &key.layout;
        let mut out = Vec::new();
        let mut t = start(key, public)?;
        let committed = Committed::<StageA>::new(key.policy.schedule()?, &trace.main, None)
            .map_err(|_| RvmError::Whir)?;
        let (root, first) = (committed.roots().0, trace.main[0]);
        commit(&mut t, &root, first)?;
        out.extend(encode(root));
        out.extend(first.to_be_bytes());
        let bus = challenges::<2>(&mut t, b"bus")?;
        // The lookup terms do not depend on alpha.
        let partial = relation(key, public, bus, Ef::ZERO)?;
        let aux = vec![Fp::ZERO; trace.main.len()];
        let mut leaves = vec![[Ef::ZERO, Ef::ONE]; LEAVES * l.rows()];
        leaves
            .par_chunks_exact_mut(LEAVES)
            .enumerate()
            .for_each(|(r, out)| {
                let row = row(&trace.main, &aux, r, l.row_log);
                let t = terms(&row, &selectors_at_row(l, r), &partial);
                for (o, v) in out.iter_mut().zip(t.num.into_iter().zip(t.den)) {
                    *o = v.into();
                }
            });
        let leaf = gkr::prove(&mut t, &mut out, leaves, l.row_log, partial.public, honest)?;
        let [alpha] = challenges(&mut t, b"alpha")?;
        let relation = relation(key, public, bus, alpha)?;
        let batch = batch(&leaf.term, leaf.lambda);
        let (point, claim) = zerocheck(
            &mut t,
            &mut out,
            [&trace.main, &aux],
            l,
            &|row, s| evaluate_one_tree(&mut Native, row, s, &relation, &batch),
            relation.alpha[CHIP_CONSTRAINTS] * leaf.claim,
            &leaf.row[..l.row_log],
            honest,
        )?;
        let eq = eq_table(&point);
        let all: Vec<usize> = (0..COLS).collect();
        let main: [Ef; MAIN_OPENINGS] = openings(&trace.main, &eq, l, &all, NEXT_COLS);
        if honest {
            let selectors = selectors_at_point(&mut Native, l, &point);
            let row = one_tree_row(&main);
            if evaluate_one_tree(&mut Native, &row, &selectors, &relation, &batch) != claim {
                return Err(RvmError::Relation);
            }
        }
        for v in &main {
            out.extend(v.to_be_bytes());
        }
        t.absorb_fields(b"main", 0, &main)?;
        let [eta] = challenges(&mut t, b"eta")?;
        // The table is small enough for dense weights.
        let mut dense = vec![Ef::ZERO; trace.main.len()];
        for term in weights(eq, eta, l) {
            (dense.par_chunks_mut(term.rows.len()))
                .zip(&term.cols)
                .for_each(|(out, &c)| {
                    for (w, &r) in out.iter_mut().zip(&term.rows) {
                        *w += c * r;
                    }
                });
        }
        let proof = committed
            .prove_direct_prefix(
                t.state(),
                &dense,
                Ef::from_base(first),
                horner(&main, eta),
                None,
            )
            .map_err(|_| RvmError::Whir)?;
        out.extend(proof.encode());
        Ok(out)
    }
}
#[cfg(feature = "prover")]
pub use prover::prove;
#[cfg(all(test, feature = "prover"))]
pub(crate) use prover::run;

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn schedules_are_valid() {
        for policy in [
            Policy::CORE_SHRINK_N19,
            Policy::SHRINK_N20,
            Policy::ADAPTER_N24,
        ]
        .into_iter()
        .chain((8..=18).map(Policy::insecure_test_only))
        {
            assert!(policy.schedule().is_ok_and(|p| p.validate().is_ok()));
        }
        assert!(Policy::insecure_test_only(19).schedule().is_err());
    }

    #[test]
    fn statement_lanes_are_reduced_modulo_p() {
        use starkryoshka_adapter_common::ZkVmId;
        use starkryoshka_transcript::poseidon2::encode;
        let words = [1, 2, 3, 4].map(Fp::from_u64);
        let canonical = PublicInputs {
            zkvm_id: ZkVmId::LeanVm,
            program_vkey: encode(words),
            public_values_hash: encode(words),
        };
        let out = public_words(canonical);
        assert_eq!(out[0], Fp::from_u64(ZkVmId::LeanVm as u64));
        assert_eq!(out[1..5], words);
        assert_eq!(out[5..], words);
        // A lane at or above `p` reduces: `p + 1` is one, all ones is
        // `2^64 - 1 - p = 2^32 - 2`.
        let mut high = canonical;
        high.program_vkey[..8].copy_from_slice(&(starkryoshka_field::MODULUS + 1).to_be_bytes());
        high.public_values_hash[24..].fill(0xff);
        let out = public_words(high);
        assert_eq!(out[1], Fp::ONE);
        assert_eq!(out[8], Fp::from_u64((1 << 32) - 2));
        assert_eq!(public_words(high)[2..8], public_words(canonical)[2..8]);
    }

    #[test]
    fn shifted_kernel_does_not_wrap() {
        let bits =
            |v: usize| core::array::from_fn::<_, 3, _>(|b| Ef::from_u64((v >> b & 1) as u64));
        for y in 0..8 {
            for x in 0..8 {
                let want = [x == y, x == y + 1].map(|b| Ef::from_u64(u64::from(b)));
                assert_eq!(kernels(&bits(y), &bits(x)), want);
            }
        }
    }
}
