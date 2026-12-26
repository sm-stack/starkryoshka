//! Proof system: two committed tables, one zerocheck, one WHIR opening.
//!
//! 0. Absorb the statement: the digest of [`Key::description`], the program
//!    digest and the nine public words, one element each.
//! 1. Commit `main`, which holds every multiplicity. Draw `beta`, `gamma`.
//! 2. Commit `aux`. Draw `alpha` and the zerocheck point.
//! 3. Run the zerocheck and send all openings at its point.
//! 4. Batch the openings with `eta` and open both tables together.

use starkryoshka_adapter_common::PublicInputs;
use starkryoshka_field::{Ef, Fp};
use starkryoshka_transcript::{
    TranscriptError,
    poseidon2::{Digest, StageATranscript, decode},
    protocol::Coins,
};
use starkryoshka_whir::{StageA, WhirParams, WhirVerifier, WrapMode};

use crate::{
    air::{Native, PUBLIC_WORDS, Relation, Row, TRANSCRIPT_TAG, evaluate, lift},
    layout::{
        COL_LOG, COLS, DEGREE, INV, Layout, MAX_ROW_LOG, NEXT_COLS, PAIRS, selectors_at_point,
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

type Result<T> = core::result::Result<T, RvmError>;

/// Trace height and commitment schedule.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Policy {
    row_log: usize,
    production: bool,
}

impl Policy {
    /// Core shrink machine, `2^13` rows.
    pub const CORE_SHRINK_N19: Self = Self {
        row_log: 13,
        production: true,
    };
    /// Shrink machine between the adapter and the core, `2^14` rows.
    pub const SHRINK_N20: Self = Self {
        row_log: 14,
        production: true,
    };
    /// Adapter machine, `2^18` rows.
    pub const ADAPTER_N24: Self = Self {
        row_log: 18,
        production: true,
    };
    /// A schedule with a handful of queries. It has no security.
    #[cfg(any(test, feature = "test-vectors"))]
    #[must_use]
    pub const fn insecure_test_only(row_log: usize) -> Self {
        Self {
            row_log,
            production: false,
        }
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
                (true, 13) => (10, &[5, 5], &[2, 1], &[23, 18], &[22, 20]),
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
            batch_size: 2,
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
        Ok(StageATranscript::description(&[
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
        ])?)
    }
}

/// Decode the public statement.
///
/// # Errors
/// Rejects noncanonical digests.
pub fn public_words(public: PublicInputs) -> Result<[Fp; PUBLIC_WORDS]> {
    let mut out = [Fp::from_u64(public.zkvm_id as u64); PUBLIC_WORDS];
    for (words, bytes) in out[1..]
        .as_chunks_mut::<4>()
        .0
        .iter_mut()
        .zip([public.program_vkey, public.public_values_hash])
    {
        *words = decode(&bytes).ok_or(RvmError::Statement)?;
    }
    Ok(out)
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

/// One zerocheck round. The message holds coefficients one to eight of the
/// round polynomial `p` without its equality factor. The constant term
/// follows from `(1 - rho) p(0) + rho p(1) = claim`.
fn zerocheck_round(
    t: &mut StageATranscript,
    round: usize,
    message: &[Ef; DEGREE],
    rho: Ef,
    claim: &mut Ef,
) -> Result<Ef> {
    let round = u32::try_from(round).map_err(|_| RvmError::Statement)?;
    t.absorb_fields(b"zerocheck", round, message)?;
    let r = t.challenge_field(b"zerocheck", round)?;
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

struct Reader<'a>(&'a [u8]);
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
    fn fields<const N: usize>(&mut self) -> Result<[Ef; N]> {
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
    let schedule = key.policy.schedule()?;
    let public = public_words(public)?;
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
        let message = input.fields()?;
        *x = zerocheck_round(&mut t, j, &message, *x, &mut claim)?;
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

/// The arithmetic of [`verify`] without its hashing, for an outer verifier
/// that receives every challenge and prover value as a public field element
/// and proves the transcript and the Merkle paths itself (Stage B).
pub mod native {
    use super::{
        AUX_OPENINGS, Ef, Fp, Key, MAIN_OPENINGS, Native, PUBLIC_WORDS, Result, RvmError,
        evaluate, lift, opened_row, relation, selectors_at_point,
    };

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

    /// The constraint polynomial at the zerocheck point and the openings.
    ///
    /// # Errors
    /// Rejects degenerate bus challenges and a point of the wrong length.
    pub fn air(
        key: &Key,
        public: &[Fp; PUBLIC_WORDS],
        bus: [Ef; 2],
        alpha: Ef,
        point: &[Ef],
        main: &[Ef; MAIN_OPENINGS],
        aux: &[Ef; AUX_OPENINGS],
    ) -> Result<Ef> {
        if point.len() != key.layout.row_log {
            return Err(RvmError::Statement);
        }
        let relation = relation(key, public, bus, alpha)?;
        let selectors = selectors_at_point(&mut Native, &key.layout, point);
        Ok(evaluate(
            &mut Native,
            &opened_row(main, aux),
            &selectors,
            &relation,
        ))
    }

    /// One zerocheck round: the next claim from the message, the row
    /// coordinate and the coin.
    #[must_use]
    pub fn zerocheck_step(claim: Ef, message: &[Ef], rho: Ef, r: Ef) -> Ef {
        claim - rho * message.iter().copied().sum::<Ef>() + r * super::horner(message, r)
    }

    /// The batched values that open `aux` and `main`.
    #[must_use]
    pub fn values(main: &[Ef; MAIN_OPENINGS], aux: &[Ef; AUX_OPENINGS], eta: Ef) -> (Ef, Ef) {
        (super::aux_value(aux, eta), super::horner(main, eta))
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
        AUX_OPENINGS, COLS, DEGREE, Digest, Ef, Fp, INV, Key, Layout, MAIN_OPENINGS, NEXT_COLS,
        Native, PAIRS, PublicInputs, Relation, Result, Row, RvmError, StageA, StageATranscript,
        aux_value, challenges, commit, evaluate, horner, opened_row, public_words, relation,
        selectors_at_point, start, zerocheck_round,
    };
    use crate::{
        layout::{sel, selectors_at_row, slot},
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

    /// Equality weights, least significant variable first.
    fn eq_table(point: &[Ef]) -> Vec<Ef> {
        let mut t = vec![Ef::ONE];
        for &x in point {
            let high: Vec<Ef> = t.iter().map(|&v| v * x).collect();
            for (low, &h) in t.iter_mut().zip(&high) {
                *low -= h;
            }
            t.extend(high);
        }
        t
    }

    /// Coefficients of the polynomial with values `v` at `0, 1, ...`.
    fn interpolate(v: &mut [Ef; DEGREE + 1]) -> Result<()> {
        for i in 1..=DEGREE {
            let inverse = Fp::from_u64(i as u64).inv().ok_or(RvmError::Statement)?;
            for j in (i..=DEGREE).rev() {
                v[j] = (v[j] - v[j - 1]) * inverse;
            }
        }
        for i in (0..DEGREE).rev() {
            for j in i..DEGREE {
                let high = v[j + 1];
                v[j] -= high * Fp::from_u64(i as u64);
            }
        }
        Ok(())
    }

    fn round_values(
        weights: &[Ef],
        relation: &Relation<Ef>,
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
                    *o = w * evaluate(&mut Native, &row, &s, relation);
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

    /// Run the zerocheck and append its messages. Returns its point and the
    /// claimed value there.
    fn zerocheck(
        t: &mut StageATranscript,
        out: &mut Vec<u8>,
        [main, aux]: [&[Fp]; 2],
        relation: &Relation<Ef>,
        rho: &[Ef],
        honest: bool,
    ) -> Result<(Vec<Ef>, Ef)> {
        let l = &relation.layout;
        let mut claim = Ef::ZERO;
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
                round_values(&eq, relation, base)
            } else {
                round_values(&eq, relation, |r| table[r])
            };
            if honest && (Ef::ONE - rho[j]) * values[0] + rho[j] * values[1] != claim {
                return Err(RvmError::Relation);
            }
            interpolate(&mut values)?;
            let message = core::array::from_fn(|k| values[k + 1]);
            for c in message {
                out.extend(c.to_be_bytes());
            }
            let r = zerocheck_round(t, j, &message, rho[j], &mut claim)?;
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
        let public = public_words(public)?;
        let l = &key.layout;
        if honest && (trace.layout, trace.program) != (key.layout, key.program)
            || trace.main.len() != COLS << l.row_log
        {
            return Err(RvmError::Statement);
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
            &relation,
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
