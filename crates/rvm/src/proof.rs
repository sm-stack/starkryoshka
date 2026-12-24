//! Proof system: two committed tables, one zerocheck, one WHIR opening.
//!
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
    air::{Relation, Row, evaluate},
    layout::{
        BlockLayout, COL_LOG, COLS, DEGREE, MAX_ROW_LOG, NEXT_COLS, SUM, selectors_at_point, small,
    },
};
use starkryoshka_circuit_dsl::stage_b::air::triple;

const VERSION: &[u8] = b"starkryoshka/rvm/v1";

/// Openings of one table: every column, then the leading columns of the
/// next row.
pub const OPENINGS: usize = COLS + NEXT_COLS;
/// Public words: identifier, program key and public value digest.
pub const PUBLIC_WORDS: usize = 9;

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
            u32,
            &'static [u8],
            &'static [u8],
            &'static [u8],
            &'static [u8],
        );
        let (log_inv_rate, folds, shrink, queries, work): Schedule =
            match (self.production, self.row_log) {
                (true, 13) => (11, &[4; 3], &[2, 2, 1], &[21, 17, 15], &[26; 3]),
                (true, 14) => (10, &[4; 3], &[2, 2, 1], &[23, 19, 16], &[26; 3]),
                (true, 18) => (
                    8,
                    &[4; 4],
                    &[2, 2, 2, 1],
                    &[32, 26, 22, 18],
                    &[22, 18, 16, 16],
                ),
                // Quaternary trees need an even height.
                (false, 8..=10) => (
                    2 + u32::from(self.row_log % 2 == 1),
                    &[4; 2],
                    &[2, 1],
                    &[4, 3],
                    &[4; 2],
                ),
                (false, 11..=14) => (
                    2 + u32::from(self.row_log % 2 == 1),
                    &[4; 3],
                    &[2, 2, 1],
                    &[4, 3, 2],
                    &[4; 3],
                ),
                (false, 15..=18) => (
                    2 + u32::from(self.row_log % 2 == 1),
                    &[4; 4],
                    &[2, 2, 2, 1],
                    &[4, 3, 2, 2],
                    &[4; 4],
                ),
                _ => return Err(RvmError::Statement),
            };
        Ok(WhirParams {
            log_degree: u32::try_from(self.row_log + COL_LOG).map_err(|_| RvmError::Statement)?,
            log_inv_rate,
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
    /// The transcript has no labels, so its initial state binds the script.
    pub(crate) fn transcript(self) -> Result<StageATranscript> {
        let p = self.schedule()?;
        let shape = [COLS, NEXT_COLS, DEGREE, PUBLIC_WORDS].map(|x| (x as u64).to_be_bytes());
        Ok(StageATranscript::new(StageATranscript::description(&[
            VERSION,
            &[u8::from(self.production), p.batch_size],
            shape.as_flattened(),
            &p.log_degree.to_be_bytes(),
            &p.log_inv_rate.to_be_bytes(),
            p.folding_factors,
            p.domain_shrink,
            p.num_queries,
            p.grinding_bits_queries,
            p.num_ood_samples,
        ])?))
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

/// Public block sizes in wire order.
fn sizes(l: &BlockLayout) -> [usize; 5] {
    [l.n_sys, l.n_fold, l.n_cpu, l.n_ram, l.n_instr]
}

fn start(
    policy: Policy,
    public: &[Fp],
    program: &Digest,
    layout: &BlockLayout,
) -> Result<StageATranscript> {
    let mut t = policy.transcript()?;
    t.absorb_base_fields(public);
    t.absorb_base_fields(program);
    t.absorb_base_fields(&sizes(layout).map(small));
    Ok(t)
}

/// Bind one root and the first value of its table.
fn commit(t: &mut StageATranscript, root: &Digest, first: Fp) {
    t.absorb_base_fields(&[root[0], root[1], root[2], root[3], first]);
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

fn opened_row(main: &[Ef; OPENINGS], aux: &[Ef; OPENINGS]) -> Row {
    Row {
        main: core::array::from_fn(|c| main[c]),
        aux: core::array::from_fn(|c| aux[c]),
        next: core::array::from_fn(|c| main[COLS + c]),
        sum_next: triple(&aux[COLS + SUM..]),
    }
}

struct Reader<'a>(&'a [u8]);
impl Reader<'_> {
    fn word<const N: usize>(&mut self) -> Result<[u8; N]> {
        let (head, tail) = self.0.split_first_chunk().ok_or(RvmError::Encoding)?;
        self.0 = tail;
        Ok(*head)
    }
    fn size(&mut self) -> Result<usize> {
        usize::try_from(u32::from_be_bytes(self.word()?)).map_err(|_| RvmError::Encoding)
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

/// Verify that `program` halts on `public`. Allocation free.
///
/// # Errors
/// Rejects an unsupported statement, a malformed proof or a false claim.
pub fn verify(policy: Policy, public: PublicInputs, program: Digest, proof: &[u8]) -> Result<()> {
    let schedule = policy.schedule()?;
    let public = public_words(public)?;
    let mut input = Reader(proof);
    let layout = BlockLayout {
        row_log: policy.row_log,
        n_sys: input.size()?,
        n_fold: input.size()?,
        n_cpu: input.size()?,
        n_ram: input.size()?,
        n_instr: input.size()?,
    };
    if !layout.is_valid() {
        return Err(RvmError::Statement);
    }
    let mut t = start(policy, &public, &program, &layout)?;
    let (main_root, main_first) = (input.digest()?, input.base()?);
    commit(&mut t, &main_root, main_first);
    let bus = challenges::<2>(&mut t, b"bus")?;
    let (aux_root, aux_first) = (input.digest()?, input.base()?);
    commit(&mut t, &aux_root, aux_first);
    let [alpha] = challenges(&mut t, b"alpha")?;
    let mut point = [Ef::ZERO; MAX_ROW_LOG];
    let point = &mut point[..policy.row_log];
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
    let relation = Relation::new(layout, program, &public, bus, alpha).ok_or(RvmError::Relation)?;
    let selectors = selectors_at_point(layout, point);
    if evaluate(&opened_row(&main, &aux), &selectors, &relation) != claim {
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
        horner(&aux, eta),
        horner(&main, eta),
        input.0,
        |coins, poly| Ok(functional(point, eta, coins) * poly[0]),
    )
    .map_err(|_| RvmError::Whir)
}

#[cfg(feature = "prover")]
mod prover {
    use super::{
        BlockLayout, COLS, DEGREE, Digest, Ef, Fp, NEXT_COLS, OPENINGS, Policy, PublicInputs,
        Relation, Result, Row, RvmError, StageA, challenges, commit, evaluate, horner, opened_row,
        public_words, sizes, start, zerocheck_round,
    };
    use crate::{
        layout::{Selectors, sel, selectors_at_row, slot},
        witness::{Trace, auxiliary, row},
    };
    use alloc::{vec, vec::Vec};
    use rayon::prelude::*;
    use starkryoshka_transcript::{poseidon2::encode, protocol::Coins};
    use starkryoshka_whir::Committed;

    /// Columns of the folded evaluation table.
    const WIDTH: usize = COLS + COLS + NEXT_COLS + 1 + sel::COUNT;

    fn flatten(row: &Row, s: &Selectors) -> [Ef; WIDTH] {
        let mut out = [Ef::ZERO; WIDTH];
        let (main, rest) = out.split_at_mut(COLS);
        let (aux, rest) = rest.split_at_mut(COLS);
        let (next, rest) = rest.split_at_mut(NEXT_COLS);
        main.copy_from_slice(&row.main);
        aux.copy_from_slice(&row.aux);
        next.copy_from_slice(&row.next);
        rest[0] = row.sum_next;
        rest[1..].copy_from_slice(s);
        out
    }
    fn split(v: &[Ef; WIDTH]) -> (Row, Selectors) {
        let at = 2 * COLS + NEXT_COLS;
        (
            Row {
                main: core::array::from_fn(|c| v[c]),
                aux: core::array::from_fn(|c| v[COLS + c]),
                next: core::array::from_fn(|c| v[2 * COLS + c]),
                sum_next: v[at],
            },
            core::array::from_fn(|c| v[at + 1 + c]),
        )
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
        relation: &Relation,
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
                    *o = w * evaluate(&row, &s, relation);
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

    fn openings(table: &[Fp], point: &[Ef], l: BlockLayout) -> [Ef; OPENINGS] {
        let eq = eq_table(point);
        let columns: Vec<Ef> = (0..OPENINGS)
            .into_par_iter()
            .map(|i| {
                let (col, skip) = if i < COLS { (i, 0) } else { (i - COLS, 1) };
                let at = slot(0, col, l.row_log);
                let values = &table[at + skip..at + l.rows()];
                values.iter().zip(&eq).map(|(&v, &e)| e * v).sum()
            })
            .collect();
        core::array::from_fn(|i| columns[i])
    }

    /// Dense coefficients of the batched opening functional.
    fn weights(point: &[Ef], eta: Ef, l: BlockLayout) -> Vec<Ef> {
        let eq = eq_table(point);
        let mut out = vec![Ef::ZERO; COLS << l.row_log];
        out.par_chunks_mut(l.rows()).enumerate().for_each(|(c, w)| {
            let now = eta.pow(c as u64);
            for (w, &e) in w.iter_mut().zip(&eq) {
                *w = now * e;
            }
            if c < NEXT_COLS {
                let next = eta.pow((COLS + c) as u64);
                for (w, &e) in w[1..].iter_mut().zip(&eq) {
                    *w += next * e;
                }
            }
        });
        out
    }

    /// Prove one execution.
    ///
    /// # Errors
    /// Rejects a trace that does not match the policy or violates a constraint.
    pub fn prove(policy: Policy, public: PublicInputs, trace: &Trace) -> Result<Vec<u8>> {
        run(policy, public, trace, trace.program, true)
    }

    /// The prover body. Tests disable `honest` to obtain proofs of false
    /// statements, and claim a program other than the one in the trace.
    pub(crate) fn run(
        policy: Policy,
        public: PublicInputs,
        trace: &Trace,
        program: Digest,
        honest: bool,
    ) -> Result<Vec<u8>> {
        let schedule = policy.schedule()?;
        let public = public_words(public)?;
        let l = trace.layout;
        if l.row_log != policy.row_log || !l.is_valid() || trace.main.len() != COLS << l.row_log {
            return Err(RvmError::Statement);
        }
        let mut out = Vec::new();
        for size in sizes(&l) {
            let size = u32::try_from(size).map_err(|_| RvmError::Statement)?;
            out.extend(size.to_be_bytes());
        }
        let mut send = |root: Digest, first: Fp| {
            out.extend(encode(root));
            out.extend(first.to_be_bytes());
        };
        let mut t = start(policy, &public, &program, &l)?;
        let staged =
            Committed::<StageA>::commit_setup(schedule, &trace.main).map_err(|_| RvmError::Whir)?;
        let main_first = trace.main[0];
        commit(&mut t, &staged.root(), main_first);
        send(staged.root(), main_first);
        let bus = challenges::<2>(&mut t, b"bus")?;
        // The auxiliary table does not depend on alpha.
        let partial =
            Relation::new(l, program, &public, bus, Ef::ZERO).ok_or(RvmError::Relation)?;
        let aux = auxiliary(trace, &partial).ok_or(RvmError::Relation)?;
        let aux_first = aux[0];
        let committed = staged.attach_witness(&aux).map_err(|_| RvmError::Whir)?;
        commit(&mut t, &committed.roots().0, aux_first);
        send(committed.roots().0, aux_first);
        let [alpha] = challenges(&mut t, b"alpha")?;
        let relation = Relation::new(l, program, &public, bus, alpha).ok_or(RvmError::Relation)?;
        let mut rho = vec![Ef::ZERO; l.row_log];
        for (i, x) in (0..).zip(&mut rho) {
            *x = t.challenge_field(b"rho", i)?;
        }

        let mut claim = Ef::ZERO;
        let mut point = Vec::with_capacity(l.row_log);
        let mut table: Vec<[Ef; WIDTH]> = Vec::new();
        for j in 0..l.row_log {
            let eq = eq_table(&rho[j + 1..]);
            let base = |r| {
                flatten(
                    &row(&trace.main, &aux, r, l.row_log),
                    &selectors_at_row(l, r),
                )
            };
            let mut values = if j == 0 {
                round_values(&eq, &relation, base)
            } else {
                round_values(&eq, &relation, |r| table[r])
            };
            if honest && (Ef::ONE - rho[j]) * values[0] + rho[j] * values[1] != claim {
                return Err(RvmError::Relation);
            }
            interpolate(&mut values)?;
            let message = core::array::from_fn(|k| values[k + 1]);
            for c in message {
                out.extend(c.to_be_bytes());
            }
            let r = zerocheck_round(&mut t, j, &message, rho[j], &mut claim)?;
            point.push(r);
            let fold =
                |a: [Ef; WIDTH], b: [Ef; WIDTH]| core::array::from_fn(|c| a[c] + r * (b[c] - a[c]));
            table = (0..eq.len())
                .into_par_iter()
                .map(|i| {
                    if j == 0 {
                        fold(base(2 * i), base(2 * i + 1))
                    } else {
                        fold(table[2 * i], table[2 * i + 1])
                    }
                })
                .collect();
        }
        let main = openings(&trace.main, &point, l);
        let opened = openings(&aux, &point, l);
        if honest {
            let selectors = super::selectors_at_point(l, &point);
            if evaluate(&opened_row(&main, &opened), &selectors, &relation) != claim {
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
                &weights(&point, eta, l),
                Ef::from_base(aux_first),
                Ef::from_base(main_first),
                horner(&opened, eta),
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
        for policy in [Policy::CORE_SHRINK_N19, Policy::ADAPTER_N24]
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
