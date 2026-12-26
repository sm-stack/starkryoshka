//! Stage A Goldilocks³ compressed algebraic Plonkish AIR-LogUp + `DirectEval` + WHIR wrapper
//! for upstream `leanVM` Case A traces (`ZkVmId::LeanVm = 3`).
//!
//! Commits the main lookup-query table (`32` base columns: `16` queries + `2` multiplicities,
//! zero selector columns) and the `LogUp` auxiliary table (`32` base columns: `9` pairwise
//! `Ef` inverses + `1` running-sum `Ef` column) using Goldilocks Poseidon2 4-ary WHIR
//! commitments, runs a degree-3 eq-factored Zerocheck with linear closed-form `DirectEval`
//! MLEs for `U16` and `TRIPLE5` (zero setup trees), and authenticates all `51` openings
//! (including shifted `next_sum`) with two direct WHIR proofs.
//!
//! # Not a `leanVM` verifier
//!
//! The constraints only range-check the query cells against the two
//! tables. The carry identities of the binary-field chip are evaluated by
//! the trace compiler at a fixed `tau`, never by this verifier. The
//! Poseidon2 permutations of the `leanVM` proof are not constrained, and no
//! cell is tied to the public inputs. An all-padding trace therefore proves
//! any statement (`tests/leanvm_vacuous.rs`). Treat an accepting proof as
//! evidence of nothing about a `leanVM` execution, and never wrap it in a
//! recursion layer.

use super::{PublicInputs, WhirParams, WrapMode, ZkVmId, mini::Error};
use starkryoshka_circuit_dsl::{
    decode,
    leanvm::air_logup::{
        LogUpRow, NUM_INV_COLS, QUERIES_PER_ROW, evaluate_logup_row, triple5_table_mle,
        u16_table_mle,
    },
};
use starkryoshka_field::{Ef, Fp};
use starkryoshka_transcript::{
    poseidon2::{self, Digest, StageATranscript},
    protocol::Coins,
};
use starkryoshka_whir::{StageA, WhirVerifier};

type Result<T> = core::result::Result<T, Error>;

/// Padded column count of each Stage A `leanVM` table (`2^5 = 32`).
pub const COLS: usize = 32;
/// Log2 of [`COLS`].
pub const COL_LOG: usize = 5;
/// Active base columns in the main table (`16` queries + `2` multiplicities, zero selectors).
pub const MAIN_COLS: usize = QUERIES_PER_ROW + 2;
/// Active base columns in the auxiliary table (`9` `Ef` invs + `1` `Ef` running sum = `30` `Fp`).
pub const AUX_COLS: usize = (NUM_INV_COLS + 1) * 3;
/// Starting column of the `Ef` running sum inside `aux_table` (`9 * 3 = 27`).
pub const SUM_COL_START: usize = NUM_INV_COLS * 3;
/// Total openings sent after Zerocheck (`18` main + `30` aux + `3` shifted `next_sum` = `51`).
pub const OPENINGS: usize = MAIN_COLS + AUX_COLS + 3;
/// Maximum degree of the Plonkish AIR-LogUp constraint polynomial in the row variable.
pub const DEGREE: usize = 3;
/// Maximum supported `row_log` for fixed-size `no_std` verifier buffers (`log_degree <= 24`).
pub const MAX_ROW_LOG: usize = 19;

const STAGE_A_LEANVM_VERSION: &[u8] = b"starkryoshka/stage-a/leanvm-air-logup/v1/goldilocks3";

/// Stage A `leanVM` policy selecting trace height and WHIR schedule.
#[derive(Clone, Copy, Debug)]
pub struct Policy {
    /// Log2 of the trace row count (`16..=18`).
    pub row_log: usize,
    /// Use fast low-work test schedule instead of production 128-bit JBR schedule.
    pub fast: bool,
}

impl Policy {
    /// Production 128-bit JBR policy for `row_log` (`16`, `17`, `18`, or `19`).
    #[must_use]
    pub const fn production(row_log: usize) -> Self {
        Self {
            row_log,
            fast: false,
        }
    }

    /// Test-only fast policy (low blowup, 8-bit grinding, small query counts) for `row_log` `16..=19`.
    #[must_use]
    pub const fn test_only(row_log: usize) -> Self {
        Self {
            row_log,
            fast: true,
        }
    }

    /// Select the 4-ary WHIR schedule matching `self.row_log` (`log_degree = row_log + 5`).
    ///
    /// Every level satisfies `(domain(i) - k(i)) % 2 == 0` for quaternary Poseidon2 Merkle trees
    /// and `log_degree - sum(k) <= 8`.
    ///
    /// # Errors
    /// Rejects unsupported `row_log` outside `16..=19`.
    pub fn schedule(self) -> Result<WhirParams<'static>> {
        if !(16..=MAX_ROW_LOG).contains(&self.row_log) {
            return Err(Error::Statement);
        }
        let log_degree = u32::try_from(self.row_log + COL_LOG).map_err(|_| Error::Statement)?;
        let make = |b0, folds, shrink, qs, ws, oods| WhirParams {
            log_degree,
            log_inv_rate: b0,
            folding_factors: folds,
            domain_shrink: shrink,
            num_queries: qs,
            grinding_bits_queries: ws,
            num_ood_samples: oods,
            batch_size: 1,
            constraint_degree: 3,
            hash_size_bits: 256,
            wrap_mode: WrapMode::NonZk,
            frontier_depth: 0,
            min_zk_blinding_dof: 0,
        };
        if self.fast {
            return Ok(match self.row_log {
                16 => make(2, &[5, 4, 5], &[1, 1, 1], &[4, 3, 2], &[8, 8, 8], &[1, 1]),
                17 => make(3, &[5, 4, 5], &[1, 1, 1], &[4, 3, 2], &[8, 8, 8], &[1, 1]),
                18 => make(2, &[5, 5, 5], &[2, 2, 1], &[4, 3, 2], &[8, 8, 8], &[1, 1]),
                _ => make(
                    2,
                    &[4, 4, 4, 4],
                    &[2, 2, 2, 1],
                    &[4, 3, 2, 2],
                    &[8, 8, 8, 8],
                    &[1, 1, 1],
                ),
            });
        }
        match self.row_log {
            // soundcalc leanvm_r16_n21: wrapper 129.39b, 3-way 128.66b
            16 => Ok(make(
                9,
                &[4, 5, 4],
                &[1, 1, 1],
                &[31, 22, 17],
                &[18, 16, 16],
                &[1, 1],
            )),
            // soundcalc leanvm_r17_n22: wrapper 129.32b, 3-way 128.62b
            17 => Ok(make(
                9,
                &[5, 4, 5],
                &[1, 1, 1],
                &[30, 22, 16],
                &[18, 16, 16],
                &[1, 1],
            )),
            // soundcalc leanvm_r18_n23: wrapper 129.44b, 3-way 128.69b
            18 => Ok(make(
                8,
                &[5, 5, 5],
                &[2, 2, 1],
                &[32, 24, 19],
                &[20, 18, 16],
                &[1, 1],
            )),
            // soundcalc leanvm_r19_n24: wrapper 129.43b, 3-way 128.69b
            19 => Ok(make(
                8,
                &[4, 4, 4, 4],
                &[2, 2, 2, 1],
                &[32, 26, 22, 18],
                &[22, 18, 16, 16],
                &[1, 1, 1],
            )),
            _ => Err(Error::Statement),
        }
    }

    fn capacity(self) -> Result<Digest> {
        let p = self.schedule()?;
        let row_log = u8::try_from(self.row_log).map_err(|_| Error::Statement)?;
        Ok(StageATranscript::description(&[
            STAGE_A_LEANVM_VERSION,
            &[ZkVmId::LeanVm as u8, u8::from(self.fast), row_log],
            &p.log_degree.to_be_bytes(),
            &p.log_inv_rate.to_be_bytes(),
            p.folding_factors,
            p.domain_shrink,
            p.num_queries,
            p.grinding_bits_queries,
        ])?)
    }
}

fn statement_words(public: PublicInputs) -> Result<[Fp; 8]> {
    if public.zkvm_id != ZkVmId::LeanVm {
        return Err(Error::Statement);
    }
    let key = decode(&public.program_vkey).ok_or(Error::Statement)?;
    let out = decode(&public.public_values_hash).ok_or(Error::Statement)?;
    let mut words = [Fp::ZERO; 8];
    words[..4].copy_from_slice(&key);
    words[4..].copy_from_slice(&out);
    Ok(words)
}

#[inline]
fn bit_eq(r: Ef, b: usize) -> Ef {
    if b == 1 { r } else { Ef::ONE - r }
}

/// Evaluate `sum_{y < 2^n} eq(a, y) * eq(b, y)`.
fn eq_inner(a: &[Ef], b: &[Ef]) -> Ef {
    let mut prod = Ef::ONE;
    for (&x, &y) in a.iter().zip(b) {
        prod *= (Ef::ONE - x) * (Ef::ONE - y) + x * y;
    }
    prod
}

/// Evaluate `sum_{y = 0}^{2^n - 2} eq(point, y) * eq(row_coins, y + 1)` via a 2-state carry DP.
fn shift1_inner(point: &[Ef], row_coins: &[Ef]) -> Ef {
    // Initial carry-in = 1 adds 1 to `y`; dropping `dp[1]` at the end omits overflow `y = N - 1`.
    let mut dp = [Ef::ZERO, Ef::ONE];
    for (&r, &c) in point.iter().zip(row_coins) {
        let mut next = [Ef::ZERO; 2];
        for (carry, &val) in dp.iter().enumerate() {
            for y in 0..2 {
                let s = y + carry;
                next[s >> 1] += val * bit_eq(r, y) * bit_eq(c, s & 1);
            }
        }
        dp = next;
    }
    dp[0]
}

/// Evaluate `eq(col, col_coins)` for all `COLS = 32` column coordinates.
fn eq_cols(col_coins: &[Ef]) -> [Ef; COLS] {
    let mut t = [Ef::ZERO; COLS];
    t[0] = Ef::ONE;
    let mut size = 1;
    for &x in col_coins {
        for i in 0..size {
            let e = t[i] * x;
            t[i + size] = e;
            t[i] -= e;
        }
        size *= 2;
    }
    t
}

/// Recombine three base-limb openings `(c0, c1, c2)` into `c0 + c1*u + c2*u^2`.
#[inline]
fn triple(c0: Ef, c1: Ef, c2: Ef) -> Ef {
    const U: Ef = Ef([Fp::ZERO, Fp::ONE, Fp::ZERO]);
    const U2: Ef = Ef([Fp::ZERO, Fp::ZERO, Fp::ONE]);
    c0 + c1 * U + c2 * U2
}

fn eval_air_at_openings(open: &[Ef; OPENINGS], point: &[Ef], gamma: Ef, alpha: Ef) -> Ef {
    let queries: [Ef; QUERIES_PER_ROW] = core::array::from_fn(|i| open[i]);
    let table_mults = [open[QUERIES_PER_ROW], open[QUERIES_PER_ROW + 1]];
    let invs: [Ef; NUM_INV_COLS] = core::array::from_fn(|k| {
        let base = MAIN_COLS + 3 * k;
        triple(open[base], open[base + 1], open[base + 2])
    });
    let sum = triple(
        open[MAIN_COLS + SUM_COL_START],
        open[MAIN_COLS + SUM_COL_START + 1],
        open[MAIN_COLS + SUM_COL_START + 2],
    );
    let next_sum = triple(
        open[MAIN_COLS + AUX_COLS],
        open[MAIN_COLS + AUX_COLS + 1],
        open[MAIN_COLS + AUX_COLS + 2],
    );
    let table_vals = [u16_table_mle(point), triple5_table_mle(point)];

    let mut is_first = Ef::ONE;
    let mut is_last = Ef::ONE;
    for &z in point {
        is_first *= Ef::ONE - z;
        is_last *= z;
    }

    let row = LogUpRow {
        queries,
        table_vals,
        table_mults,
        invs,
        sum,
        next_sum,
    };
    evaluate_logup_row(&row, gamma, is_first, is_last, alpha)
}

/// Verify a Stage A `leanVM` Case A Plonkish AIR-LogUp + `DirectEval` + WHIR proof
/// with zero heap allocation (`#![no_std]` compatible).
///
/// Wire format:
/// `root_main (32 B) || root_aux (32 B) || first_main (8 B) || first_aux (8 B) ||
///  zerocheck_msgs (row_log * 3 * 24 B) || openings (39 * 24 B) ||
///  len_pcs_main (u32 BE) || pcs_main || pcs_aux`
///
/// # Errors
/// Rejects wrong adapter IDs, noncanonical fields/digests, failed AIR-LogUp Zerocheck,
/// and invalid WHIR proofs.
#[allow(clippy::too_many_lines)]
pub fn verify(policy: Policy, public: PublicInputs, proof: &[u8]) -> Result<()> {
    let schedule = policy.schedule()?;
    let words = statement_words(public)?;
    let row_log = policy.row_log;

    let (root_main_bytes, rest) = proof.split_first_chunk::<32>().ok_or(Error::Encoding)?;
    let (root_aux_bytes, rest) = rest.split_first_chunk::<32>().ok_or(Error::Encoding)?;
    let (first_main_bytes, rest) = rest.split_first_chunk::<8>().ok_or(Error::Encoding)?;
    let (first_aux_bytes, rest) = rest.split_first_chunk::<8>().ok_or(Error::Encoding)?;
    let root_main = poseidon2::decode(root_main_bytes).ok_or(Error::Encoding)?;
    let root_aux = poseidon2::decode(root_aux_bytes).ok_or(Error::Encoding)?;
    let first_main = Fp::from_be_bytes(first_main_bytes).ok_or(Error::Encoding)?;
    let first_aux = Fp::from_be_bytes(first_aux_bytes).ok_or(Error::Encoding)?;

    let zero_bytes = (row_log * DEGREE + OPENINGS) * 24;
    let (zero, rest) = rest.split_at_checked(zero_bytes).ok_or(Error::Encoding)?;
    let (len_bytes, rest) = rest.split_first_chunk::<4>().ok_or(Error::Encoding)?;
    let main_pcs_len =
        usize::try_from(u32::from_be_bytes(*len_bytes)).map_err(|_| Error::Encoding)?;
    let (pcs_main, pcs_aux) = rest.split_at_checked(main_pcs_len).ok_or(Error::Encoding)?;

    let mut t = StageATranscript::new(policy.capacity()?);
    t.absorb_base_fields(&words);
    t.absorb_digest(b"main", 0, &root_main)?;
    t.absorb_base_fields(&[first_main]);
    let gamma = t.challenge_field(b"gamma", 0)?;
    t.absorb_digest(b"aux", 0, &root_aux)?;
    t.absorb_base_fields(&[first_aux]);
    let alpha = t.challenge_field(b"alpha", 0)?;

    let mut rho = [Ef::ZERO; MAX_ROW_LOG];
    for (j, r) in rho.iter_mut().enumerate().take(row_log) {
        let round = u32::try_from(j).map_err(|_| Error::Statement)?;
        *r = t.challenge_field(b"rho", round)?;
    }

    let mut fields = zero
        .as_chunks::<24>()
        .0
        .iter()
        .map(|w| Ef::from_be_bytes(w).ok_or(Error::Encoding));
    let mut claim = Ef::ZERO;
    let mut point = [Ef::ZERO; MAX_ROW_LOG];
    for j in 0..row_log {
        let mut msg = [Ef::ZERO; DEGREE];
        for m in &mut msg {
            *m = fields.next().ok_or(Error::Encoding)??;
        }
        let round = u32::try_from(j).map_err(|_| Error::Statement)?;
        t.absorb_fields(b"round", round, &msg)?;
        let r = t.challenge_field(b"coin", round)?;
        let mut power = Ef::ONE;
        for &c in &msg {
            power *= r;
            claim += c * (power - rho[j]);
        }
        point[j] = r;
    }

    let mut open = [Ef::ZERO; OPENINGS];
    for slot in &mut open {
        *slot = fields.next().ok_or(Error::Encoding)??;
    }
    if fields.next().is_some() {
        return Err(Error::Encoding);
    }

    let air_val = eval_air_at_openings(&open, &point[..row_log], gamma, alpha);
    if air_val != claim {
        return Err(Error::Statement);
    }

    t.absorb_fields(b"openings", 0, &open)?;
    let delta = t.challenge_field(b"delta", 0)?;
    let ctx_main = t.state();

    let mut main_val = Ef::ZERO;
    let mut power = Ef::ONE;
    for &x in &open[..MAIN_COLS] {
        main_val += power * x;
        power *= delta;
    }

    t.absorb_field(b"main-val", 0, main_val)?;
    let ctx_aux = t.state();

    let mut aux_val = Ef::ZERO;
    power = Ef::ONE;
    for &x in &open[MAIN_COLS..] {
        aux_val += power * x;
        power *= delta;
    }

    let pt = &point[..row_log];
    WhirVerifier::<StageA>::verify_direct_prefix(
        schedule,
        ctx_main,
        root_main,
        Ef::from_base(first_main),
        main_val,
        pcs_main,
        None,
        |coins, poly| {
            let (row_coins, col_coins) = coins.split_at(row_log);
            let k0 = eq_inner(pt, row_coins);
            let ec = eq_cols(col_coins);
            let mut acc = Ef::ZERO;
            let mut p = Ef::ONE;
            for &c in &ec[..MAIN_COLS] {
                acc += p * c;
                p *= delta;
            }
            Ok(poly[0] * k0 * acc)
        },
    )?;

    WhirVerifier::<StageA>::verify_direct_prefix(
        schedule,
        ctx_aux,
        root_aux,
        Ef::from_base(first_aux),
        aux_val,
        pcs_aux,
        None,
        |coins, poly| {
            let (row_coins, col_coins) = coins.split_at(row_log);
            let k0 = eq_inner(pt, row_coins);
            let k1 = shift1_inner(pt, row_coins);
            let ec = eq_cols(col_coins);
            let mut acc0 = Ef::ZERO;
            let mut p = Ef::ONE;
            for &c in &ec[..AUX_COLS] {
                acc0 += p * c;
                p *= delta;
            }
            let mut acc1 = Ef::ZERO;
            for &c in &ec[SUM_COL_START..SUM_COL_START + 3] {
                acc1 += p * c;
                p *= delta;
            }
            Ok(poly[0] * (k0 * acc0 + k1 * acc1))
        },
    )?;

    Ok(())
}

#[cfg(feature = "prover")]
mod prover_impl {
    use super::{
        AUX_COLS, COLS, DEGREE, Ef, Error, Fp, MAIN_COLS, OPENINGS, Policy, PublicInputs, Result,
        SUM_COL_START, StageA, StageATranscript, eval_air_at_openings, statement_words,
    };
    use rayon::prelude::*;
    use starkryoshka_circuit_dsl::{
        leanvm::{
            air_logup::{
                LogUpRow, NUM_INV_COLS, QUERIES_PER_ROW, TABLE_ROWS, evaluate_logup_row,
                prover::{build_aux, count_multiplicities},
                triple5_table_entry, u16_table_entry,
            },
            binary_chip::prover::CompiledLeanVmTrace,
        },
        stage_b::eq_table,
    };
    use starkryoshka_transcript::{poseidon2, protocol::Coins};
    use starkryoshka_whir::Committed;

    /// Column-major table slot index `row + (col << row_log)`.
    #[inline]
    const fn slot(row: usize, col: usize, row_log: usize) -> usize {
        row + (col << row_log)
    }

    // Newton-to-monomial interpolation on nodes `0..=DEGREE`.
    fn interpolate(v: &mut [Ef; DEGREE + 1]) -> Result<()> {
        for i in 1..=DEGREE {
            let inverse = Fp::from_u64(i as u64).inv().ok_or(Error::Statement)?;
            for j in (i..=DEGREE).rev() {
                v[j] = (v[j] - v[j - 1]) * inverse;
            }
        }
        for i in (0..DEGREE).rev() {
            let node = Fp::from_u64(i as u64);
            for j in i..DEGREE {
                let high = v[j + 1];
                v[j] -= high * node;
            }
        }
        Ok(())
    }

    const ZC_COLS: usize = MAIN_COLS + NUM_INV_COLS + 4;

    /// Prove a Stage A `leanVM` Case A compressed algebraic Plonkish AIR-LogUp + WHIR statement.
    ///
    /// # Errors
    /// Rejects mismatched `row_log`, unsatisfied lookup traces, noncanonical public inputs,
    /// or WHIR proving failures.
    #[allow(clippy::too_many_lines)]
    pub fn prove(
        policy: Policy,
        public: PublicInputs,
        compiled: &CompiledLeanVmTrace,
    ) -> Result<Vec<u8>> {
        let schedule = policy.schedule()?;
        let words = statement_words(public)?;
        let row_log = policy.row_log;
        let n = 1usize << row_log;
        if compiled.stats.row_log != row_log || compiled.stats.total_rows != n {
            return Err(Error::Statement);
        }

        let (mult_u16, mult_triple5) =
            count_multiplicities(&compiled.query_rows).ok_or(Error::Statement)?;

        // 1. Pack & commit main_table (32 * N base field elements, column-major).
        let mut main_table = vec![Fp::ZERO; COLS * n];
        for (row, qr) in compiled.query_rows.iter().enumerate() {
            for c in 0..QUERIES_PER_ROW {
                main_table[slot(row, c, row_log)] = qr.queries[c];
            }
            main_table[slot(row, QUERIES_PER_ROW, row_log)] = mult_u16[row];
            main_table[slot(row, QUERIES_PER_ROW + 1, row_log)] = mult_triple5[row];
        }
        let first_main = main_table[0];
        let oracle_main = Committed::<StageA>::new(schedule, &main_table, None)?;
        let root_main = oracle_main.roots().0;

        let mut t = StageATranscript::new(policy.capacity()?);
        t.absorb_base_fields(&words);
        t.absorb_digest(b"main", 0, &root_main)?;
        t.absorb_base_fields(&[first_main]);
        let gamma = t.challenge_field(b"gamma", 0)?;

        // 2. Build LogUp aux columns and commit aux_table (32 * N base elements).
        let aux = build_aux(&compiled.query_rows, gamma).ok_or(Error::Statement)?;
        let mut aux_table = vec![Fp::ZERO; COLS * n];
        for row in 0..n {
            for k in 0..NUM_INV_COLS {
                let limbs = aux.invs[row][k].0;
                aux_table[slot(row, 3 * k, row_log)] = limbs[0];
                aux_table[slot(row, 3 * k + 1, row_log)] = limbs[1];
                aux_table[slot(row, 3 * k + 2, row_log)] = limbs[2];
            }
            let sum_limbs = aux.sums[row].0;
            aux_table[slot(row, SUM_COL_START, row_log)] = sum_limbs[0];
            aux_table[slot(row, SUM_COL_START + 1, row_log)] = sum_limbs[1];
            aux_table[slot(row, SUM_COL_START + 2, row_log)] = sum_limbs[2];
        }
        let first_aux = aux_table[0];
        let oracle_aux = Committed::<StageA>::new(schedule, &aux_table, None)?;
        let root_aux = oracle_aux.roots().0;

        t.absorb_digest(b"aux", 0, &root_aux)?;
        t.absorb_base_fields(&[first_aux]);
        let alpha = t.challenge_field(b"alpha", 0)?;

        let mut rho = Vec::with_capacity(row_log);
        for j in 0..row_log {
            let round = u32::try_from(j).map_err(|_| Error::Statement)?;
            rho.push(t.challenge_field(b"rho", round)?);
        }

        // 3. Eq-factored degree-3 Zerocheck over 31 Ef columns (18 main + 9 inv + sum + next_sum + 2 tables).
        let mut cols: Vec<Vec<Ef>> = Vec::with_capacity(ZC_COLS);
        for c in 0..MAIN_COLS {
            cols.push(
                main_table[c * n..(c + 1) * n]
                    .iter()
                    .copied()
                    .map(Ef::from_base)
                    .collect(),
            );
        }
        for k in 0..NUM_INV_COLS {
            cols.push(aux.invs.iter().map(|r| r[k]).collect());
        }
        cols.push(aux.sums.clone());
        let mut next_sums = Vec::with_capacity(n);
        next_sums.extend_from_slice(&aux.sums[1..]);
        next_sums.push(Ef::ZERO);
        cols.push(next_sums);
        cols.push(
            (0..n)
                .map(|r| {
                    Ef::from_base(if r < TABLE_ROWS {
                        u16_table_entry(r)
                    } else {
                        Fp::ZERO
                    })
                })
                .collect(),
        );
        cols.push(
            (0..n)
                .map(|r| {
                    Ef::from_base(if r < TABLE_ROWS {
                        triple5_table_entry(r)
                    } else {
                        Fp::ZERO
                    })
                })
                .collect(),
        );

        let mut claim = Ef::ZERO;
        let mut messages = Vec::with_capacity(row_log);
        let mut point = Vec::with_capacity(row_log);
        let mut first_scale = Ef::ONE;
        let mut last_scale = Ef::ONE;

        for j in 0..row_log {
            let half = cols[0].len() / 2;
            let weights = eq_table(&rho[j + 1..]);
            let values = (0..half)
                .into_par_iter()
                .with_min_len(64)
                .map(|i| {
                    let mut out = [Ef::ZERO; DEGREE + 1];
                    let mut cell = [Ef::ZERO; ZC_COLS];
                    for (xi, o) in out.iter_mut().enumerate() {
                        let x = Ef::from_u64(xi as u64);
                        for (dst, col) in cell.iter_mut().zip(&cols) {
                            *dst = col[2 * i] + x * (col[2 * i + 1] - col[2 * i]);
                        }
                        let is_first = if i == 0 {
                            first_scale * (Ef::ONE - x)
                        } else {
                            Ef::ZERO
                        };
                        let is_last = if i + 1 == half {
                            last_scale * x
                        } else {
                            Ef::ZERO
                        };
                        let row = LogUpRow {
                            queries: core::array::from_fn(|k| cell[k]),
                            table_vals: [
                                cell[MAIN_COLS + NUM_INV_COLS + 2],
                                cell[MAIN_COLS + NUM_INV_COLS + 3],
                            ],
                            table_mults: [cell[QUERIES_PER_ROW], cell[QUERIES_PER_ROW + 1]],
                            invs: core::array::from_fn(|k| cell[MAIN_COLS + k]),
                            sum: cell[MAIN_COLS + NUM_INV_COLS],
                            next_sum: cell[MAIN_COLS + NUM_INV_COLS + 1],
                        };
                        *o = weights[i] * evaluate_logup_row(&row, gamma, is_first, is_last, alpha);
                    }
                    out
                })
                .reduce(
                    || [Ef::ZERO; DEGREE + 1],
                    |mut a, b| {
                        for (x, y) in a.iter_mut().zip(b) {
                            *x += y;
                        }
                        a
                    },
                );

            if (Ef::ONE - rho[j]) * values[0] + rho[j] * values[1] != claim {
                return Err(Error::Statement);
            }
            let mut coeffs = values;
            interpolate(&mut coeffs)?;
            let msg: [Ef; DEGREE] = core::array::from_fn(|k| coeffs[k + 1]);
            let round = u32::try_from(j).map_err(|_| Error::Statement)?;
            t.absorb_fields(b"round", round, &msg)?;
            let r = t.challenge_field(b"coin", round)?;
            claim = coeffs.iter().rev().fold(Ef::ZERO, |acc, &c| acc * r + c);
            messages.push(msg);
            point.push(r);
            first_scale *= Ef::ONE - r;
            last_scale *= r;

            cols.par_iter_mut().for_each(|col| {
                for i in 0..half {
                    col[i] = col[2 * i] + r * (col[2 * i + 1] - col[2 * i]);
                }
                col.truncate(half);
            });
        }

        // 4. Compute exact 51 base-limb openings at `point` using `eq_table(&point)`.
        let eq = eq_table(&point);
        let mut open = [Ef::ZERO; OPENINGS];
        for c in 0..MAIN_COLS {
            open[c] = cols[c][0];
        }
        let aux_open: Vec<Ef> = (0..AUX_COLS)
            .into_par_iter()
            .map(|c| {
                let slice = &aux_table[c * n..(c + 1) * n];
                slice
                    .iter()
                    .zip(&eq)
                    .fold(Ef::ZERO, |acc, (&v, &w)| acc + w * v)
            })
            .collect();
        open[MAIN_COLS..MAIN_COLS + AUX_COLS].copy_from_slice(&aux_open);
        for j in 0..3 {
            let slice = &aux_table[(SUM_COL_START + j) * n..(SUM_COL_START + j + 1) * n];
            open[MAIN_COLS + AUX_COLS + j] = slice[1..]
                .iter()
                .zip(&eq[..n - 1])
                .fold(Ef::ZERO, |acc, (&v, &w)| acc + w * v);
        }

        if eval_air_at_openings(&open, &point, gamma, alpha) != claim {
            return Err(Error::Statement);
        }

        // 5. Batch openings and generate the two direct 4-ary WHIR proofs.
        t.absorb_fields(b"openings", 0, &open)?;
        let delta = t.challenge_field(b"delta", 0)?;
        let ctx_main = t.state();

        let mut weights_main = vec![Ef::ZERO; COLS * n];
        let mut main_val = Ef::ZERO;
        let mut power = Ef::ONE;
        for (c, &x) in open[..MAIN_COLS].iter().enumerate() {
            let base = c * n;
            for (dst, &w) in weights_main[base..base + n].iter_mut().zip(&eq) {
                *dst += power * w;
            }
            main_val += power * x;
            power *= delta;
        }

        t.absorb_field(b"main-val", 0, main_val)?;
        let ctx_aux = t.state();

        let mut weights_aux = vec![Ef::ZERO; COLS * n];
        let mut aux_val = Ef::ZERO;
        power = Ef::ONE;
        for (c, &x) in open[MAIN_COLS..MAIN_COLS + AUX_COLS].iter().enumerate() {
            let base = c * n;
            for (dst, &w) in weights_aux[base..base + n].iter_mut().zip(&eq) {
                *dst += power * w;
            }
            aux_val += power * x;
            power *= delta;
        }
        for (j, &x) in open[MAIN_COLS + AUX_COLS..].iter().enumerate() {
            let base = (SUM_COL_START + j) * n;
            for (dst, &w) in weights_aux[base + 1..base + n].iter_mut().zip(&eq[..n - 1]) {
                *dst += power * w;
            }
            aux_val += power * x;
            power *= delta;
        }

        let pcs_main = oracle_main
            .prove_direct_prefix(
                ctx_main,
                &weights_main,
                Ef::from_base(first_main),
                main_val,
                None,
            )?
            .encode();
        let pcs_aux = oracle_aux
            .prove_direct_prefix(
                ctx_aux,
                &weights_aux,
                Ef::from_base(first_aux),
                aux_val,
                None,
            )?
            .encode();

        let main_len = u32::try_from(pcs_main.len()).map_err(|_| Error::Encoding)?;
        let mut out = Vec::with_capacity(
            32 + 32
                + 8
                + 8
                + (row_log * DEGREE + OPENINGS) * 24
                + 4
                + pcs_main.len()
                + pcs_aux.len(),
        );
        out.extend_from_slice(&poseidon2::encode(root_main));
        out.extend_from_slice(&poseidon2::encode(root_aux));
        out.extend_from_slice(&first_main.to_be_bytes());
        out.extend_from_slice(&first_aux.to_be_bytes());
        for m in &messages {
            for x in m {
                out.extend_from_slice(&x.to_be_bytes());
            }
        }
        for x in &open {
            out.extend_from_slice(&x.to_be_bytes());
        }
        out.extend_from_slice(&main_len.to_be_bytes());
        out.extend_from_slice(&pcs_main);
        out.extend_from_slice(&pcs_aux);
        Ok(out)
    }
}

#[cfg(feature = "prover")]
pub use prover_impl::prove;

/// Measure exact Goldilocks Poseidon2 permutation counts during Stage A `leanVM` verification
/// (for Stage B-v2 trace sizing).
///
/// # Errors
/// Returns the same errors as [`verify`].
#[cfg(feature = "metrics")]
pub fn verify_with_stats(
    policy: Policy,
    public: PublicInputs,
    proof: &[u8],
) -> Result<super::stage_a::StageAStats> {
    use starkryoshka_merkle::quaternary;
    let snapshot = || {
        [
            poseidon2::permutations(),
            quaternary::leaves(),
            quaternary::parents(),
        ]
    };
    let start = snapshot();
    verify(policy, public, proof)?;
    let end = snapshot();
    let [all, leaves, parents] = core::array::from_fn(|i| end[i].wrapping_sub(start[i]));
    Ok(super::stage_a::StageAStats {
        transcript: all - leaves - parents,
        leaves,
        parents,
    })
}
