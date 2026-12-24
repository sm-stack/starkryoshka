//! Compressed Plonkish AIR-LogUp over Goldilocks³ (`Ef = Fp[u]/(u^3 - u - 1)`) for
//! algebraic `GF(2^64)` / `GF(2^192)` verification.
//!
//! Checks **`Q = 16` lookup queries per row** (zero selector columns — unused padding slots
//! query `(TAG_U16, 0)`, row `0` of Table 0) against two deterministic `65,536`-row tables:
//! - Table 0 (`U16`): `0..65_536`, 16-bit binary polynomial limbs (`4` limbs per `K = GF(2^64)`),
//! - Table 1 (`TRIPLE5`): `0..32_768`, packed triples of 5-bit carry coefficients `(h0, h1, h2)`
//!   for the algebraic polynomial identity `P(a; tau) * P(b; tau) = P(r_lo; tau) + tau^64 P(r_hi; tau) + 2 H(tau)`.
//!
//! Layout fits inside the exact `COLS = 32` (`COL_LOG = 5`) WHIR tables:
//! - `main_table`: `16` query columns + `2` multiplicity columns = `18` active `Fp` columns.
//! - `aux_table`: `9` pairwise-batched `Ef` inverse columns (`27` `Fp`) + `1` `Ef` running sum (`3` `Fp`) = `30` `Fp` columns.
//! - Maximum constraint degree = **3**, with strictly linear/quadratic closed-form `DirectEval`
//!   table MLEs (zero setup trees!).

use starkryoshka_field::{Ef, Fp};

/// Number of lookup queries emitted per execution row (no selector columns required).
pub const QUERIES_PER_ROW: usize = 16;
/// Number of pairwise-batched `LogUp` inverse `Ef` columns (`8` query pairs + `1` table pair).
pub const NUM_INV_COLS: usize = 9;
/// Exact size of the `U16` table (`2^16 = 65_536`).
pub const TABLE_ROWS: usize = 1 << 16;
/// Active entries of the `TRIPLE5` table (`2^15 = 32_768`; rows `32_768..65_536` are zero).
pub const TRIPLE5_ROWS: usize = 1 << 15;

/// Domain tag for `U16` limb lookups (bits `16..`).
pub const TAG_U16: u64 = 1;
/// Domain tag for `TRIPLE5` packed 5-bit carry triple lookups (bits `16..`).
pub const TAG_TRIPLE5: u64 = 2;

/// Pack a 16-bit limb `x` into a `U16` lookup entry (`(TAG_U16 << 16) | x`).
#[must_use]
pub const fn pack_u16(x: u16) -> Fp {
    Fp::from_u64((TAG_U16 << 16) | (x as u64))
}

/// Pack three 5-bit carry coefficients `(h0, h1, h2) in [0..32)^3` into a `TRIPLE5` lookup entry.
#[must_use]
pub const fn pack_triple5(h0: u8, h1: u8, h2: u8) -> Fp {
    let idx = ((h0 & 31) as u64) | (((h1 & 31) as u64) << 5) | (((h2 & 31) as u64) << 10);
    Fp::from_u64((TAG_TRIPLE5 << 16) | idx)
}

/// Deterministic `U16` table value at `row < 65_536`.
#[must_use]
#[allow(clippy::cast_possible_truncation)]
pub const fn u16_table_entry(row: usize) -> Fp {
    pack_u16(row as u16)
}

/// Deterministic `TRIPLE5` table value at `row < 32_768`, and `0` for `row >= 32_768`.
#[must_use]
pub const fn triple5_table_entry(row: usize) -> Fp {
    if row < TRIPLE5_ROWS {
        Fp::from_u64((TAG_TRIPLE5 << 16) | (row as u64))
    } else {
        Fp::ZERO
    }
}

/// Indicator that `row < 65_536`: `prod_{j >= 16} (1 - z_j)`.
#[must_use]
fn table_region_indicator(point: &[Ef]) -> Ef {
    let mut ind = Ef::ONE;
    for &z in point.iter().skip(16) {
        ind *= Ef::ONE - z;
    }
    ind
}

/// Exact closed-form `DirectEval` multilinear extension of `u16_table_entry(row)` at `point`
/// (`point.len() >= 16`): `prod_{j>=16}(1 - z_j) * ((TAG_U16 << 16) + sum_{i=0..15} 2^i z_i)`.
#[must_use]
pub fn u16_table_mle(point: &[Ef]) -> Ef {
    let mut val = Ef::from_u64(TAG_U16 << 16);
    for (i, &z) in point.iter().enumerate().take(16) {
        val += Ef::from_u64(1u64 << i) * z;
    }
    table_region_indicator(point) * val
}

/// Exact closed-form `DirectEval` multilinear extension of `triple5_table_entry(row)` at `point`
/// (`point.len() >= 16`): `prod_{j>=15}(1 - z_j) * ((TAG_TRIPLE5 << 16) + sum_{i=0..14} 2^i z_i)`.
#[must_use]
pub fn triple5_table_mle(point: &[Ef]) -> Ef {
    let mut val = Ef::from_u64(TAG_TRIPLE5 << 16);
    for (i, &z) in point.iter().enumerate().take(15) {
        val += Ef::from_u64(1u64 << i) * z;
    }
    table_region_indicator(point) * (Ef::ONE - point[15]) * val
}

/// One row's compressed Plonkish AIR-LogUp columns (evaluated in `Ef` during Zerocheck).
#[derive(Clone, Copy, Debug)]
pub struct LogUpRow {
    /// Sixteen packed lookup query values (unused slots carry `pack_u16(0)`).
    pub queries: [Ef; QUERIES_PER_ROW],
    /// Table values `(T_u16, T_triple5)` at this row.
    pub table_vals: [Ef; 2],
    /// Committed multiplicities `(m_u16, m_triple5)` at this row.
    pub table_mults: [Ef; 2],
    /// Nine pairwise-batched `LogUp` inverses (`inv[0..8]` queries, `inv[8]` tables).
    pub invs: [Ef; NUM_INV_COLS],
    /// Running `LogUp` sum `S(row)`.
    pub sum: Ef,
    /// Next row's running `LogUp` sum `S(row + 1)` (ignored on the last row).
    pub next_sum: Ef,
}

/// Evaluate all compressed Plonkish AIR-LogUp constraints on one row, batched by `alpha`.
///
/// Constraints (**12 total**, maximum degree **3**):
/// - `8` query-pair inverse identities: `inv_k * da * db - (da + db) = 0`
/// - `1` table-pair inverse identity: `inv_8 * dt0 * dt1 - m_0 * dt1 - m_1 * dt0 = 0`
/// - `1` running-sum transition: `(1 - is_last) * (S(row+1) - S(row) - delta) = 0`
/// - `2` boundary checks: `is_first * S(row) = 0` and `is_last * (S(row) + delta) = 0`
#[must_use]
pub fn evaluate_logup_row(row: &LogUpRow, gamma: Ef, is_first: Ef, is_last: Ef, alpha: Ef) -> Ef {
    let mut acc = Ef::ZERO;
    let mut push = |c: Ef| {
        acc = acc * alpha + c;
    };

    for k in 0..8 {
        let da = gamma - row.queries[2 * k];
        let db = gamma - row.queries[2 * k + 1];
        push(row.invs[k] * da * db - da - db);
    }

    let dt0 = gamma - row.table_vals[0];
    let dt1 = gamma - row.table_vals[1];
    push(row.invs[8] * dt0 * dt1 - row.table_mults[0] * dt1 - row.table_mults[1] * dt0);

    let mut delta = -row.invs[8];
    for k in 0..8 {
        delta += row.invs[k];
    }
    let not_last = Ef::ONE - is_last;
    push(not_last * (row.next_sum - row.sum - delta));
    push(is_first * row.sum);
    push(is_last * (row.sum + delta));
    acc
}

/// Witness table for compressed Plonkish AIR-LogUp (prover side).
#[cfg(feature = "prover")]
pub mod prover {
    use super::{
        NUM_INV_COLS, QUERIES_PER_ROW, TABLE_ROWS, TAG_TRIPLE5, TAG_U16, TRIPLE5_ROWS, pack_u16,
        triple5_table_entry, u16_table_entry,
    };
    use starkryoshka_field::{Ef, Fp};

    /// Main-trace lookup query row (committed before `gamma` is drawn).
    #[derive(Clone, Copy, Debug)]
    pub struct QueryRow {
        /// Sixteen packed lookup queries (padding slots default to `pack_u16(0)`).
        pub queries: [Fp; QUERIES_PER_ROW],
    }

    impl Default for QueryRow {
        fn default() -> Self {
            Self {
                queries: [pack_u16(0); QUERIES_PER_ROW],
            }
        }
    }

    /// Auxiliary `LogUp` witness columns (computed after `gamma` is drawn).
    #[derive(Clone, Debug)]
    pub struct LogUpAux {
        /// Multiplicity of each `U16` entry (`len == n_rows`, zero past `TABLE_ROWS`).
        pub mult_u16: Vec<Fp>,
        /// Multiplicity of each `TRIPLE5` entry (`len == n_rows`, zero past `TRIPLE5_ROWS`).
        pub mult_triple5: Vec<Fp>,
        /// Nine pairwise-batched `Ef` inverses per row.
        pub invs: Vec<[Ef; NUM_INV_COLS]>,
        /// Running sum `S(row)` per row.
        pub sums: Vec<Ef>,
    }

    /// Count exact table multiplicities for `rows` before `gamma` is drawn.
    ///
    /// Returns `None` if `rows.len() < TABLE_ROWS`, not power-of-two, or any query is out of range.
    #[must_use]
    pub fn count_multiplicities(rows: &[QueryRow]) -> Option<(Vec<Fp>, Vec<Fp>)> {
        let n = rows.len();
        if n < TABLE_ROWS || !n.is_power_of_two() {
            return None;
        }
        let mut mult_u16 = vec![0u64; n];
        let mut mult_triple5 = vec![0u64; n];

        for r in rows {
            for &q in &r.queries {
                let raw = q.as_u64();
                let tag = raw >> 16;
                let idx = (raw & 0xffff) as usize;
                if tag == TAG_U16 {
                    mult_u16[idx] += 1;
                } else if tag == TAG_TRIPLE5 && idx < TRIPLE5_ROWS {
                    mult_triple5[idx] += 1;
                } else {
                    return None;
                }
            }
        }

        Some((
            mult_u16.into_iter().map(Fp::from_u64).collect(),
            mult_triple5.into_iter().map(Fp::from_u64).collect(),
        ))
    }

    /// Build the exact multiplicity and `LogUp` auxiliary columns for `rows` at challenge `gamma`.
    #[must_use]
    pub fn build_aux(rows: &[QueryRow], gamma: Ef) -> Option<LogUpAux> {
        let n = rows.len();
        let (mult_u16, mult_triple5) = count_multiplicities(rows)?;

        let mut denoms = Vec::with_capacity(n * (QUERIES_PER_ROW + 2));
        for (i, r) in rows.iter().enumerate() {
            for &q in &r.queries {
                denoms.push(gamma - Ef::from_base(q));
            }
            let (t0, t1) = if i < TABLE_ROWS {
                (u16_table_entry(i), triple5_table_entry(i))
            } else {
                (Fp::ZERO, Fp::ZERO)
            };
            denoms.push(gamma - Ef::from_base(t0));
            denoms.push(gamma - Ef::from_base(t1));
        }

        let inv_denoms = batch_inv(&denoms)?;
        let mut invs = Vec::with_capacity(n);
        let mut sums = Vec::with_capacity(n);
        let mut running = Ef::ZERO;
        let stride = QUERIES_PER_ROW + 2;

        for i in 0..n {
            let base = stride * i;
            let mut row_inv = [Ef::ZERO; NUM_INV_COLS];
            for k in 0..8 {
                row_inv[k] = inv_denoms[base + 2 * k] + inv_denoms[base + 2 * k + 1];
            }
            let m0 = Ef::from_base(mult_u16[i]);
            let m1 = Ef::from_base(mult_triple5[i]);
            row_inv[8] = m0 * inv_denoms[base + 16] + m1 * inv_denoms[base + 17];
            sums.push(running);
            let mut delta = -row_inv[8];
            for &inv in &row_inv[..8] {
                delta += inv;
            }
            running += delta;
            invs.push(row_inv);
        }

        if running != Ef::ZERO {
            return None;
        }
        Some(LogUpAux {
            mult_u16,
            mult_triple5,
            invs,
            sums,
        })
    }

    fn batch_inv(xs: &[Ef]) -> Option<Vec<Ef>> {
        if xs.is_empty() {
            return Some(Vec::new());
        }
        let mut prefix = Vec::with_capacity(xs.len());
        let mut acc = Ef::ONE;
        for &x in xs {
            if x == Ef::ZERO {
                return None;
            }
            prefix.push(acc);
            acc *= x;
        }
        let mut inv_acc = acc.inv()?;
        let mut out = vec![Ef::ZERO; xs.len()];
        for i in (0..xs.len()).rev() {
            out[i] = prefix[i] * inv_acc;
            inv_acc *= xs[i];
        }
        Some(out)
    }
}

#[cfg(all(test, feature = "prover"))]
mod tests {
    use super::{
        TABLE_ROWS, triple5_table_entry, triple5_table_mle, u16_table_entry, u16_table_mle,
    };
    use starkryoshka_field::{Ef, Fp};

    fn dense_mle_eval(values: &[Fp], point: &[Ef]) -> Ef {
        let mut cur: Vec<Ef> = values.iter().copied().map(Ef::from_base).collect();
        for &r in point {
            let half = cur.len() / 2;
            for i in 0..half {
                cur[i] = cur[2 * i] + r * (cur[2 * i + 1] - cur[2 * i]);
            }
            cur.truncate(half);
        }
        cur[0]
    }

    #[test]
    fn direct_eval_algebraic_table_mles_match_dense_tables_exactly() {
        let n = TABLE_ROWS * 2; // row_log = 17
        let u16_vals: Vec<Fp> = (0..n)
            .map(|r| {
                if r < TABLE_ROWS {
                    u16_table_entry(r)
                } else {
                    Fp::ZERO
                }
            })
            .collect();
        let t5_vals: Vec<Fp> = (0..n)
            .map(|r| {
                if r < TABLE_ROWS {
                    triple5_table_entry(r)
                } else {
                    Fp::ZERO
                }
            })
            .collect();

        let point: Vec<Ef> = (0..17u64)
            .map(|i| {
                Ef([
                    Fp::from_u64(0x1111_0001 + 7919 * i),
                    Fp::from_u64(0x2222_0003 + 6271 * i),
                    Fp::from_u64(0x3333_0007 + 4409 * i),
                ])
            })
            .collect();

        assert_eq!(u16_table_mle(&point), dense_mle_eval(&u16_vals, &point));
        assert_eq!(triple5_table_mle(&point), dense_mle_eval(&t5_vals, &point));
    }
}
