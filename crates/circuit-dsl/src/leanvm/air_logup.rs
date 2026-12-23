//! Plonkish AIR-LogUp over Goldilocks³ (`Ef = Fp[u]/(u^3 - u - 1)`).
//!
//! Checks `Q = 8` lookup queries per row against two deterministic 65,536-entry byte tables
//! (`XOR_8` and `CLMUL_8`, indexed by `row = 256 * a + b` for `row < 65_536`) using:
//! - Five pairwise-batched `Ef` inverse columns (`inv[0..4]` for the 8 queries, `inv[4]` for
//!   the two table multiplicity entries), each constrained by a **degree-3** identity:
//!   `I * (gamma - x_a) * (gamma - x_b) = s_a * (gamma - x_b) + s_b * (gamma - x_a)`.
//! - One running-sum `Ef` column `S` constrained by the **degree-1** transition:
//!   `S(row + 1) - S(row) = I_0 + I_1 + I_2 + I_3 - I_4`, with `S(0) = 0` and final balance
//!   `S(N - 1) + delta(N - 1) = 0`.
//!
//! Because every constraint has degree `<= 3` (or `<= 4` with a row selector), Stage A stays
//! a single Zerocheck + WHIR proof without requiring a separate LogUp-GKR protocol in Stage B.

use starkryoshka_field::{Ef, Fp};

/// Number of lookup queries emitted per execution row.
pub const QUERIES_PER_ROW: usize = 8;
/// Number of pairwise-batched `LogUp` inverse `Ef` columns (`4` query pairs + `1` table pair).
pub const NUM_INV_COLS: usize = 5;
/// Exact size of the unified 8-bit `XOR_8` / `CLMUL_8` table (`256 * 256`).
pub const TABLE_ROWS: usize = 1 << 16;

/// Domain tag for `XOR_8` lookup entries.
pub const TAG_XOR: u64 = 1;
/// Domain tag for `CLMUL_8` lookup entries.
pub const TAG_CLMUL: u64 = 2;

/// Exact 8×8 → 15-bit carry-less product of two bytes `a, b`.
#[must_use]
pub const fn clmul8(a: u8, b: u8) -> u16 {
    let mut acc = 0u16;
    let mut i = 0u32;
    while i < 8 {
        if ((b >> i) & 1) != 0 {
            acc ^= (a as u16) << i;
        }
        i += 1;
    }
    acc
}

/// Pack `(TAG_XOR, a, b, c)` into one canonical Goldilocks base element (`< 2^26 < p_GL`).
#[must_use]
pub const fn pack_xor(a: u8, b: u8, c: u8) -> Fp {
    Fp::from_u64((TAG_XOR << 24) | ((a as u64) << 16) | ((b as u64) << 8) | (c as u64))
}

/// Pack `(TAG_CLMUL, a, b, prod15)` into one canonical Goldilocks base element (`< 2^34 < p_GL`).
#[must_use]
pub const fn pack_clmul(a: u8, b: u8, prod: u16) -> Fp {
    Fp::from_u64((TAG_CLMUL << 32) | ((a as u64) << 24) | ((b as u64) << 16) | (prod as u64))
}

/// Deterministic `XOR_8` table value at `row < 65_536` (`row = 256 * a + b`).
#[must_use]
#[allow(clippy::cast_possible_truncation)]
pub const fn xor_table_entry(row: usize) -> Fp {
    let a = ((row >> 8) & 0xff) as u8;
    let b = (row & 0xff) as u8;
    pack_xor(a, b, a ^ b)
}

/// Deterministic `CLMUL_8` table value at `row < 65_536` (`row = 256 * a + b`).
#[must_use]
#[allow(clippy::cast_possible_truncation)]
pub const fn clmul_table_entry(row: usize) -> Fp {
    let a = ((row >> 8) & 0xff) as u8;
    let b = (row & 0xff) as u8;
    pack_clmul(a, b, clmul8(a, b))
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

/// Exact closed-form `DirectEval` multilinear extension of `xor_table_entry(row)` at `point`
/// (`point.len() >= 16`, low bits `0..8 = b`, bits `8..16 = a`, high bits `>= 16` zeroed).
///
/// Uses `xor_8_mle(a, b) = sum_{i=0..7} 2^i (a_i + b_i - 2 a_i b_i)`.
#[must_use]
pub fn xor_table_mle(point: &[Ef]) -> Ef {
    let mut a_val = Ef::ZERO;
    let mut b_val = Ef::ZERO;
    let mut xor_val = Ef::ZERO;
    let two = Ef::from_u64(2);
    for i in 0..8 {
        let pow = Ef::from_u64(1u64 << i);
        let b_i = point[i];
        let a_i = point[8 + i];
        b_val += pow * b_i;
        a_val += pow * a_i;
        xor_val += pow * (a_i + b_i - two * a_i * b_i);
    }
    let packed = Ef::from_u64(TAG_XOR << 24)
        + Ef::from_u64(1u64 << 16) * a_val
        + Ef::from_u64(1u64 << 8) * b_val
        + xor_val;
    table_region_indicator(point) * packed
}

/// Exact closed-form `DirectEval` multilinear extension of `clmul_table_entry(row)` at `point`
/// (`point.len() >= 16`, low bits `0..8 = b`, bits `8..16 = a`, high bits `>= 16` zeroed).
///
/// Uses `clmul_8_mle(a, b) = sum_{k=0..14} 2^k * (1 - prod_{i+j=k} (1 - 2 a_i b_j)) / 2`.
/// Each `a_i` and `b_j` appears at most once per bit `k`, so the expression is strictly
/// multilinear and matches `clmul8(a, b)` on all `65_536` Boolean vertices.
#[must_use]
pub fn clmul_table_mle(point: &[Ef]) -> Ef {
    let mut a_val = Ef::ZERO;
    let mut b_val = Ef::ZERO;
    for i in 0..8 {
        let pow = Ef::from_u64(1u64 << i);
        b_val += pow * point[i];
        a_val += pow * point[8 + i];
    }
    let two = Ef::from_u64(2);
    let half = Ef::from_base(Fp::from_u64(0x7fff_ffff_8000_0001)); // 2^-1 mod p_GL
    let mut prod_val = Ef::ZERO;
    for k in 0..15usize {
        let i_lo = k.saturating_sub(7);
        let i_hi = k.min(7);
        let mut parity_prod = Ef::ONE;
        for i in i_lo..=i_hi {
            let j = k - i;
            parity_prod *= Ef::ONE - two * point[8 + i] * point[j];
        }
        let bit_mle = (Ef::ONE - parity_prod) * half;
        prod_val += Ef::from_u64(1u64 << k) * bit_mle;
    }
    let packed = Ef::from_u64(TAG_CLMUL << 32)
        + Ef::from_u64(1u64 << 24) * a_val
        + Ef::from_u64(1u64 << 16) * b_val
        + prod_val;
    table_region_indicator(point) * packed
}

/// One row's Plonkish AIR-LogUp columns (evaluated in `Ef` during Zerocheck).
#[derive(Clone, Copy, Debug)]
pub struct LogUpRow {
    /// Eight packed lookup query values.
    pub queries: [Ef; QUERIES_PER_ROW],
    /// Eight Boolean query-active selectors (`0` or `1`).
    pub selectors: [Ef; QUERIES_PER_ROW],
    /// Table values `(T_xor, T_clmul)` at this row.
    pub table_vals: [Ef; 2],
    /// Committed multiplicities `(m_xor, m_clmul)` at this row.
    pub table_mults: [Ef; 2],
    /// Five pairwise-batched `LogUp` inverses (`inv[0..4]` queries, `inv[4]` tables).
    pub invs: [Ef; NUM_INV_COLS],
    /// Running `LogUp` sum `S(row)`.
    pub sum: Ef,
    /// Next row's running `LogUp` sum `S(row + 1)` (ignored on the last row).
    pub next_sum: Ef,
}

/// Evaluate all Plonkish AIR-LogUp constraints on one row, batched by powers of `alpha`.
///
/// Constraints (16 total, maximum degree 3):
/// - 8 Boolean selector checks `sel_i * (sel_i - 1) = 0`
/// - 4 query-pair inverse identities `inv_k * da * db - sel_{2k} * db - sel_{2k+1} * da = 0`
/// - 1 table-pair inverse identity `inv_4 * dt0 * dt1 - m_0 * dt1 - m_1 * dt0 = 0`
/// - 1 running-sum transition (`not_last * (S(row+1) - S(row) - delta) = 0`)
/// - 2 boundary checks (`is_first * S(row) = 0` and `is_last * (S(row) + delta) = 0`)
#[must_use]
pub fn evaluate_logup_row(row: &LogUpRow, gamma: Ef, is_first: Ef, is_last: Ef, alpha: Ef) -> Ef {
    let mut acc = Ef::ZERO;
    let mut push = |c: Ef| {
        acc = acc * alpha + c;
    };

    for &sel in &row.selectors {
        push(sel * (sel - Ef::ONE));
    }

    for k in 0..4 {
        let da = gamma - row.queries[2 * k];
        let db = gamma - row.queries[2 * k + 1];
        push(row.invs[k] * da * db - row.selectors[2 * k] * db - row.selectors[2 * k + 1] * da);
    }

    let dt0 = gamma - row.table_vals[0];
    let dt1 = gamma - row.table_vals[1];
    push(row.invs[4] * dt0 * dt1 - row.table_mults[0] * dt1 - row.table_mults[1] * dt0);

    let delta = row.invs[0] + row.invs[1] + row.invs[2] + row.invs[3] - row.invs[4];
    let not_last = Ef::ONE - is_last;
    push(not_last * (row.next_sum - row.sum - delta));
    push(is_first * row.sum);
    push(is_last * (row.sum + delta));
    acc
}

/// Witness table for Plonkish AIR-LogUp (prover side).
#[cfg(feature = "prover")]
pub mod prover {
    use super::{NUM_INV_COLS, QUERIES_PER_ROW, TABLE_ROWS, clmul_table_entry, xor_table_entry};
    use starkryoshka_field::{Ef, Fp};

    /// Main-trace lookup query row (committed before `gamma` is drawn).
    #[derive(Clone, Copy, Debug, Default)]
    pub struct QueryRow {
        /// Packed lookup queries.
        pub queries: [Fp; QUERIES_PER_ROW],
        /// Active selector bits (`0` or `1`).
        pub selectors: [Fp; QUERIES_PER_ROW],
    }

    /// Auxiliary `LogUp` witness columns (computed after `gamma` is drawn).
    #[derive(Clone, Debug)]
    pub struct LogUpAux {
        /// Multiplicity of each `XOR_8` entry (`len == n_rows`, zero past `TABLE_ROWS`).
        pub mult_xor: Vec<Fp>,
        /// Multiplicity of each `CLMUL_8` entry (`len == n_rows`, zero past `TABLE_ROWS`).
        pub mult_clmul: Vec<Fp>,
        /// Five pairwise-batched `Ef` inverses per row.
        pub invs: Vec<[Ef; NUM_INV_COLS]>,
        /// Running sum `S(row)` per row.
        pub sums: Vec<Ef>,
    }

    /// Build the exact multiplicity and `LogUp` auxiliary columns for `rows` at challenge `gamma`.
    ///
    /// Returns `None` if `rows.len() < TABLE_ROWS`, any query is absent from the fixed tables,
    /// or `gamma` hits a table/query pole (probability `<= 10 * n / |Ef|`).
    #[must_use]
    pub fn build_aux(rows: &[QueryRow], gamma: Ef) -> Option<LogUpAux> {
        let n = rows.len();
        if n < TABLE_ROWS || !n.is_power_of_two() {
            return None;
        }
        let mut mult_xor = vec![0u64; n];
        let mut mult_clmul = vec![0u64; n];

        for r in rows {
            for (q, s) in r.queries.iter().zip(&r.selectors) {
                if *s == Fp::ZERO {
                    continue;
                }
                if *s != Fp::ONE {
                    return None;
                }
                let raw = q.as_u64();
                let tag_xor = raw >> 24;
                let tag_clmul = raw >> 32;
                if tag_clmul == super::TAG_CLMUL {
                    let a = ((raw >> 24) & 0xff) as usize;
                    let b = ((raw >> 16) & 0xff) as usize;
                    let idx = (a << 8) | b;
                    if *q != clmul_table_entry(idx) {
                        return None;
                    }
                    mult_clmul[idx] += 1;
                } else if tag_xor == super::TAG_XOR {
                    let a = ((raw >> 16) & 0xff) as usize;
                    let b = ((raw >> 8) & 0xff) as usize;
                    let idx = (a << 8) | b;
                    if *q != xor_table_entry(idx) {
                        return None;
                    }
                    mult_xor[idx] += 1;
                } else {
                    return None;
                }
            }
        }

        let mult_xor_fp: Vec<Fp> = mult_xor.into_iter().map(Fp::from_u64).collect();
        let mult_clmul_fp: Vec<Fp> = mult_clmul.into_iter().map(Fp::from_u64).collect();

        // Batch-invert all (gamma - x) denominators in two passes (Montgomery trick).
        let mut denoms = Vec::with_capacity(n * 10);
        for (i, r) in rows.iter().enumerate() {
            for &q in &r.queries {
                denoms.push(gamma - Ef::from_base(q));
            }
            let (tx, tc) = if i < TABLE_ROWS {
                (xor_table_entry(i), clmul_table_entry(i))
            } else {
                (Fp::ZERO, Fp::ZERO)
            };
            denoms.push(gamma - Ef::from_base(tx));
            denoms.push(gamma - Ef::from_base(tc));
        }

        let inv_denoms = batch_inv(&denoms)?;
        let mut invs = Vec::with_capacity(n);
        let mut sums = Vec::with_capacity(n);
        let mut running = Ef::ZERO;

        for (i, r) in rows.iter().enumerate() {
            let base = 10 * i;
            let mut row_inv = [Ef::ZERO; NUM_INV_COLS];
            for k in 0..4 {
                let sa = Ef::from_base(r.selectors[2 * k]);
                let sb = Ef::from_base(r.selectors[2 * k + 1]);
                row_inv[k] = sa * inv_denoms[base + 2 * k] + sb * inv_denoms[base + 2 * k + 1];
            }
            let m0 = Ef::from_base(mult_xor_fp[i]);
            let m1 = Ef::from_base(mult_clmul_fp[i]);
            row_inv[4] = m0 * inv_denoms[base + 8] + m1 * inv_denoms[base + 9];
            sums.push(running);
            let delta = row_inv[0] + row_inv[1] + row_inv[2] + row_inv[3] - row_inv[4];
            running += delta;
            invs.push(row_inv);
        }

        if running != Ef::ZERO {
            return None;
        }
        Some(LogUpAux {
            mult_xor: mult_xor_fp,
            mult_clmul: mult_clmul_fp,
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
    use super::{TABLE_ROWS, clmul_table_entry, clmul_table_mle, xor_table_entry, xor_table_mle};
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
    fn direct_eval_table_mles_match_dense_tables_exactly() {
        let n = TABLE_ROWS * 2; // row_log = 17, testing both table region and zero suffix
        let xor_vals: Vec<Fp> = (0..n)
            .map(|r| {
                if r < TABLE_ROWS {
                    xor_table_entry(r)
                } else {
                    Fp::ZERO
                }
            })
            .collect();
        let clmul_vals: Vec<Fp> = (0..n)
            .map(|r| {
                if r < TABLE_ROWS {
                    clmul_table_entry(r)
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

        assert_eq!(xor_table_mle(&point), dense_mle_eval(&xor_vals, &point));
        assert_eq!(clmul_table_mle(&point), dense_mle_eval(&clmul_vals, &point));
    }
}
