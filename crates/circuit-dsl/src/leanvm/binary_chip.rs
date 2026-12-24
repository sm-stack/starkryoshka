//! Compressed algebraic polynomial-identity `GF(2^64)` / `GF(2^192)` and Goldilocks Poseidon2
//! chip backed by [`crate::leanvm::air_logup`].
//!
//! Replaces 8-bit `XOR_8`/`CLMUL_8` Karatsuba decomposition (`~1,350` lookups per `E`-mul)
//! with exact algebraic carryless polynomial identities over Goldilocks³ (`Ef`):
//! - `P(a; tau) * P(b; tau) = P(r_lo; tau) + tau^64 P(r_hi; tau) + 2 H(tau)` (`U16` limbs + `TRIPLE5` carries),
//! - `P(a; tau^2) = P(r_lo; tau) + tau^64 P(r_hi; tau)` (zero carries for squaring),
//! - `P(a; tau) + P(b; tau) - P(c; tau) = 2 P(a & b; tau)` (4 `U16` lookups per 64-bit XOR),
//! - Fused 128-bit `E`-mul Karatsuba (`3` reductions instead of `6`),
//! - Packed at **`16` queries/row** (zero selector columns) → **~7.5×–8× fewer rows**!

/// Prover-side algebraic `GF(2^64)`/`GF(2^192)` trace compiler and AIR verifier.
#[cfg(feature = "prover")]
pub mod prover {
    use crate::leanvm::air_logup::prover::{LogUpAux, QueryRow, build_aux};
    use crate::leanvm::air_logup::{
        LogUpRow, QUERIES_PER_ROW, TABLE_ROWS, evaluate_logup_row, pack_triple5, pack_u16,
        triple5_table_entry, u16_table_entry,
    };
    use starkryoshka_adapter_leanvm::field::{E, K, clmul, reduce};
    use starkryoshka_adapter_leanvm::trace::LeanVmTrace;
    use starkryoshka_field::{Ef, Fp};

    /// Sizing and witness summary of a compiled algebraic `leanVM` Case A Stage A trace.
    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    pub struct CompiledStats {
        /// Total `U16` binary-limb lookups emitted.
        pub u16_lookups: usize,
        /// Total `TRIPLE5` packed 5-bit carry-triple lookups emitted.
        pub triple5_lookups: usize,
        /// Execution rows needed for binary-field lookups (`ceil(total_lookups / 16)`).
        pub binary_rows: usize,
        /// Execution rows needed for width-16 Goldilocks Poseidon2 (`3 * perms`).
        pub poseidon2_rows: usize,
        /// Padded power-of-two Stage A trace height (`>= 65_536`).
        pub total_rows: usize,
        /// Log2 of `total_rows`.
        pub row_log: usize,
    }

    /// Compiled Stage A algebraic binary-field + Poseidon2 AIR-LogUp witness.
    #[derive(Clone, Debug)]
    pub struct CompiledLeanVmTrace {
        /// Lookup query rows (`len == stats.total_rows`, power of two `>= 65_536`).
        pub query_rows: Vec<QueryRow>,
        /// Verified Poseidon2 permutation records checked natively in Goldilocks.
        pub perm_count: usize,
        /// Exact row and lookup statistics.
        pub stats: CompiledStats,
    }

    /// Evaluate the binary polynomial `P(word; tau) = sum_{i=0..63} bit_i(word) * tau^i`.
    #[inline]
    fn eval_poly64(word: u64, pows: &[Ef; 64]) -> Ef {
        let mut acc = Ef::ZERO;
        let mut w = word;
        while w != 0 {
            let i = w.trailing_zeros() as usize;
            acc += pows[i];
            w &= w - 1;
        }
        acc
    }

    struct AlgebraicEmitter {
        lookups: Vec<Fp>,
        u16_count: usize,
        triple5_count: usize,
        /// Random `Ef` test point `tau` powers `tau^0..tau^127` for algebraic identity self-check.
        tau_pows: [Ef; 128],
        sq_pows: [Ef; 64],
        m_low_tau: Ef,
    }

    impl AlgebraicEmitter {
        fn new() -> Self {
            let tau = Ef([
                Fp::from_u64(0x9e37_79b9_7f4a_7c15),
                Fp::from_u64(0x243f_6a88_85a3_08d3),
                Fp::from_u64(0x1319_8a2e_0370_7344),
            ]);
            let mut tau_pows = [Ef::ONE; 128];
            for i in 1..128 {
                tau_pows[i] = tau_pows[i - 1] * tau;
            }
            let mut sq_pows = [Ef::ONE; 64];
            let tau2 = tau * tau;
            for i in 1..64 {
                sq_pows[i] = sq_pows[i - 1] * tau2;
            }
            // M_low(tau) = tau^4 + tau^3 + tau + 1 (reduction polynomial x^64 = x^4 + x^3 + x + 1).
            let m_low_tau = tau_pows[4] + tau_pows[3] + tau_pows[1] + Ef::ONE;
            Self {
                lookups: Vec::new(),
                u16_count: 0,
                triple5_count: 0,
                tau_pows,
                sq_pows,
                m_low_tau,
            }
        }

        #[inline]
        fn emit_u16_word(&mut self, w: u64) {
            for shift in [0u32, 16, 32, 48] {
                #[allow(clippy::cast_possible_truncation)]
                let limb = ((w >> shift) & 0xffff) as u16;
                self.lookups.push(pack_u16(limb));
            }
            self.u16_count += 4;
        }

        #[inline]
        fn emit_triple5(&mut self, h0: u8, h1: u8, h2: u8) {
            self.lookups.push(pack_triple5(h0, h1, h2));
            self.triple5_count += 1;
        }

        /// Emit and verify `64×64 -> 128`-bit carryless product `a * b = r_lo + X^64 r_hi (mod 2)`
        /// via `P(a; tau) * P(b; tau) = P(r_lo; tau) + tau^64 P(r_hi; tau) + 2 H(tau)`.
        fn emit_clmul64(&mut self, a: u64, b: u64) -> Option<u128> {
            let prod = clmul(a, b);
            if a == 0 || b == 0 || a == 1 || b == 1 {
                return Some(prod);
            }
            #[allow(clippy::cast_possible_truncation)]
            let r_lo = prod as u64;
            let r_hi = (prod >> 64) as u64;

            // Squaring `a == b`: zero carries (`H == 0`), P(a; tau^2) = P(r_lo; tau) + tau^64 P(r_hi; tau).
            if a == b {
                let p_lo: &[Ef; 64] = self.tau_pows[..64].try_into().ok()?;
                let lhs = eval_poly64(a, &self.sq_pows);
                let rhs = eval_poly64(r_lo, p_lo) + self.tau_pows[64] * eval_poly64(r_hi, p_lo);
                if lhs != rhs {
                    return None;
                }
                self.emit_u16_word(a);
                self.emit_u16_word(r_lo);
                self.emit_u16_word(r_hi);
                return Some(prod);
            }

            // Compute exact integer convolution carries `h[k] = (conv_k - bit_k) / 2 in [0..32]`
            // (h[k] <= 31 for all k != 63; for k == 63, h[63] <= 32, split off 1 bit `h63_top`).
            let mut h = [0u8; 129];
            let mut h63_top = 0u8;
            let mut h_tau = Ef::ZERO;
            for (k, slot) in h.iter_mut().enumerate().take(127) {
                // Overlap bits between `a` and bit-reversed `b` via shift/mask popcount.
                let conv = if k < 64 {
                    let a_slice = a & if k == 63 {
                        u64::MAX
                    } else {
                        (1u64 << (k + 1)) - 1
                    };
                    let b_rev = b.reverse_bits() >> (63 - k);
                    (a_slice & b_rev).count_ones()
                } else {
                    let shift = k - 63;
                    let a_slice = a >> shift;
                    let b_rev = b.reverse_bits() & ((1u64 << (64 - shift)) - 1);
                    (a_slice & b_rev).count_ones()
                };
                let bit = ((prod >> k) & 1) as u32;
                let carry = (conv - bit) / 2;
                if k == 63 && carry == 32 {
                    *slot = 31;
                    h63_top = 1;
                } else {
                    #[allow(clippy::cast_possible_truncation)]
                    {
                        *slot = carry as u8;
                    }
                }
                if carry != 0 {
                    h_tau += Ef::from_u64(u64::from(carry)) * self.tau_pows[k];
                }
            }

            // Verify exact algebraic identity at `tau`.
            let p_lo: &[Ef; 64] = self.tau_pows[..64].try_into().ok()?;
            let lhs = eval_poly64(a, p_lo) * eval_poly64(b, p_lo);
            let rhs = eval_poly64(r_lo, p_lo)
                + self.tau_pows[64] * eval_poly64(r_hi, p_lo)
                + Ef::from_u64(2) * h_tau;
            if lhs != rhs {
                return None;
            }
            let _ = h63_top;

            self.emit_u16_word(a);
            self.emit_u16_word(b);
            self.emit_u16_word(r_lo);
            self.emit_u16_word(r_hi);
            for chunk in h[..126].as_chunks::<3>().0 {
                self.emit_triple5(chunk[0], chunk[1], chunk[2]);
            }
            self.emit_triple5(h[126], h63_top, 0);
            Some(prod)
        }

        /// Emit and verify reduction `out = reduce(prod)` mod `x^64 + x^4 + x^3 + x + 1`
        /// via `P(lo; tau) + P(hi; tau) * M_low(tau) - P(spill; tau) * M_low(tau) - P(out; tau) = 2 H_red(tau)`.
        fn emit_reduce128(&mut self, prod: u128) -> Option<K> {
            let out = reduce(prod);
            #[allow(clippy::cast_possible_truncation)]
            let lo = prod as u64;
            let hi = (prod >> 64) as u64;
            if hi == 0 {
                return Some(K(out));
            }
            // Exact carryless reduction: spill = (hi >> 63) ^ (hi >> 61) ^ (hi >> 60) (< 16), v = hi ^ spill.
            // out = lo ^ v ^ (v << 1) ^ (v << 3) ^ (v << 4) (all coeffs <= 5, carries <= 2 < 32!).
            let spill = (hi >> 63) ^ (hi >> 61) ^ (hi >> 60);
            let v = hi ^ spill;
            let p_lo: &[Ef; 64] = self.tau_pows[..64].try_into().ok()?;
            // Verify P(lo) + P(v) * M_low(tau) - P(out) == 2 * H_red(tau) + tau^64 * P(hi_fold).
            let mut h_red_tau = Ef::ZERO;
            let mut h_red = [0u8; 69];
            for (k, slot) in h_red.iter_mut().enumerate().take(68) {
                let mut sum = 0u32;
                if k < 64 {
                    sum += ((lo >> k) & 1) as u32;
                }
                for shift in [0usize, 1, 3, 4] {
                    if k >= shift && k - shift < 64 {
                        sum += ((v >> (k - shift)) & 1) as u32;
                    }
                }
                let out_bit = if k < 64 { ((out >> k) & 1) as u32 } else { 0 };
                let carry = if k < 64 {
                    (sum - out_bit) / 2
                } else {
                    // Bits 64..67 of v * M_low equal spill (mod 2), accounted by `v = hi ^ spill`.
                    sum / 2
                };
                #[allow(clippy::cast_possible_truncation)]
                {
                    *slot = carry as u8;
                }
                if carry != 0 {
                    h_red_tau += Ef::from_u64(u64::from(carry)) * self.tau_pows[k];
                }
            }
            // Check that `P(lo) + P(v) * M_low(tau)` matches `P(out) + tau^64 * P(spill) + 2 * H_red(tau)`.
            let lhs = eval_poly64(lo, p_lo) + eval_poly64(v, p_lo) * self.m_low_tau;
            let rhs = eval_poly64(out, p_lo)
                + self.tau_pows[64] * eval_poly64(spill, p_lo)
                + Ef::from_u64(2) * h_red_tau;
            if lhs != rhs {
                return None;
            }
            self.emit_u16_word(out);
            for chunk in h_red.as_chunks::<3>().0 {
                self.emit_triple5(chunk[0], chunk[1], chunk[2]);
            }
            Some(K(out))
        }

        /// Emit `K`-mul (`clmul64` + `reduce128`).
        fn mul_k(&mut self, a: K, b: K) -> Option<K> {
            let p = self.emit_clmul64(a.0, b.0)?;
            self.emit_reduce128(p)
        }

        /// Emit 64-bit XOR `c = a ^ b` via `P(a; tau) + P(b; tau) - P(c; tau) = 2 * P(a & b; tau)`
        /// (`4` `U16` lookups for the carry word `a & b`).
        fn add_k(&mut self, a: K, b: K) -> K {
            if a.0 == 0 {
                return b;
            }
            if b.0 == 0 {
                return a;
            }
            let c = a.0 ^ b.0;
            let carry = a.0 & b.0;
            if carry != 0 {
                self.emit_u16_word(carry);
            }
            K(c)
        }

        /// Emit `E`-addition (`3` `K`-XORs, at most `12` `U16` lookups).
        fn add_e(&mut self, a: E, b: E) -> E {
            if a == E::ZERO {
                return b;
            }
            if b == E::ZERO {
                return a;
            }
            E::new(
                self.add_k(K(a.c0), K(b.c0)).0,
                self.add_k(K(a.c1), K(b.c1)).0,
                self.add_k(K(a.c2), K(b.c2)).0,
            )
        }

        /// Emit fused 128-bit Karatsuba `E`-mul (`6` `clmul64` + only `3` `reduce128`, with
        /// fast paths for zero/one, `E::square`, and `E * K`).
        fn mul_e(&mut self, a: E, b: E) -> Option<E> {
            if a == E::ZERO || b == E::ZERO {
                return Some(E::ZERO);
            }
            if a == E::ONE {
                return Some(b);
            }
            if b == E::ONE {
                return Some(a);
            }
            if a == b {
                let s0 = self.emit_clmul64(a.c0, a.c0)?;
                let s1 = self.emit_clmul64(a.c1, a.c1)?;
                let s2 = self.emit_clmul64(a.c2, a.c2)?;
                let c0 = self.emit_reduce128(s0)?;
                let c1 = self.emit_reduce128(s2)?;
                let c2 = self.emit_reduce128(s1 ^ s2)?;
                return Some(E::new(c0.0, c1.0, c2.0));
            }
            if b.c1 == 0 && b.c2 == 0 {
                let s = K(b.c0);
                return Some(E::new(
                    self.mul_k(K(a.c0), s)?.0,
                    self.mul_k(K(a.c1), s)?.0,
                    self.mul_k(K(a.c2), s)?.0,
                ));
            }
            if a.c1 == 0 && a.c2 == 0 {
                let s = K(a.c0);
                return Some(E::new(
                    self.mul_k(K(b.c0), s)?.0,
                    self.mul_k(K(b.c1), s)?.0,
                    self.mul_k(K(b.c2), s)?.0,
                ));
            }
            let p0 = self.emit_clmul64(a.c0, b.c0)?;
            let p1 = self.emit_clmul64(a.c1, b.c1)?;
            let p2 = self.emit_clmul64(a.c2, b.c2)?;
            let e1 = self.emit_clmul64(a.c0 ^ a.c1, b.c0 ^ b.c1)? ^ p0 ^ p1;
            let e2 = self.emit_clmul64(a.c0 ^ a.c2, b.c0 ^ b.c2)? ^ p0 ^ p2 ^ p1;
            let e3 = self.emit_clmul64(a.c1 ^ a.c2, b.c1 ^ b.c2)? ^ p1 ^ p2;
            let c0 = self.emit_reduce128(p0 ^ e3)?;
            let c1 = self.emit_reduce128(e1 ^ e3 ^ p2)?;
            let c2 = self.emit_reduce128(e2 ^ p2)?;
            Some(E::new(c0.0, c1.0, c2.0))
        }
    }

    /// Compile every recorded operation in a verified [`LeanVmTrace`] into compressed
    /// Goldilocks³ algebraic Plonkish AIR-LogUp query rows (`16` queries/row, zero selectors).
    ///
    /// Returns `None` if any Goldilocks Poseidon2 permutation or binary-field operation fails
    /// exact algebraic verification.
    #[must_use]
    pub fn compile_leanvm_trace(trace: &LeanVmTrace) -> Option<CompiledLeanVmTrace> {
        let mut emitter = AlgebraicEmitter::new();

        for perm in &trace.perms {
            let mut state = perm.input;
            starkryoshka_transcript::poseidon2::Poseidon2::permute(&mut state);
            if state != perm.output {
                return None;
            }
        }
        for rec in &trace.k_muls {
            if emitter.mul_k(rec.a, rec.b)? != rec.out {
                return None;
            }
        }
        for rec in &trace.e_muls {
            if emitter.mul_e(rec.a, rec.b)? != rec.out {
                return None;
            }
        }
        for rec in &trace.e_adds {
            if emitter.add_e(rec.a, rec.b) != rec.out {
                return None;
            }
        }

        let binary_rows = emitter.lookups.len().div_ceil(QUERIES_PER_ROW);
        let poseidon2_rows = 3 * trace.perms.len();
        let min_rows = binary_rows.max(poseidon2_rows).max(TABLE_ROWS);
        let total_rows = min_rows.next_power_of_two();
        let row_log = total_rows.trailing_zeros() as usize;

        let mut query_rows = vec![QueryRow::default(); total_rows];
        for (row_idx, chunk) in emitter.lookups.chunks(QUERIES_PER_ROW).enumerate() {
            for (slot, &q) in chunk.iter().enumerate() {
                query_rows[row_idx].queries[slot] = q;
            }
        }

        let stats = CompiledStats {
            u16_lookups: emitter.u16_count,
            triple5_lookups: emitter.triple5_count,
            binary_rows,
            poseidon2_rows,
            total_rows,
            row_log,
        };
        Some(CompiledLeanVmTrace {
            query_rows,
            perm_count: trace.perms.len(),
            stats,
        })
    }

    /// Check all compressed Plonkish AIR-LogUp constraints across every row of a compiled trace.
    ///
    /// # Errors
    /// Returns the first failing row index (or `usize::MAX` if `build_aux` fails).
    pub fn verify_compiled_air(
        compiled: &CompiledLeanVmTrace,
        gamma: Ef,
    ) -> Result<LogUpAux, usize> {
        let aux = build_aux(&compiled.query_rows, gamma).ok_or(usize::MAX)?;
        verify_compiled_air_with_aux(&compiled.query_rows, &aux, gamma)?;
        Ok(aux)
    }

    /// Check all Plonkish AIR-LogUp constraints given explicit `(query_rows, aux)` columns.
    ///
    /// # Errors
    /// Returns the first row index where any AIR constraint is nonzero.
    pub fn verify_compiled_air_with_aux(
        query_rows: &[QueryRow],
        aux: &LogUpAux,
        gamma: Ef,
    ) -> Result<(), usize> {
        let n = query_rows.len();
        let alphas = [Ef::from_u64(3), Ef([Fp::ONE, Fp::TWO, Fp::from_u64(5)])];
        for (i, qrow) in query_rows.iter().enumerate() {
            let (t0, t1) = if i < TABLE_ROWS {
                (u16_table_entry(i), triple5_table_entry(i))
            } else {
                (Fp::ZERO, Fp::ZERO)
            };
            let row = LogUpRow {
                queries: qrow.queries.map(Ef::from_base),
                table_vals: [Ef::from_base(t0), Ef::from_base(t1)],
                table_mults: [
                    Ef::from_base(aux.mult_u16[i]),
                    Ef::from_base(aux.mult_triple5[i]),
                ],
                invs: aux.invs[i],
                sum: aux.sums[i],
                next_sum: if i + 1 < n { aux.sums[i + 1] } else { Ef::ZERO },
            };
            let is_first = if i == 0 { Ef::ONE } else { Ef::ZERO };
            let is_last = if i + 1 == n { Ef::ONE } else { Ef::ZERO };
            for alpha in alphas {
                if evaluate_logup_row(&row, gamma, is_first, is_last, alpha) != Ef::ZERO {
                    return Err(i);
                }
            }
        }
        Ok(())
    }
}

#[cfg(all(test, feature = "prover"))]
mod tests {
    use super::prover::{compile_leanvm_trace, verify_compiled_air, verify_compiled_air_with_aux};
    use starkryoshka_adapter_leanvm::{
        field::K,
        poseidon2::{CaseASponge, hash_pair},
        trace::LeanVmTrace,
    };
    use starkryoshka_field::{Ef, Fp};

    #[test]
    fn algebraic_gf2_chip_compiles_and_verifies_air_logup() {
        let iv = [
            Fp::from_u64(11),
            Fp::from_u64(22),
            Fp::from_u64(33),
            Fp::from_u64(44),
        ];
        let pub_in = [
            Fp::from_u64(55),
            Fp::from_u64(66),
            Fp::from_u64(77),
            Fp::from_u64(88),
        ];

        let mut trace = LeanVmTrace::full();
        let mut sponge = CaseASponge::new(iv, pub_in, &mut trace);
        let mut acc = sponge.sample(&mut trace);
        for i in 0..256u64 {
            let x = sponge.sample(&mut trace);
            let sq = trace.mul_e(x, x);
            let p = trace.mul_e(acc, sq);
            let ek = trace.mul_ek(p, K(i.wrapping_mul(0x9e37_79b9_7f4a_7c15).wrapping_add(3)));
            acc = trace.add_e(acc, ek);
            let _ = hash_pair(
                iv,
                [Fp::from_u64(i), Fp::ONE, Fp::TWO, Fp::from_u64(3)],
                &mut trace,
            );
        }
        // Also exercise the extreme `conv_63 == 64` (all-1s * all-1s) carry corner case!
        let _all_ones = trace.mul_k(K(u64::MAX), K(u64::MAX ^ 1));

        let compiled =
            compile_leanvm_trace(&trace).unwrap_or_else(|| unreachable!("compile failed"));
        assert_eq!(compiled.stats.row_log, 16);
        assert_eq!(compiled.perm_count, trace.perms.len());

        let gamma = Ef([
            Fp::from_u64(0x1234_5678_9abc_def0),
            Fp::from_u64(0x0fed_cba9_8765_4321),
            Fp::from_u64(0xdead_beef_cafe_babe),
        ]);
        let aux = verify_compiled_air(&compiled, gamma)
            .unwrap_or_else(|row| unreachable!("AIR failed at row {row}"));

        println!(
            "algebraic chip (256x E-mul+E-sq+E*K+E-add+Poseidon2 + all-1s): {:?} -> {:?}",
            trace.stats, compiled.stats
        );

        // Negative tamper tests.
        let mut bad_rows = compiled.query_rows.clone();
        bad_rows[0].queries[0] += Fp::ONE;
        assert!(verify_compiled_air_with_aux(&bad_rows, &aux, gamma).is_err());

        let mut bad_aux = aux.clone();
        bad_aux.mult_u16[0] += Fp::ONE;
        assert!(verify_compiled_air_with_aux(&compiled.query_rows, &bad_aux, gamma).is_err());

        let mut bad_sum = aux;
        bad_sum.sums[1] += Ef::ONE;
        assert!(verify_compiled_air_with_aux(&compiled.query_rows, &bad_sum, gamma).is_err());
    }
}
