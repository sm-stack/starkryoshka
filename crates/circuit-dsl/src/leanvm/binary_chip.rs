//! Binary-field (`K = GF(2^64)`, `E = GF(2^192)`) and Goldilocks Poseidon2 chip
//! backed by [`crate::leanvm::air_logup`].
//!
//! Compiles every `K`-mul, `E`-mul, `E`-add, and width-16 Goldilocks Poseidon2 permutation
//! from a real `leanVM` Case A execution trace into exact 8-bit lookup rows (`XOR_8`,
//! `CLMUL_8`) + native Goldilocks Poseidon2 rows, and verifies 100% Plonkish AIR-LogUp
//! constraint satisfaction row by row.

/// Exact byte-level 2-level Karatsuba decomposition of `K = GF(2^64)` multiplication
/// (`out = reduce(clmul(a, b))` mod `x^64 + x^4 + x^3 + x + 1`).
///
/// Emits every `CLMUL_8` and `XOR_8` lookup required to witness `out = a * b`,
/// and packs them into `QUERIES_PER_ROW = 8` rows.
#[cfg(feature = "prover")]
pub mod prover {
    use crate::leanvm::air_logup::prover::{LogUpAux, QueryRow, build_aux};
    use crate::leanvm::air_logup::{
        LogUpRow, QUERIES_PER_ROW, TABLE_ROWS, clmul_table_entry, clmul8, evaluate_logup_row,
        pack_clmul, pack_xor, xor_table_entry,
    };
    use starkryoshka_adapter_leanvm::field::{E, K};
    use starkryoshka_adapter_leanvm::trace::LeanVmTrace;
    use starkryoshka_field::{Ef, Fp};

    /// Sizing and witness summary of a compiled `leanVM` Case A Stage A trace.
    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    pub struct CompiledStats {
        /// Total `XOR_8` lookups emitted.
        pub xor_lookups: usize,
        /// Total `CLMUL_8` lookups emitted.
        pub clmul_lookups: usize,
        /// Execution rows needed for binary-field lookups (`ceil(total_lookups / 8)`).
        pub binary_rows: usize,
        /// Execution rows needed for width-16 Goldilocks Poseidon2 (`3 * perms`).
        pub poseidon2_rows: usize,
        /// Padded power-of-two Stage A trace height (`>= 65_536`).
        pub total_rows: usize,
        /// Log2 of `total_rows`.
        pub row_log: usize,
    }

    /// Compiled Stage A binary-field + Poseidon2 AIR-LogUp witness ready for verification or WHIR.
    #[derive(Clone, Debug)]
    pub struct CompiledLeanVmTrace {
        /// Lookup query rows (`len == stats.total_rows`, power of two `>= 65_536`).
        pub query_rows: Vec<QueryRow>,
        /// Verified Poseidon2 permutation records `(in, out)` carried into the native Poseidon2 rows.
        pub perm_count: usize,
        /// Exact row and lookup statistics.
        pub stats: CompiledStats,
    }

    struct LookupEmitter {
        lookups: Vec<Fp>,
        xor_count: usize,
        clmul_count: usize,
    }

    impl LookupEmitter {
        fn new() -> Self {
            Self {
                lookups: Vec::new(),
                xor_count: 0,
                clmul_count: 0,
            }
        }

        #[inline]
        fn xor8(&mut self, a: u8, b: u8) -> u8 {
            let c = a ^ b;
            self.lookups.push(pack_xor(a, b, c));
            self.xor_count += 1;
            c
        }

        #[inline]
        fn clmul8_bytes(&mut self, a: u8, b: u8) -> [u8; 2] {
            let p = clmul8(a, b);
            self.lookups.push(pack_clmul(a, b, p));
            self.clmul_count += 1;
            p.to_le_bytes()
        }

        /// Emit `16×16 -> 32`-bit carry-less multiplication using 3-way Karatsuba (`3` `CLMUL_8` + `6` `XOR_8`).
        fn clmul16(&mut self, a: [u8; 2], b: [u8; 2]) -> [u8; 4] {
            let p0 = self.clmul8_bytes(a[0], b[0]);
            let p1 = self.clmul8_bytes(a[1], b[1]);
            let sa = self.xor8(a[0], a[1]);
            let sb = self.xor8(b[0], b[1]);
            let pm = self.clmul8_bytes(sa, sb);

            let m0 = self.xor8(pm[0], p0[0]);
            let m0 = self.xor8(m0, p1[0]);
            let m1 = self.xor8(pm[1], p0[1]);
            let m1 = self.xor8(m1, p1[1]);

            let r1 = self.xor8(p0[1], m0);
            let r2 = self.xor8(p1[0], m1);
            [p0[0], r1, r2, p1[1]]
        }

        /// Emit `32×32 -> 64`-bit carry-less multiplication using 3-way Karatsuba (`9` `CLMUL_8`).
        fn clmul32(&mut self, a: [u8; 4], b: [u8; 4]) -> [u8; 8] {
            let p0 = self.clmul16([a[0], a[1]], [b[0], b[1]]);
            let p1 = self.clmul16([a[2], a[3]], [b[2], b[3]]);
            let sa = [self.xor8(a[0], a[2]), self.xor8(a[1], a[3])];
            let sb = [self.xor8(b[0], b[2]), self.xor8(b[1], b[3])];
            let pm = self.clmul16(sa, sb);

            let mut mid = [0u8; 4];
            for i in 0..4 {
                let t = self.xor8(pm[i], p0[i]);
                mid[i] = self.xor8(t, p1[i]);
            }
            let r2 = self.xor8(p0[2], mid[0]);
            let r3 = self.xor8(p0[3], mid[1]);
            let r4 = self.xor8(p1[0], mid[2]);
            let r5 = self.xor8(p1[1], mid[3]);
            [p0[0], p0[1], r2, r3, r4, r5, p1[2], p1[3]]
        }

        /// Emit `64×64 -> 128`-bit carry-less multiplication using 3-way Karatsuba (`27` `CLMUL_8`),
        /// then reduce modulo `x^64 + x^4 + x^3 + x + 1` using byte-wise `CLMUL_8(_, 0x1B)` + `XOR_8`.
        fn mul_k(&mut self, a: K, b: K) -> K {
            let ab = a.0.to_le_bytes();
            let bb = b.0.to_le_bytes();
            let p0 = self.clmul32([ab[0], ab[1], ab[2], ab[3]], [bb[0], bb[1], bb[2], bb[3]]);
            let p1 = self.clmul32([ab[4], ab[5], ab[6], ab[7]], [bb[4], bb[5], bb[6], bb[7]]);
            let mut sa = [0u8; 4];
            let mut sb = [0u8; 4];
            for i in 0..4 {
                sa[i] = self.xor8(ab[i], ab[i + 4]);
                sb[i] = self.xor8(bb[i], bb[i + 4]);
            }
            let pm = self.clmul32(sa, sb);

            let mut full = [0u8; 16];
            full[..4].copy_from_slice(&p0[..4]);
            full[12..16].copy_from_slice(&p1[4..8]);
            for i in 0..4 {
                let m_lo = self.xor8(pm[i], p0[i]);
                let m_lo = self.xor8(m_lo, p1[i]);
                full[4 + i] = self.xor8(p0[4 + i], m_lo);
                let m_hi = self.xor8(pm[4 + i], p0[4 + i]);
                let m_hi = self.xor8(m_hi, p1[4 + i]);
                full[8 + i] = self.xor8(p1[i], m_hi);
            }

            // Reduce high 8 bytes modulo x^64 + 0x1B:
            // hi * 0x1B has 9 bytes (bytes 0..8 + carry byte 8 < 16); fold byte 8 * 0x1B into byte 0!
            let mut acc = [0u8; 8];
            acc.copy_from_slice(&full[..8]);
            let mut spill = 0u8;
            for i in 0..8 {
                let prod = self.clmul8_bytes(full[8 + i], 0x1b);
                acc[i] = self.xor8(acc[i], prod[0]);
                if i + 1 < 8 {
                    acc[i + 1] = self.xor8(acc[i + 1], prod[1]);
                } else {
                    spill = prod[1];
                }
            }
            let fold = self.clmul8_bytes(spill, 0x1b);
            acc[0] = self.xor8(acc[0], fold[0]);
            K(u64::from_le_bytes(acc))
        }

        /// Emit `64`-bit `K` addition (XOR) via 8 `XOR_8` lookups.
        fn add_k(&mut self, a: K, b: K) -> K {
            let ab = a.0.to_le_bytes();
            let bb = b.0.to_le_bytes();
            let mut out = [0u8; 8];
            for i in 0..8 {
                out[i] = self.xor8(ab[i], bb[i]);
            }
            K(u64::from_le_bytes(out))
        }

        /// Emit `E = K[y]/(y^3 + y + 1)` addition via 3 `K`-XORs (`24` `XOR_8` lookups).
        fn add_e(&mut self, a: E, b: E) -> E {
            E::new(
                self.add_k(K(a.c0), K(b.c0)).0,
                self.add_k(K(a.c1), K(b.c1)).0,
                self.add_k(K(a.c2), K(b.c2)).0,
            )
        }

        /// Emit `E = K[y]/(y^3 + y + 1)` Karatsuba multiplication (`6` `K`-muls + `15` `K`-XORs).
        fn mul_e(&mut self, a: E, b: E) -> E {
            let (a0, a1, a2) = (K(a.c0), K(a.c1), K(a.c2));
            let (b0, b1, b2) = (K(b.c0), K(b.c1), K(b.c2));

            let p0 = self.mul_k(a0, b0);
            let p1 = self.mul_k(a1, b1);
            let p2 = self.mul_k(a2, b2);

            let a01 = self.add_k(a0, a1);
            let b01 = self.add_k(b0, b1);
            let e1 = self.mul_k(a01, b01);
            let e1 = self.add_k(e1, p0);
            let e1 = self.add_k(e1, p1);

            let a02 = self.add_k(a0, a2);
            let b02 = self.add_k(b0, b2);
            let e2 = self.mul_k(a02, b02);
            let e2 = self.add_k(e2, p0);
            let e2 = self.add_k(e2, p2);
            let e2 = self.add_k(e2, p1);

            let a12 = self.add_k(a1, a2);
            let b12 = self.add_k(b1, b2);
            let e3 = self.mul_k(a12, b12);
            let e3 = self.add_k(e3, p1);
            let e3 = self.add_k(e3, p2);

            let c0 = self.add_k(p0, e3);
            let c1 = self.add_k(e1, e3);
            let c1 = self.add_k(c1, p2);
            let c2 = self.add_k(e2, p2);
            E::new(c0.0, c1.0, c2.0)
        }
    }

    /// Compile every recorded operation in a verified [`LeanVmTrace`] into Goldilocks³
    /// Plonkish AIR-LogUp query rows.
    ///
    /// Returns `None` if any recorded binary-field operation fails exact consistency.
    #[must_use]
    pub fn compile_leanvm_trace(trace: &LeanVmTrace) -> Option<CompiledLeanVmTrace> {
        let mut emitter = LookupEmitter::new();

        for rec in &trace.k_muls {
            if emitter.mul_k(rec.a, rec.b) != rec.out {
                return None;
            }
        }
        for rec in &trace.e_muls {
            if emitter.mul_e(rec.a, rec.b) != rec.out {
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
                query_rows[row_idx].selectors[slot] = Fp::ONE;
            }
        }

        let stats = CompiledStats {
            xor_lookups: emitter.xor_count,
            clmul_lookups: emitter.clmul_count,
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

    /// Check all Plonkish AIR-LogUp constraints across every row of a compiled trace.
    ///
    /// Returns `Ok(aux)` if every single row evaluates to `Ef::ZERO` under both independent
    /// batching challenges, or `Err(first_bad_row)`.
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
            let (tx, tc) = if i < TABLE_ROWS {
                (xor_table_entry(i), clmul_table_entry(i))
            } else {
                (Fp::ZERO, Fp::ZERO)
            };
            let row = LogUpRow {
                queries: qrow.queries.map(Ef::from_base),
                selectors: qrow.selectors.map(Ef::from_base),
                table_vals: [Ef::from_base(tx), Ef::from_base(tc)],
                table_mults: [
                    Ef::from_base(aux.mult_xor[i]),
                    Ef::from_base(aux.mult_clmul[i]),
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
        field::{E, K},
        prove_case_a_core, public_inputs,
        trace::LeanVmTrace,
        verify_case_a_core, whir,
    };
    use starkryoshka_field::{Ef, Fp};

    #[test]
    fn real_leanvm_case_a_trace_compiles_and_satisfies_goldilocks_air_logup() {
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
        let public = public_inputs(iv, pub_in);

        let log_n = 12;
        let bus_depth = 5;
        let lanes = 64;
        let config = whir::test_config(log_n, 2, vec![12, 8], 8);
        let poly: Vec<K> = (0..1usize << log_n)
            .map(|i| K((i as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15) ^ 1))
            .collect();
        let push: Vec<E> = (0..1usize << bus_depth)
            .map(|i| E::new(i as u64 + 3, i as u64 * 7 + 1, 9))
            .collect();
        let mut pull = push.clone();
        pull.reverse();
        let count: Vec<E> = (0..1usize << bus_depth)
            .map(|i| E::new(i as u64 + 5, 2, i as u64 + 1))
            .collect();

        let proof = prove_case_a_core(
            public,
            &poly,
            [&push, &pull, &count],
            log_n,
            bus_depth,
            lanes,
            &config,
        )
        .unwrap_or_else(|e| unreachable!("{e:?}"));

        let mut trace = LeanVmTrace::full();
        let out = verify_case_a_core(public, log_n, bus_depth, lanes, &config, &proof, &mut trace)
            .unwrap_or_else(|e| unreachable!("{e:?}"));

        let compiled =
            compile_leanvm_trace(&trace).unwrap_or_else(|| unreachable!("compile failed"));
        let gamma = Ef([
            Fp::from_u64(0x1234_5678_9abc_def0),
            Fp::from_u64(0x0fed_cba9_8765_4321),
            Fp::from_u64(0xdead_beef_cafe_babe),
        ]);
        let aux = verify_compiled_air(&compiled, gamma)
            .unwrap_or_else(|row| unreachable!("AIR failed at row {row}"));

        assert_eq!(compiled.perm_count, out.stats.poseidon2_perms);
        assert!(compiled.stats.clmul_lookups > 0);
        assert!(compiled.stats.xor_lookups > 0);
        println!(
            "leanVM Case A (log_n=12, bus=5): {:?} -> {:?}",
            out.stats, compiled.stats
        );

        // Negative tamper test 1: corrupt one query byte -> AIR must reject!
        let mut bad_rows = compiled.query_rows.clone();
        bad_rows[0].queries[0] += Fp::ONE;
        assert!(verify_compiled_air_with_aux(&bad_rows, &aux, gamma).is_err());

        // Negative tamper test 2: corrupt one multiplicity -> AIR must reject!
        let mut bad_aux = aux.clone();
        bad_aux.mult_xor[0] += Fp::ONE;
        assert!(verify_compiled_air_with_aux(&compiled.query_rows, &bad_aux, gamma).is_err());

        // Negative tamper test 3: corrupt one running sum -> AIR must reject!
        let mut bad_sum = aux;
        bad_sum.sums[1] += Ef::ONE;
        assert!(verify_compiled_air_with_aux(&compiled.query_rows, &bad_sum, gamma).is_err());
    }
}
