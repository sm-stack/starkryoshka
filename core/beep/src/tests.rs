use super::*;

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }
    fn base(&mut self) -> Fp {
        Fp::from_u64(self.next())
    }
    fn ext(&mut self) -> Ef {
        Ef([self.base(), self.base(), self.base()])
    }
}

#[test]
fn eq_powers_matches_table() {
    let mut rng = Rng(1);
    let r: [Ef; FOLD] = core::array::from_fn(|_| rng.ext());
    let z = rng.ext();
    let eq = eq_table(&r);
    let direct: Ef = (0..ROWS).map(|i| eq[i] * z.pow(i as u64)).sum();
    assert_eq!(direct, eq_powers(&r, z));
}

#[cfg(feature = "prover")]
mod prover {
    use super::*;
    use crate::mpe::{Ntt, Scratch, Tree};
    use alloc::{boxed::Box, vec, vec::Vec};
    use starkryoshka_transcript::{Keccak256Hasher as K, Transcript};

    #[test]
    fn sibling_count_matches_tree() -> core::result::Result<(), Box<dyn core::error::Error>> {
        let leaves: alloc::vec::Vec<[u8; 32]> = (0..64u8).map(|i| [i; 32]).collect();
        let tree = starkryoshka_merkle::MerkleTree::<K>::from_leaf_digests(0, &leaves)?;
        for set in [&[0u64][..], &[0, 1], &[3, 9, 10, 11, 40], &[5, 6, 7, 8, 63]] {
            assert_eq!(tree.open_multi(set)?.len(), sibling_count(6, set));
        }
        Ok(())
    }

    #[test]
    fn ntt_round_trip() -> Result<()> {
        let ntt = Ntt::new(6)?;
        let mut rng = Rng(2);
        let x: Vec<Fp> = (0..64).map(|_| rng.base()).collect();
        let mut y = x.clone();
        ntt.forward(&mut y);
        ntt.inverse(&mut y);
        let inv = Fp::HALF.pow(6);
        assert!(x.iter().zip(&y).all(|(a, b)| *a == *b * inv));
        Ok(())
    }

    #[test]
    fn multipoint_matches_horner() -> Result<()> {
        let mut rng = Rng(3);
        for log in [1u32, 2, 3, 4, 5, 6, 7, 10] {
            let n = 1usize << log;
            let ntt = Ntt::new(log + 1)?;
            let points: Vec<Fp> = (0..n).map(|_| rng.base()).collect();
            let tree = Tree::new(&ntt, points.clone());
            let polys = 3;
            let mut scratch = Scratch::new(n, polys);
            let fs: Vec<Vec<Fp>> = (0..polys)
                .map(|_| (0..n).map(|_| rng.base()).collect())
                .collect();
            let revs: Vec<Vec<Fp>> = fs.iter().map(|f| Tree::reversed(&ntt, f)).collect();
            let mut outs = vec![vec![Fp::ZERO; n]; polys];
            tree.eval(&ntt, &revs, &mut outs, &mut scratch);
            for (f, out) in fs.iter().zip(&outs) {
                for (x, v) in points.iter().zip(out) {
                    let h = f.iter().rev().fold(Fp::ZERO, |acc, &c| acc * *x + c);
                    assert_eq!(h, *v, "log {log}");
                }
            }
        }
        Ok(())
    }

    fn fold_dense(weights: &[Ef], coins: &[Ef; COINS], poly: &[Ef; FINAL]) -> Ef {
        let mut lo = [Ef::ZERO; FOLD];
        let mut hi = [Ef::ZERO; FOLD];
        lo.copy_from_slice(&coins[..FOLD]);
        hi.copy_from_slice(&coins[FOLD..]);
        let (e0, e1) = (eq_table(&lo), eq_table(&hi));
        weights
            .iter()
            .enumerate()
            .map(|(t, &w)| w * e0[t % ROWS] * e1[(t / ROWS) % ROWS] * poly[t >> COINS])
            .sum()
    }

    fn transcript() -> Result<Transcript<K>> {
        Ok(Transcript::<K>::init_with_mode(
            0,
            0,
            0,
            [7; 32],
            [0; 32],
            b"beep/test",
        )?)
    }

    struct Case {
        params: Params,
        weights: Vec<Ef>,
        claim: Ef,
        root: [u8; 32],
        deep: alloc::vec::Vec<u8>,
        proof: alloc::vec::Vec<u8>,
    }

    fn prove(params: Params, seed: u64) -> Result<Case> {
        let mut rng = Rng(seed);
        let table: Vec<Fp> = (0..SIZE).map(|_| rng.base()).collect();
        let weights: Vec<Ef> = (0..SIZE).map(|_| rng.ext()).collect();
        let claim: Ef = table.iter().zip(&weights).map(|(&x, &w)| w * x).sum();
        let c = Committed::<K>::new(params, &table)?;
        let mut t = transcript()?;
        t.absorb_digest(b"root", 0, &c.root())?;
        let (deep, deep_bytes) = c.deep(&mut t)?;
        t.challenge_field(b"caller", 0)?;
        let proof = c.open(&mut t, &deep, &weights, claim)?;
        Ok(Case {
            params,
            weights,
            claim,
            root: c.root(),
            deep: deep_bytes,
            proof,
        })
    }

    fn check(case: &Case, deep: &[u8], proof: &[u8], claim: Ef) -> Result<()> {
        let mut t = transcript()?;
        t.absorb_digest(b"root", 0, &case.root)?;
        let bytes: &[u8; DEEP_BYTES] = deep.try_into().map_err(|_| Error::Encoding)?;
        let d = read_deep(&mut t, bytes)?;
        t.challenge_field(b"caller", 0)?;
        verify(
            &case.params,
            &mut t,
            &case.root,
            &d,
            claim,
            proof,
            |coins, poly| Ok(fold_dense(&case.weights, coins, poly)),
        )
    }

    #[test]
    fn folded_terminal_binds_both_rounds() -> Result<()> {
        let mut rng = Rng(331);
        let table: Vec<Fp> = (0..SIZE).map(|_| rng.base()).collect();
        let weights: Vec<Ef> = (0..SIZE).map(|_| rng.ext()).collect();
        let claim: Ef = table.iter().zip(&weights).map(|(&x, &w)| w * x).sum();
        let comm = Committed::<K>::new(Params::TEST, &table)?;
        let mut t = transcript()?;
        t.absorb_digest(b"root", 0, &comm.root())?;
        let (deep, _) = comm.deep(&mut t)?;
        let before = t.fork();
        let mut bytes = comm.open_folded(&mut t, &deep, &weights, claim)?;
        let check = |proof: &[u8], claim: Ef| {
            crate::verify_folded::<K, FOLD, COINS>(
                &Params::TEST,
                &mut before.fork(),
                &comm.root(),
                &deep,
                claim,
                proof,
                |coins, eq| Ok(fold_dense(&weights, coins, eq)),
            )
        };
        check(&bytes, claim)?;
        assert!(check(&bytes, claim + Ef::ONE).is_err());
        let start = bytes.len() - 7 * 48;
        assert!(check(&bytes[..start], claim).is_err());
        for i in (start..bytes.len()).step_by(24) {
            bytes[i + 23] ^= 1;
            assert!(check(&bytes, claim).is_err());
            bytes[i + 23] ^= 1;
        }
        bytes.push(0);
        assert!(check(&bytes, claim).is_err());
        Ok(())
    }

    /// A forger proves a different table's claim with challenges bound to
    /// the honest root: the round-0 openings do not authenticate.
    #[test]
    fn foreign_table_under_honest_root_is_rejected() -> Result<()> {
        let case = prove(Params::TEST, 13)?;
        let mut rng = Rng(14);
        let forged: Vec<Fp> = (0..SIZE).map(|_| rng.base()).collect();
        let claim: Ef = forged.iter().zip(&case.weights).map(|(&x, &w)| w * x).sum();
        let c = Committed::<K>::new(case.params, &forged)?;
        let mut t = transcript()?;
        t.absorb_digest(b"root", 0, &case.root)?;
        let (deep, deep_bytes) = c.deep(&mut t)?;
        t.challenge_field(b"caller", 0)?;
        let proof = c.open(&mut t, &deep, &case.weights, claim)?;
        assert!(matches!(
            check(&case, &deep_bytes, &proof, claim),
            Err(Error::Merkle(_))
        ));
        Ok(())
    }

    /// The same proof does not verify a different functional.
    #[test]
    fn other_weights_are_rejected() -> Result<()> {
        let case = prove(Params::TEST, 15)?;
        let mut other = case.weights.clone();
        other[SIZE - 1] += Ef::ONE;
        let mut t = transcript()?;
        t.absorb_digest(b"root", 0, &case.root)?;
        let bytes: &[u8; DEEP_BYTES] = case
            .deep
            .as_slice()
            .try_into()
            .map_err(|_| Error::Encoding)?;
        let d = read_deep(&mut t, bytes)?;
        t.challenge_field(b"caller", 0)?;
        let r = verify(
            &case.params,
            &mut t,
            &case.root,
            &d,
            case.claim,
            &case.proof,
            |coins, poly| Ok(fold_dense(&other, coins, poly)),
        );
        assert_eq!(r, Err(Error::Rejected));
        Ok(())
    }

    #[test]
    fn complete_and_sound_on_mutation() -> Result<()> {
        let case = prove(Params::TEST, 11)?;
        check(&case, &case.deep, &case.proof, case.claim)?;
        assert!(check(&case, &case.deep, &case.proof, case.claim + Ef::ONE).is_err());
        let mut deep = case.deep.clone();
        deep[5] ^= 1;
        assert!(check(&case, &deep, &case.proof, case.claim).is_err());
        let mut step = 1;
        let mut i = 0;
        while i < case.proof.len() {
            let mut bad = case.proof.clone();
            bad[i] ^= 0x40;
            assert!(
                check(&case, &case.deep, &bad, case.claim).is_err(),
                "accepted flip at {i}"
            );
            i += step;
            step = step * 3 / 2 + 1;
        }
        let mut long = case.proof.clone();
        long.push(0);
        assert!(check(&case, &case.deep, &long, case.claim).is_err());
        assert!(
            check(
                &case,
                &case.deep,
                &case.proof[..case.proof.len() - 1],
                case.claim
            )
            .is_err()
        );
        Ok(())
    }

    #[test]
    fn false_claim_is_refused_by_the_prover() -> Result<()> {
        let mut rng = Rng(5);
        let table: Vec<Fp> = (0..SIZE).map(|_| rng.base()).collect();
        let weights: Vec<Ef> = (0..SIZE).map(|_| rng.ext()).collect();
        let c = Committed::<K>::new(Params::TEST, &table)?;
        let mut t = transcript()?;
        let (deep, _) = c.deep(&mut t)?;
        assert_eq!(
            c.open(&mut t, &deep, &weights, Ef::ONE).err(),
            Some(Error::Rejected)
        );
        Ok(())
    }

    /// The `2^18` table: 64 round-0 rows, six round-0 coins.
    mod rows64 {
        use super::*;
        const K0: usize = 6;
        const C: usize = K0 + FOLD;
        const N: usize = WIDTH0 << K0;

        fn fold_dense(weights: &[Ef], coins: &[Ef; C], poly: &[Ef; FINAL]) -> Ef {
            let mut e = vec![Ef::ZERO; 1 << C];
            eq_fill(coins, &mut e);
            weights
                .iter()
                .enumerate()
                .map(|(t, &w)| w * e[t % (1 << C)] * poly[t >> C])
                .sum()
        }

        struct Case {
            params: Params,
            weights: Vec<Ef>,
            claim: Ef,
            root: [u8; 32],
            deep: Vec<u8>,
            proof: Vec<u8>,
        }

        fn prove(
            params: Params,
            table: &[Fp],
            weights: Vec<Ef>,
            root: Option<[u8; 32]>,
        ) -> Result<Case> {
            let claim: Ef = table.iter().zip(&weights).map(|(&x, &w)| w * x).sum();
            let c = Committed::<K, K0>::new(params, table)?;
            let root = root.unwrap_or(c.root());
            let mut t = transcript()?;
            t.absorb_digest(b"root", 0, &root)?;
            let (deep, deep_bytes) = c.deep(&mut t)?;
            t.challenge_field(b"caller", 0)?;
            let proof = c.open(&mut t, &deep, &weights, claim)?;
            Ok(Case {
                params,
                weights,
                claim,
                root,
                deep: deep_bytes,
                proof,
            })
        }

        fn random(seed: u64) -> (Vec<Fp>, Vec<Ef>) {
            let mut rng = Rng(seed);
            let table = (0..N).map(|_| rng.base()).collect();
            let weights = (0..N).map(|_| rng.ext()).collect();
            (table, weights)
        }

        fn check(case: &Case, weights: &[Ef], proof: &[u8], claim: Ef) -> Result<()> {
            let mut t = transcript()?;
            t.absorb_digest(b"root", 0, &case.root)?;
            let bytes: &[u8; DEEP_BYTES] = case
                .deep
                .as_slice()
                .try_into()
                .map_err(|_| Error::Encoding)?;
            let d = read_deep_rows::<K, K0>(&mut t, bytes)?;
            t.challenge_field(b"caller", 0)?;
            verify_rows(
                &case.params,
                &mut t,
                &case.root,
                &d,
                claim,
                proof,
                |coins, poly| Ok(fold_dense(weights, coins, poly)),
            )
        }

        #[test]
        fn complete_and_sound_on_mutation() -> Result<()> {
            let (table, weights) = random(21);
            let case = prove(Params::TEST, &table, weights, None)?;
            check(&case, &case.weights, &case.proof, case.claim)?;
            assert!(check(&case, &case.weights, &case.proof, case.claim + Ef::ONE).is_err());
            let mut other = case.weights.clone();
            other[N - 1] += Ef::ONE;
            assert_eq!(
                check(&case, &other, &case.proof, case.claim),
                Err(Error::Rejected)
            );
            let mut step = 1;
            let mut i = 0;
            while i < case.proof.len() {
                let mut bad = case.proof.clone();
                bad[i] ^= 0x40;
                assert!(
                    check(&case, &case.weights, &bad, case.claim).is_err(),
                    "flip at {i}"
                );
                i += step;
                step = step * 3 / 2 + 1;
            }
            let mut long = case.proof.clone();
            long.push(0);
            assert!(check(&case, &case.weights, &long, case.claim).is_err());
            Ok(())
        }

        /// A reachable length target changes the last nonce and nothing
        /// before it. An unreachable one falls back to new round-0 nonces
        /// and returns the shortest opening. The verifier accepts both.
        #[test]
        fn a_length_target_moves_the_last_nonce_first() -> Result<()> {
            let (table, weights) = random(27);
            let mut case = prove(Params::TEST, &table, weights, None)?;
            let open = |target| {
                let c = Committed::<K, K0>::new(case.params, &table)?;
                let mut t = transcript()?;
                t.absorb_digest(b"root", 0, &case.root)?;
                let (deep, _) = c.deep(&mut t)?;
                t.challenge_field(b"caller", 0)?;
                c.open_within(&mut t, &deep, &case.weights, case.claim, target)
            };
            assert_eq!(open(case.proof.len())?, case.proof);
            // One byte shorter: another nonce of the last round suffices.
            let shorter = open(case.proof.len() - 1)?;
            assert!(shorter.len() < case.proof.len());
            let same = shorter
                .iter()
                .zip(&case.proof)
                .take_while(|(a, b)| a == b)
                .count();
            assert!(same > case.proof.len() / 2);
            check(&case, &case.weights, &shorter, case.claim)?;
            // Nothing meets a target of zero: the shortest of all attempts.
            let best = open(0)?;
            assert!(best.len() <= shorter.len());
            assert_eq!(open(best.len())?.len(), best.len());
            case.proof = best;
            check(&case, &case.weights, &case.proof, case.claim)
        }

        /// Leaves of 64 rows, one more round-0 message than the `2^17` table.
        #[test]
        fn proof_is_longer_by_the_extra_rows() -> Result<()> {
            let (table, weights) = random(22);
            let big = prove(Params::TEST, &table, weights, None)?;
            let small = super::prove(Params::TEST, 23)?;
            assert!(big.proof.len() > small.proof.len());
            Ok(())
        }

        #[test]
        fn foreign_table_under_honest_root_is_rejected() -> Result<()> {
            let (table, weights) = random(24);
            let honest = prove(Params::TEST, &table, weights.clone(), None)?;
            let (forged, _) = random(25);
            let case = prove(Params::TEST, &forged, weights, Some(honest.root))?;
            assert!(matches!(
                check(&case, &case.weights, &case.proof, case.claim),
                Err(Error::Merkle(_))
            ));
            Ok(())
        }

        #[test]
        fn the_seventeen_variable_table_is_refused() {
            let (table, _) = random(26);
            assert!(Committed::<K, K0>::new(Params::TEST, &table[..N / 2]).is_err());
        }
    }

    #[test]
    #[cfg_attr(debug_assertions, ignore = "hashes six million points")]
    fn production_domains_have_distinct_points() {
        for (round, log) in [(0u8, 22u32), (1, 21)] {
            let mut v: Vec<u64> = (0..1u64 << log).map(|i| point(round, i).as_u64()).collect();
            v.sort_unstable();
            assert!(v.windows(2).all(|w| w[0] != w[1]), "round {round}");
            assert!(
                v.last().is_some_and(|&w| w < 1 << 63),
                "round {round}: 63-bit points"
            );
        }
    }
}

/// Maximal products overflow 128 bits, so the carries must be counted.
#[cfg(feature = "prover")]
#[test]
fn independent_products_match_horner() {
    use crate::prover::{dot, leaf0, rows_at};
    let max = Fp::MINUS_ONE;
    let mixed = (0..WIDTH0 as u64).map(|i| Fp::from_u64(i.wrapping_mul(0x9e37_79b9_7f4a_7c15)));
    let rows = [vec![max; WIDTH0], vec![Fp::ZERO; WIDTH0], mixed.collect()];
    let powers = vec![[max; 2]; WIDTH0];
    assert_eq!(dot(&rows[0], &powers), [Fp::from_u64(WIDTH0 as u64); 2]);
    for x in [Fp::ZERO, Fp::ONE, max, Fp::from_u64(0xffff_ffff), Fp::TWO] {
        let expected = |row: &Vec<Fp>| row.iter().rev().fold(Fp::ZERO, |v, &c| v * x + c);
        assert_eq!(leaf0(&rows, x), rows.each_ref().map(expected));
        let x = Ef([x, max, Fp::TWO]);
        let expected = |row: &Vec<Fp>| row.iter().rev().fold(Ef::ZERO, |v, &c| v * x + c);
        assert_eq!(rows_at(&rows, x), rows.each_ref().map(expected));
    }
}
