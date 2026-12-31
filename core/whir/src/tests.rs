use super::*;
use starkryoshka_transcript::Keccak256Hasher as K;

#[derive(Default)]
struct Alternate(K);
impl Hasher for Alternate {
    fn update(&mut self, bytes: &[u8]) {
        self.0.update(bytes);
    }
    fn finalize(mut self) -> Digest {
        self.0.update(b"alternate suite");
        self.0.finalize()
    }
}

// Base-valued points make later messages redundant and fail the rank gate.
fn extension(i: u64) -> Ef {
    Ef([i, i * i + 1, i + 9].map(Fp::from_u64))
}

#[test]
fn expanded_buffers_are_for_the_pinned_dual_openings_only() {
    for p in [
        DUAL_N22,
        DUAL_N25,
        DUAL_N26,
        DUAL_N25_WORK18,
        DUAL_N26_WORK22,
    ] {
        assert_eq!(p.validate_suite(true), Ok(()));
        assert_eq!(p.validate(), Err(Error::Params));
        for changed in [
            WhirParams { batch_size: 1, ..p },
            WhirParams {
                log_inv_rate: 4,
                ..p
            },
            WhirParams {
                grinding_bits_queries: &[0; 5][..p.rounds()],
                ..p
            },
        ] {
            assert_eq!(changed.validate_suite(true), Err(Error::Params));
        }
    }
    let terms = |p: WhirParams| {
        p.rounds() - 1 + p.num_queries.iter().map(|&q| usize::from(q)).sum::<usize>()
    };
    assert_eq!(terms(DUAL_N26), MAX_TERMS);
    assert_eq!(terms(DUAL_N22), 265);
    assert_eq!(terms(DUAL_N25), 207);
    assert_eq!([0, 1, 2, 3].map(|i| DUAL_N25.height(i)), [24, 22, 20, 18]);
    assert_eq!(
        DUAL_N25.log_degree
            - DUAL_N25
                .folding_factors
                .iter()
                .map(|&x| u32::from(x))
                .sum::<u32>(),
        9
    );
}

fn schedule(mode: WrapMode, batch_size: u8, frontier_depth: u8) -> WhirParams<'static> {
    WhirParams {
        log_degree: 10,
        log_inv_rate: 2,
        folding_factors: &[3, 3],
        domain_shrink: &[2, 1],
        num_queries: &[3, 2],
        grinding_bits_queries: &[4, 3],
        num_ood_samples: &[1],
        batch_size,
        constraint_degree: 3,
        hash_size_bits: 256,
        wrap_mode: mode,
        frontier_depth,
        min_zk_blinding_dof: 399,
    }
}
fn exercise<H: Hasher>(params: WhirParams) -> Result<Digest> {
    let table: Vec<_> = (0..1024).map(|i| Fp::from_u64(i * i + 7)).collect();
    let setup: Vec<_> = (0..1024).map(|i| Fp::from_u64(i * 17 + 3)).collect();
    let point: Vec<_> = (2..12).map(extension).collect();
    let fixed = (params.batch_size == 2).then_some(setup.as_slice());
    let claim = Claim {
        point: &point,
        value: evaluate(&table, &point)?,
        setup: if let Some(data) = fixed {
            evaluate(data, &point)?
        } else {
            Ef::ZERO
        },
    };
    let committed = Committed::<H>::new(params, &table, fixed)?;
    let (witness_root, setup_root) = committed.roots();
    let frontier = committed.frontier()?;
    let statement = Statement {
        context: [7; 32],
        setup_root,
        linear: None,
        witness_root,
        claims: &[claim],
    };
    let proof = committed
        .prove(statement.context, statement.claims)?
        .encode();
    let decoded = Proof::decode::<H>(params, statement, frontier.as_deref(), proof.clone())?;
    assert_eq!(decoded.encode(), proof);
    if params.batch_size == 1 && !params.zk() {
        mutations::<H>(params, statement, &proof)?;
    }
    let wrong = Claim {
        value: claim.value + Ef::ONE,
        ..claim
    };
    assert!(
        WhirVerifier::<H>::verify(
            params,
            Statement {
                claims: &[wrong],
                ..statement
            },
            frontier.as_deref(),
            &proof
        )
        .is_err()
    );
    let other = if params.zk() {
        WrapMode::NonZk
    } else {
        WrapMode::Zk
    };
    assert!(
        WhirVerifier::<H>::verify(
            WhirParams {
                wrap_mode: other,
                ..params
            },
            statement,
            frontier.as_deref(),
            &proof
        )
        .is_err()
    );
    if let Some(mut nodes) = frontier {
        nodes[0][0] ^= 1;
        assert!(WhirVerifier::<H>::verify(params, statement, Some(&nodes), &proof).is_err());
    }
    Ok(witness_root)
}

#[test]
fn private_and_public_roundtrips() -> Result<()> {
    for mode in [WrapMode::NonZk, WrapMode::Zk] {
        for (batch, depth) in [(1, 0), (2, 0), (2, 9)] {
            exercise::<K>(schedule(mode, batch, depth))?;
        }
    }
    Ok(())
}
#[test]
fn alternate_suite_and_fresh_masks() -> Result<()> {
    let params = schedule(WrapMode::Zk, 2, 9);
    assert_ne!(
        exercise::<Alternate>(params)?,
        exercise::<Alternate>(params)?
    );
    exercise::<Alternate>(schedule(WrapMode::NonZk, 2, 0))?;
    Ok(())
}
#[test]
fn invalid_schedules() {
    let good = schedule(WrapMode::Zk, 2, 9);
    for bad in [
        WhirParams {
            hash_size_bits: 200,
            ..good
        },
        WhirParams {
            min_zk_blinding_dof: 398,
            ..good
        },
        WhirParams {
            min_zk_blinding_dof: 1025,
            ..good
        },
        WhirParams {
            batch_size: 1,
            ..good
        },
        WhirParams {
            num_ood_samples: &[],
            ..good
        },
        WhirParams {
            grinding_bits_queries: &[8],
            ..good
        },
        WhirParams {
            num_queries: &[0, 2],
            ..good
        },
        WhirParams {
            num_queries: &[65, 2],
            ..good
        },
        WhirParams {
            domain_shrink: &[3, 1],
            ..good
        },
        WhirParams {
            folding_factors: &[6, 1],
            ..good
        },
        WhirParams {
            log_degree: u32::MAX,
            ..good
        },
        WhirParams {
            log_degree: 2,
            ..good
        },
    ] {
        assert_eq!(bad.validate(), Err(Error::Params));
    }
}

// A Boolean point touches one logical entry. The next fold message would
// expose three coordinates protected by a single base-field mask.
#[test]
fn private_boolean_claim_aborts() -> Result<()> {
    let params = schedule(WrapMode::Zk, 1, 0);
    let oracle = Committed::<K>::new(params, &vec![Fp::ONE; 1024], None)?;
    let claim = Claim {
        point: &[Ef::ZERO; 10],
        value: Ef::ONE,
        setup: Ef::ZERO,
    };
    assert_eq!(oracle.prove([0; 32], &[claim]).err(), Some(Error::MaskRank));
    Ok(())
}

fn mutations<H: Hasher>(params: WhirParams, statement: Statement, proof: &[u8]) -> Result<()> {
    let reject = |data: &[u8]| WhirVerifier::<H>::verify(params, statement, None, data);
    // Two fold batches, one root and OOD. Locate the final table by
    // replaying the first transcript to count its canonical siblings.
    let mut st = start::<H>(params, statement, None)?;
    let mut wire = verifier::Reader(proof);
    wire.folds(&mut st, 0, &mut [Ef::ZERO; 3], false)?;
    st.t.absorb_digest(b"root", 1, &wire.word()?)?;
    let _ = ood(&mut st.t, 1, 7, 10)?;
    st.t.absorb_field(b"answer", 1, wire.field()?)?;
    st.t.verify_grinding(0, 4, u64::from_be_bytes(wire.word()?))?;
    let q = Queries::sample(&mut st.t, params, 0)?;
    let sibling = 208 + q.unique * 64;
    let final_start = sibling + 32 * verifier::sibling_count(q.indices(), 9, 0) + 144;
    for offset in [
        23,
        47,
        144,
        199,
        207,
        208,
        sibling,
        final_start + 23,
        proof.len() - 1,
    ] {
        let mut bad = proof.to_vec();
        bad[offset] ^= 1;
        assert!(reject(&bad).is_err(), "offset {offset}");
    }
    let mut bad = proof.to_vec();
    bad[8..16].copy_from_slice(&starkryoshka_field::MODULUS_BE_BYTES);
    assert_eq!(reject(&bad), Err(Error::Encoding));
    assert!(reject(&proof[..proof.len() - 1]).is_err());
    assert_eq!(reject(&[proof, &[0]].concat()), Err(Error::Encoding));
    Ok(())
}

#[test]
fn sparse_batches() -> Result<()> {
    let table: Vec<_> = (0..1024).map(Fp::from_u64).collect();
    let setup = table.clone();
    let offset = 957;
    let point: Vec<_> = (2..12).map(extension).collect();
    let weights: Vec<_> = (1..=67).map(Ef::from_u64).collect();
    let value = weights
        .iter()
        .zip(&table[offset..])
        .map(|(&w, &v)| w * v)
        .sum::<Ef>();
    let linear = LinearClaim {
        offset,
        weights: &weights,
        value,
    };
    for mode in [WrapMode::NonZk, WrapMode::Zk] {
        for (batch, depth) in [(1, 0), (2, 9)] {
            let p = schedule(mode, batch, depth);
            let fixed = (batch == 2).then_some(setup.as_slice());
            let oracle = Committed::<K>::new(p, &table, fixed)?;
            let (witness_root, setup_root) = oracle.roots();
            let frontier = oracle.frontier()?;
            let claims = [Claim {
                point: &point,
                value: evaluate(&table, &point)?,
                setup: if batch == 2 {
                    evaluate(&setup, &point)?
                } else {
                    Ef::ZERO
                },
            }];
            let s = Statement {
                context: [1; 32],
                witness_root,
                setup_root,
                claims: &claims,
                linear: Some(linear),
            };
            let wire = oracle.prove_batch(s.context, s.claims, s.linear)?.encode();
            if batch == 2 {
                assert_eq!(wire[..24], value.to_be_bytes());
                let mut bad = wire.clone();
                bad[23] ^= 1;
                assert!(WhirVerifier::<K>::verify(p, s, frontier.as_deref(), &bad).is_err());
            }
            let verify = |l| {
                WhirVerifier::<K>::verify(
                    p,
                    Statement { linear: l, ..s },
                    frontier.as_deref(),
                    &wire,
                )
            };
            verify(Some(linear))?;
            assert!(verify(None).is_err());
            let mut wrong = weights.clone();
            wrong[1] = Ef::from_u64(3);
            let mut changed = value.to_be_bytes();
            changed[23] ^= 1;
            for bad in [
                LinearClaim {
                    offset: offset ^ 1,
                    ..linear
                },
                LinearClaim {
                    weights: &wrong,
                    ..linear
                },
                LinearClaim {
                    value: Ef::from_be_bytes(&changed).ok_or(Error::Claim)?,
                    ..linear
                },
            ] {
                assert!(verify(Some(bad)).is_err());
            }
            for bad in [
                LinearClaim {
                    offset: usize::MAX,
                    ..linear
                },
                LinearClaim {
                    offset: offset + 1,
                    ..linear
                },
                LinearClaim {
                    weights: &[],
                    ..linear
                },
            ] {
                assert_eq!(verify(Some(bad)), Err(Error::Claim));
            }
            let other = schedule(mode, 3 - batch, 0);
            assert!(WhirVerifier::<K>::verify(other, s, None, &wire).is_err());
        }
    }
    Ok(())
}

#[test]
fn direct_projection_and_unit_are_both_bound() -> Result<()> {
    let p = schedule(WrapMode::NonZk, 1, 0);
    let table: Vec<_> = (1..=1024).map(Fp::from_u64).collect();
    let mut weights = vec![Ef::ZERO; table.len()];
    weights[1023] = Ef::ONE;
    let oracle = Committed::<K>::new(p, &table, None)?;
    let root = oracle.roots().0;
    let value = Ef::from_base(table[1023]);
    let context = [91; 32];
    let proof = oracle.prove_direct(context, &weights, value)?.encode();
    // The last slot has all low and high coordinate bits set.
    let verify = |claim, error| {
        WhirVerifier::<K>::verify_direct(p, context, root, claim, &proof, |coins, poly| {
            Ok(coins.iter().copied().product::<Ef>() * poly[poly.len() - 1] + error)
        })
    };
    verify(value, Ef::ZERO)?;
    assert!(verify(value + Ef::ONE, Ef::ZERO).is_err());
    assert!(verify(value, Ef::ONE).is_err());
    let mut wrong = table;
    wrong[0] = Fp::ZERO;
    assert!(matches!(
        Committed::<K>::new(p, &wrong, None)?.prove_direct(context, &weights, value),
        Err(Error::Claim)
    ));
    Ok(())
}

#[test]
fn terminal_prefix_is_canonical() -> Result<()> {
    let p = schedule(WrapMode::NonZk, 1, 0);
    let context = [42; 32];
    let mut table = vec![Fp::ZERO; 1024];
    table[0] = Fp::ONE;
    // Six folds leave sixteen blocks. Use the final slot of block seven.
    table[511] = Fp::ONE;
    let weights: Vec<_> = table.iter().copied().map(Ef::from_base).collect();
    let value = Ef::from_u64(2);
    let commit = || Committed::<K>::new(p, &table, None);
    let root = commit()?.roots().0;
    let prove = |n| commit()?.prove_direct_prefix(context, &weights, Ef::ONE, value, n);
    let full = prove(None)?.encode();
    let short = prove(Some(8))?.encode();
    assert_eq!(full.len(), short.len() + 8 * 24);
    let verify = |bytes: &[u8], n| {
        WhirVerifier::<K>::verify_direct_prefix(
            p,
            context,
            root,
            Ef::ONE,
            value,
            bytes,
            n,
            |coins, poly| {
                if poly[8..].iter().any(|&x| x != Ef::ZERO) {
                    return Err(Error::Relation);
                }
                let low: Ef = coins.iter().map(|&x| Ef::ONE - x).product();
                Ok(low * poly[0] + coins.iter().copied().product::<Ef>() * poly[7])
            },
        )
    };
    verify(&short, Some(8))?;
    verify(&full, None)?;
    assert!(verify(&full, Some(8)).is_err());
    assert!(verify(&short, None).is_err());
    for n in [0, 7, 17] {
        assert!(prove(Some(n)).is_err());
        assert!(verify(&short, Some(n)).is_err());
    }
    Ok(())
}
