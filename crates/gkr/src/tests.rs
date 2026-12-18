use super::*;
use starkryoshka_transcript::Keccak256Hasher as K;
use zerocheck::{Gates, ONE, Term};

#[derive(Default)]
struct Alternate(K);
impl Hasher for Alternate {
    fn update(&mut self, bytes: &[u8]) {
        self.0.update(bytes);
    }
    fn finalize(mut self) -> Digest {
        self.0.update(b"alternate");
        self.0.finalize()
    }
}
fn config(n: u8, mode: WrapMode) -> Config {
    Config {
        n,
        mode,
        context: [42; 32],
    }
}
fn masks(c: Config, s: Statement) -> Result<ProverMasks> {
    s.pack_masks(c.n, c.mode, &mut vec![Fp::ZERO; s.mask_len(c.n, c.mode)?])
}
const MODES: [WrapMode; 2] = [WrapMode::NonZk, WrapMode::Zk];

#[test]
fn cube_order() {
    let r = [Fp::TWO, Fp::from_u64(7), Fp::from_u64(9)];
    let v = mle::eq_table(&r);
    for (i, &x) in v.iter().enumerate() {
        let point = [0, 1, 2].map(|j| Fp::from_u64(((i >> j) & 1usize) as u64));
        assert_eq!(x, mle::eq_eval(&r, &point));
        assert_eq!(x, mle::mle_eval(&v, &point));
    }
    assert_eq!(mle::mle_eval(&v, &r), mle::eq_eval(&r, &r));
    assert_eq!(mle::eq_eval(&[], &[]), Fp::ONE);
}
fn check_columns(r: &Reduction, cols: &[&[Fp]]) {
    assert_eq!(r.values().len(), cols.len());
    for (col, &v) in cols.iter().zip(r.values()) {
        assert_eq!(mle::mle_eval(col, r.point()), v);
    }
}
fn products<H: Hasher>(mode: WrapMode) -> Result<()> {
    let c = config(5, mode);
    let first: Vec<_> = (0..32).map(Fp::from_u64).collect();
    let second: Vec<_> = first.iter().map(Fp::square).collect();
    let third: Vec<_> = first.iter().zip(&second).map(|(&a, &b)| a * b).collect();
    let cols = [first.as_slice(), &second, &third];
    for d in [2u8, 3] {
        let factors = &cols[..usize::from(d)];
        let claim = (0..32)
            .map(|i| factors.iter().map(|v| v[i]).product::<Fp>())
            .sum();
        let mut bytes =
            sumcheck::prove::<H>(c, factors, claim, masks(c, Statement::Product(d, claim))?)?
                .encode();
        let result = GkrVerifier::<H>::verify_sumcheck(c, d, claim, &bytes)?;
        check_columns(&result, factors);
        assert!(GkrVerifier::<H>::verify_sumcheck(c, d, claim + Fp::ONE, &bytes).is_err());
        let pos = if mode == WrapMode::Zk { 47 } else { 23 };
        bytes[pos] ^= 1;
        assert!(GkrVerifier::<H>::verify_sumcheck(c, d, claim, &bytes).is_err());
    }
    let term = |gate, left, right, coefficient| Term {
        gate,
        left,
        right,
        coefficient,
    };
    let terms = [
        term(0, 0, 0, Fp::ONE),
        term(0, 1, ONE, Fp::MINUS_ONE),
        term(1, 0, 1, Fp::ONE),
        term(1, 2, ONE, Fp::MINUS_ONE),
    ];
    let gates = Gates {
        width: 3,
        terms: &terms,
    };
    let proof =
        zerocheck::prove::<H>(c, gates, &cols, masks(c, Statement::Gates(gates))?)?.encode();
    let r = GkrVerifier::<H>::verify_zerocheck(c, gates, &proof)?;
    check_columns(&r, &cols);
    assert_eq!(r.claim(0, Some(1))?.setup, r.values()[1]);
    assert!(r.claim(3, None).is_err());
    assert!(
        zerocheck::prove::<H>(
            c,
            gates,
            &[&first, &second, &second],
            masks(c, Statement::Gates(gates))?
        )
        .is_err()
    );
    let mut changed = c;
    changed.context[0] ^= 1;
    assert!(GkrVerifier::<H>::verify_zerocheck(changed, gates, &proof).is_err());
    Ok(())
}
#[test]
fn product_and_batched_gate() -> Result<()> {
    for mode in MODES {
        products::<K>(mode)?;
    }
    Ok(())
}

fn lookup<H: Hasher>(n: u8, mode: WrapMode) -> Result<()> {
    let c = config(n, mode);
    let table: Vec<_> = (0..1 << n).map(Fp::from_u64).collect();
    let multiplicity: Vec<_> = (0..table.len())
        .map(|i| if i % 2 == 0 { Fp::TWO } else { Fp::ZERO })
        .collect();
    let query: Vec<_> = (0..table.len())
        .map(|i| table[2 * i % table.len()])
        .collect();
    let start = std::time::Instant::now();
    let proof = logup::prove::<H>(
        c,
        &multiplicity,
        &table,
        &query,
        masks(c, Statement::Lookup)?,
    )?;
    let time = start.elapsed();
    let depth = usize::from(n);
    let fields = 2 + 4 * (depth + 1) + 3 * depth * (depth + 1) / 2;
    assert_eq!(
        proof.piop_bytes(),
        24 * fields + if mode == WrapMode::Zk { 48 * depth } else { 0 }
    );
    let bytes = proof.encode();
    println!("n{n} {mode:?} lookup prove {time:?}, {} bytes", bytes.len());
    let r = GkrVerifier::<H>::verify_logup_gkr(c, &bytes)?;
    check_columns(&r, &[&multiplicity, &table, &query]);
    assert_eq!(
        r.fraction.ok_or(Error::Shape)?[0],
        lerp(
            r.values()[0],
            Fp::MINUS_ONE,
            r.selector.ok_or(Error::Shape)?
        )
    );
    Ok(())
}
#[test]
fn range_table_12() -> Result<()> {
    for mode in MODES {
        lookup::<K>(12, mode)?;
    }
    Ok(())
}
#[test]
fn range_table_16() -> Result<()> {
    for mode in MODES {
        lookup::<K>(16, mode)?;
    }
    Ok(())
}
#[test]
fn alternate_suite() -> Result<()> {
    for mode in MODES {
        products::<Alternate>(mode)?;
        lookup::<Alternate>(5, mode)?;
    }
    Ok(())
}
#[test]
fn invalid_inputs() -> Result<()> {
    let c = config(2, WrapMode::NonZk);
    let mut table = [Fp::ZERO, Fp::ONE, Fp::TWO, Fp::MINUS_ONE];
    let mut query = table;
    query[0] = Fp::from_u64(4);
    assert!(matches!(
        logup::prove::<K>(
            c,
            &[Fp::ONE; 4],
            &table,
            &query,
            masks(c, Statement::Lookup)?
        ),
        Err(Error::Relation)
    ));
    assert!(matches!(
        logup::prove::<K>(
            c,
            &[Fp::TWO; 4],
            &table,
            &table,
            masks(c, Statement::Lookup)?
        ),
        Err(Error::Relation)
    ));
    let mut st = Session::<K>::new(c, 3, 3)?;
    table[0] = st.t.challenge_field(b"gamma", 0)?;
    assert!(matches!(
        logup::prove::<K>(
            c,
            &[Fp::ONE; 4],
            &table,
            &table,
            masks(c, Statement::Lookup)?
        ),
        Err(Error::Pole)
    ));
    assert!(GkrVerifier::<K>::verify_logup_gkr(config(21, WrapMode::Zk), &[]).is_err());
    assert!(GkrVerifier::<K>::verify_sumcheck(c, 4, Fp::ZERO, &[]).is_err());
    Ok(())
}
#[test]
fn tampering_and_freshness() -> Result<()> {
    let table: Vec<_> = (0..32).map(Fp::from_u64).collect();
    for mode in MODES {
        let c = config(5, mode);
        let prove = || {
            logup::prove::<K>(
                c,
                &[Fp::ONE; 32],
                &table,
                &table,
                masks(c, Statement::Lookup)?,
            )
        };
        let proof = prove()?;
        let mut bytes = proof.encode();
        assert_eq!(bytes == prove()?.encode(), mode == WrapMode::NonZk);
        for pos in [23, 47, 71, 167, bytes.len() - 1] {
            bytes[pos] ^= 1;
            assert!(GkrVerifier::<K>::verify_logup_gkr(c, &bytes).is_err());
            bytes[pos] ^= 1;
        }
        assert!(
            GkrVerifier::<K>::verify_logup_gkr(
                config(5, MODES[usize::from(mode == WrapMode::NonZk)]),
                &bytes
            )
            .is_err()
        );
        assert!(GkrVerifier::<K>::verify_logup_gkr(c, &bytes[..bytes.len() - 1]).is_err());
        bytes.push(0);
        assert!(GkrVerifier::<K>::verify_logup_gkr(c, &bytes).is_err());
        bytes[..24].fill(255);
        assert_eq!(
            GkrVerifier::<K>::verify_logup_gkr(c, &bytes),
            Err(Error::Encoding)
        );
    }
    Ok(())
}

#[test]
fn unified_masks_and_terminals() -> Result<()> {
    type V = GkrVerifier<K>;
    use starkryoshka_whir::{Claim, Committed, Statement as Opening, WhirVerifier};
    let table: Vec<_> = (0..128).map(Fp::from_u64).collect();
    let query: Vec<_> = table.iter().rev().copied().collect();
    let ones = [Fp::ONE; 128];
    for mode in MODES {
        let params = test_schedule(mode);
        let gates = boolean_gate();
        let mut cfg = config(7, mode);
        let mut w = vec![Fp::ZERO; 1024];
        w[..128].copy_from_slice(&ones);
        w[128..256].copy_from_slice(&table);
        w[256..384].copy_from_slice(&query);
        let z = Statement::Gates(gates);
        let l = Statement::Lookup;
        let nz = z.mask_len(7, mode)?;
        let len = nz + l.mask_len(7, mode)?;
        let offset = if mode == WrapMode::Zk { 899 } else { 0 };
        let (gate_slots, lookup_slots) = w[offset..offset + len].split_at_mut(nz);
        let zm = z.pack_masks(7, mode, gate_slots)?;
        let lm = l.pack_masks(7, mode, lookup_slots)?;
        let oracle = Committed::<K>::new(params, &w, None)?;
        let (witness_root, setup_root) = oracle.roots();
        cfg.context = witness_root;
        let zero = zerocheck::prove::<K>(cfg, gates, &[&ones], zm)?.encode();
        let lookup = logup::prove::<K>(cfg, &ones, &table, &query, lm)?.encode();

        let zr = V::decode(cfg, z, &zero)?;
        let lr = V::decode(cfg, l, &lookup)?;
        let mut changed = cfg;
        changed.context[0] ^= 1;
        assert!(V::decode(changed, l, &lookup).is_err());
        let mut buf = vec![Fp::ZERO; len];
        let batch = V::batch_reductions(mode, &[&zr, &lr], offset, &mut buf)?;
        if let Some(linear) = batch.linear {
            assert_eq!(
                linear.value,
                linear
                    .weights
                    .iter()
                    .zip(&w[offset..])
                    .map(|(&x, &y)| x * y)
                    .sum::<Fp>()
            );
            assert!(V::batch_reductions(mode, &[&zr, &lr], offset, &mut []).is_err());
        }
        let points = [
            (zr.point(), 0),
            (lr.point(), 0),
            (lr.point(), 1),
            (lr.point(), 2),
        ]
        .map(|(r, col)| {
            let mut point = r.to_vec();
            point.extend((0..3).map(|i| Fp::from_u64((col >> i) & 1u64)));
            point
        });
        let claims = [0, 1, 2, 3].map(|i| Claim {
            point: &points[i],
            value: if i == 0 {
                zr.values()[0]
            } else {
                lr.values()[i - 1]
            },
            setup: Fp::ZERO,
        });
        let opening = Opening {
            context: batch.context,
            witness_root,
            setup_root,
            claims: &claims,
            linear: batch.linear,
        };
        let proof = oracle
            .prove_batch(batch.context, &claims, batch.linear)?
            .encode();
        WhirVerifier::<K>::verify(params, opening, None, &proof)?;
        let verify = |s| WhirVerifier::<K>::verify(params, s, None, &proof);
        let mut wrong = claims;
        wrong[1].value += Fp::ONE;
        assert!(
            verify(Opening {
                claims: &wrong,
                ..opening
            })
            .is_err()
        );
        if mode == WrapMode::Zk {
            assert!(
                verify(Opening {
                    linear: None,
                    ..opening
                })
                .is_err()
            );
        }
    }
    Ok(())
}

fn boolean_gate() -> Gates<'static> {
    Gates {
        width: 1,
        terms: &[
            Term {
                gate: 0,
                left: 0,
                right: 0,
                coefficient: Fp::ONE,
            },
            Term {
                gate: 0,
                left: 0,
                right: ONE,
                coefficient: Fp::MINUS_ONE,
            },
        ],
    }
}
fn test_schedule(mode: WrapMode) -> starkryoshka_whir::WhirParams<'static> {
    starkryoshka_whir::WhirParams {
        log_degree: 10,
        log_inv_rate: 3,
        folding_factors: &[4, 3],
        domain_shrink: &[1, 1],
        num_queries: &[4, 3],
        grinding_bits_queries: &[8, 8],
        num_ood_samples: &[1],
        batch_size: 1,
        constraint_degree: 3,
        hash_size_bits: 256,
        wrap_mode: mode,
        frontier_depth: 0,
        min_zk_blinding_dof: 183,
    }
}

#[test]
fn sextic_product_and_mixed_gates() -> Result<()> {
    let base: Vec<_> = (1..=16).map(Fp::from_u64).collect();
    let output: Vec<_> = base.iter().map(|x| x.pow_u64(5) + x.square()).collect();
    let columns = [base.as_slice(), &output];
    let gates = Gates {
        width: 2,
        terms: &[
            Term {
                gate: 0,
                left: 0,
                right: zerocheck::POWER5,
                coefficient: Fp::ONE,
            },
            Term {
                gate: 0,
                left: 0,
                right: 0,
                coefficient: Fp::ONE,
            },
            Term {
                gate: 0,
                left: 1,
                right: ONE,
                coefficient: Fp::MINUS_ONE,
            },
        ],
    };
    for mode in MODES {
        let c = config(4, mode);
        let statement = Statement::Gates(gates);
        let private = usize::from(mode == WrapMode::Zk);
        assert_eq!(statement.mask_len(c.n, mode)?, 25 * private);
        let mut proof = zerocheck::prove::<K>(c, gates, &columns, masks(c, statement)?)?.encode();
        assert_eq!(proof.len(), 24 * (24 + 2 + 2 * private));
        check_columns(
            &GkrVerifier::<K>::verify_zerocheck(c, gates, &proof)?,
            &columns,
        );
        for i in 0..6 {
            let pos = 24 * (private + i) + 23;
            proof[pos] ^= 1;
            assert!(GkrVerifier::<K>::verify_zerocheck(c, gates, &proof).is_err());
            proof[pos] ^= 1;
        }
        assert!(zerocheck::prove::<K>(c, gates, &[&base, &base], masks(c, statement)?).is_err());
        let factors = [base.as_slice(); 6];
        let claim = base.iter().map(|x| x.pow_u64(6)).sum();
        let proof =
            sumcheck::prove::<K>(c, &factors, claim, masks(c, Statement::Product(6, claim))?)?
                .encode();
        check_columns(
            &GkrVerifier::<K>::verify_sumcheck(c, 6, claim, &proof)?,
            &factors,
        );
    }
    Ok(())
}
