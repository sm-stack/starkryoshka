//! Synthetic 4096-row gate and lookup reductions sharing one production n16 opening.
use super::{Digest, Fixture, K, Result, WrapMode, fs, gkr::gates, words};
use starkryoshka_field::Ef;
use starkryoshka_gkr::{Config, GkrVerifier, Statement};
use starkryoshka_transcript::Transcript;
use starkryoshka_whir::{Claim, LinearClaim, Statement as Opening, WhirVerifier};
use starkryoshka_wrapper_core::{SetupMode, n16};
use std::path::{Path, PathBuf};

const N: u8 = 12;
const ROWS: usize = 1 << N;
const OFFSET: usize = 15 * ROWS + 3;
type V = GkrVerifier<K>;

fn config(mode: WrapMode, setup: SetupMode, roots: [Digest; 2]) -> Result<Config> {
    let params = setup.param_digest::<K>(mode, [0; 32])?;
    let t = Transcript::<K>::init_with_mode(0, 0, mode as u8, params, roots[1], &roots[0])?;
    Ok(Config {
        n: N,
        mode,
        context: t.state(),
    })
}

struct Inputs {
    context: Digest,
    weights: Vec<Ef>,
    value: Ef,
    points: [Vec<Ef>; 5],
    values: [Ef; 5],
    fixed: Ef,
}

impl Inputs {
    fn reduce(c: Config, setup: SetupMode, zero: &[u8], lookup: &[u8]) -> Result<Self> {
        let z = V::verify_zerocheck(c, gates(), zero)?;
        let l = V::verify_logup_gkr(c, lookup)?;
        let len = Statement::Gates(gates()).mask_len(N, c.mode)?
            + Statement::Lookup.mask_len(N, c.mode)?;
        let mut weights = vec![Ef::ZERO; len];
        let batch = V::batch_reductions(
            c.mode,
            &[&z, &l],
            if len == 0 { 0 } else { OFFSET },
            &mut weights,
        )?;
        let context = batch.context;
        let value = batch.linear.map_or(Ef::ZERO, |m| m.value);
        if len == 0 {
            // Exercise public linear claims on five reserved zero slots too.
            weights.extend((1..=5).map(Ef::from_u64));
        }
        let points = [
            (z.point(), 0),
            (z.point(), 1),
            (z.point(), 2),
            (l.point(), 3),
            (l.point(), 1),
        ]
        .map(|(r, col)| {
            let mut point = r.to_vec();
            point.extend((0..4).map(|j| Ef::from_u64((col >> j) & 1u64)));
            point
        });
        let mut fixed = l.values()[1];
        if setup == SetupMode::DirectEval {
            let identity = l
                .point()
                .iter()
                .rev()
                .fold(Ef::ZERO, |v, &r| v.double() + r);
            if fixed != identity {
                return Err("identity table mismatch".into());
            }
            fixed = Ef::ZERO;
        }
        let values = [
            z.values()[0],
            z.values()[1],
            z.values()[2],
            l.values()[0],
            l.values()[2],
        ];
        Ok(Self {
            context,
            weights,
            value,
            points,
            values,
            fixed,
        })
    }
    fn claims(&self) -> [Claim<'_>; 5] {
        core::array::from_fn(|i| Claim {
            point: &self.points[i],
            value: self.values[i],
            setup: if i == 3 { self.fixed } else { Ef::ZERO },
        })
    }
    fn linear(&self) -> LinearClaim<'_> {
        LinearClaim {
            offset: OFFSET,
            weights: &self.weights,
            value: self.value,
        }
    }
}

fn path(name: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join(format!("../../contracts/test/fixtures/unified-{name}.json"))
}
const CASES: [(&str, WrapMode, SetupMode); 4] = [
    ("single", WrapMode::NonZk, SetupMode::DirectEval),
    ("single-private", WrapMode::Zk, SetupMode::DirectEval),
    ("dual", WrapMode::NonZk, SetupMode::CommittedTree),
    ("dual-private", WrapMode::Zk, SetupMode::CommittedTree),
];

#[cfg(feature = "prover")]
pub fn emit(filter: Option<&str>) -> Result<()> {
    use super::encoded;
    use starkryoshka_field::Fp;
    use starkryoshka_gkr::{logup, zerocheck};
    use starkryoshka_whir::Committed;
    if filter.is_some_and(|key| !CASES.iter().any(|case| case.0 == key)) {
        return Err("unknown unified fixture".into());
    }
    let table: Vec<_> = (0..4096).map(Fp::from_u64).collect();
    let query: Vec<_> = table.iter().rev().copied().collect();
    let product: Vec<_> = table.iter().zip(&query).map(|(&x, &y)| x * y).collect();
    let ones = vec![Fp::ONE; ROWS];
    let lift = |v: &[Fp]| -> Vec<Ef> { v.iter().copied().map(Ef::from_base).collect() };
    let (ext_table, ext_query, ext_product, ext_ones) =
        (lift(&table), lift(&query), lift(&product), lift(&ones));
    let mut fixed = vec![Fp::ZERO; 16 * ROWS];
    fixed[3 * ROWS..4 * ROWS].copy_from_slice(&table);
    // Nonzero setup on the reserved witness block exercises alpha batching.
    fixed[15 * ROWS..].copy_from_slice(&table);
    for (name, mode, setup) in CASES {
        if filter.is_some_and(|key| key != name) {
            continue;
        }
        let mut witness = vec![Fp::ZERO; 16 * ROWS];
        for (col, data) in witness
            .as_chunks_mut::<ROWS>()
            .0
            .iter_mut()
            .zip([&table, &query, &product, &ones])
        {
            col.copy_from_slice(data);
        }
        let z = Statement::Gates(gates());
        let gate_len = z.mask_len(N, mode)?;
        let lookup_len = Statement::Lookup.mask_len(N, mode)?;
        let (gate_slots, lookup_slots) =
            witness[OFFSET..OFFSET + gate_len + lookup_len].split_at_mut(gate_len);
        let zm = z.pack_masks(N, mode, gate_slots)?;
        let lm = Statement::Lookup.pack_masks(N, mode, lookup_slots)?;
        let p = setup.schedule(n16(mode, true));
        let oracle =
            Committed::<K>::new(p, &witness, (p.batch_size == 2).then_some(fixed.as_slice()))?;
        let (witness_root, setup_root) = oracle.roots();
        let roots = [witness_root, setup_root];
        let frontier = oracle.frontier()?.unwrap_or_default();
        let c = config(mode, setup, roots)?;
        let zero = zerocheck::prove::<K>(c, gates(), &[&ext_table, &ext_query, &ext_product], zm)?
            .encode();
        let lookup = logup::prove::<K>(c, &ext_ones, &ext_table, &ext_query, lm)?.encode();
        let inputs = Inputs::reduce(c, setup, &zero, &lookup)?;
        let proof = oracle
            .prove_batch(inputs.context, &inputs.claims(), Some(inputs.linear()))?
            .encode();
        let fixture = Fixture::from([
            ("roots".into(), encoded(roots.as_flattened())),
            ("frontier".into(), encoded(frontier.as_flattened())),
            ("zero".into(), encoded(&zero)),
            ("lookup".into(), encoded(&lookup)),
            ("proof".into(), encoded(&proof)),
        ]);
        verify(name, mode, setup, &fixture)?;
        fs::write(path(name), serde_json::to_string_pretty(&fixture)? + "\n")?;
    }
    Ok(())
}
fn verify(name: &str, mode: WrapMode, setup: SetupMode, f: &Fixture) -> Result<()> {
    let roots: [Digest; 2] = words(f, "roots")?.try_into().map_err(|_| "bad roots")?;
    let frontier = words(f, "frontier")?;
    let read = |key: &str| -> Result<Vec<u8>> {
        Ok(hex::decode(
            f.get(key)
                .and_then(|s| s.strip_prefix("0x"))
                .ok_or("bad fixture")?,
        )?)
    };
    let zero = read("zero")?;
    let lookup = read("lookup")?;
    let proof = read("proof")?;
    let inputs = Inputs::reduce(config(mode, setup, roots)?, setup, &zero, &lookup)?;
    let p = setup.schedule(n16(mode, true));
    let s = Opening {
        context: inputs.context,
        witness_root: roots[0],
        setup_root: roots[1],
        claims: &inputs.claims(),
        linear: Some(inputs.linear()),
    };
    WhirVerifier::<K>::verify(p, s, (!frontier.is_empty()).then_some(&frontier), &proof)?;
    println!(
        "Unified {name} verified (32 + {} + {} + {} = {} bytes)",
        zero.len(),
        lookup.len(),
        proof.len(),
        32 + zero.len() + lookup.len() + proof.len()
    );
    Ok(())
}
pub fn verify_all() -> Result<()> {
    for (name, mode, setup) in CASES {
        verify(
            name,
            mode,
            setup,
            &serde_json::from_slice(&fs::read(path(name))?)?,
        )?;
    }
    Ok(())
}
