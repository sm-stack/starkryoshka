extern crate std;
use super::{build::Compiled, *};
use crate::{
    Policy,
    layout::{MAX_CELLS, PORTS},
    proof::late::Key,
    recursion::{complete, late::bridge},
};
use starkryoshka_adapter_common::{PublicInputs, ZkVmId};
use starkryoshka_leanvm_verifier::{sponge, vectors};

#[test]
fn leanvm_bridge_footprint() -> Result<(), crate::RvmError> {
    let root = sponge::digest(
        vectors::OPENING
            .split_first_chunk()
            .ok_or(crate::RvmError::Statement)?
            .0,
    )
    .ok_or(crate::RvmError::Statement)?;
    let key = Key {
        bytecode: root,
        iv: *vectors::GUEST_IV,
        fixed: ([Fp::TWO; 4], Fp::ZERO),
    };
    let public = PublicInputs {
        zkvm_id: ZkVmId::LeanVm,
        program_vkey: key.vk(&LeanVm)?,
        public_values_hash: [0; 32],
    };
    let (_, circuit) = bridge(&LeanVm, &key, public, None)?;
    let policy = Policy::BRIDGE_N22;
    let layout = circuit.required_layout(policy.row_log());
    std::println!(
        "leanVM n25 bridge {layout:?}, rows {} of {}, memory {} of {MAX_CELLS}",
        layout.used_rows(),
        layout.rows(),
        layout.memory * PORTS
    );
    assert_eq!(complete(policy, circuit)?.layout, layout);
    Ok(())
}

fn execution() -> Result<Execution, crate::RvmError> {
    let (head, opening) = vectors::OPENING
        .split_first_chunk()
        .ok_or(crate::RvmError::Statement)?;
    let root = sponge::digest(head).ok_or(crate::RvmError::Statement)?;
    let claims = vectors::claims().ok_or(crate::RvmError::Statement)?;
    Execution::new(vectors::PROOF, &claims, *vectors::GUEST_IV, root, opening)
}
#[test]
fn leanvm_materialized() -> Result<(), crate::RvmError> {
    use starkryoshka_leanvm_verifier::witness;
    let mut exec = execution()?;
    let (head, opening) = vectors::OPENING
        .split_first_chunk()
        .ok_or(crate::RvmError::Statement)?;
    let root = sponge::digest(head).ok_or(crate::RvmError::Statement)?;
    let claims = vectors::claims().ok_or(crate::RvmError::Statement)?;
    let mut wiring = None;
    for synthetic in [false, true] {
        if synthetic {
            exec.w = witness::generate(
                vectors::PROOF,
                &claims,
                vectors::GUEST_IV,
                root,
                opening,
                true,
            )
            .map_err(|_| crate::RvmError::Relation)?;
        }
        let Compiled {
            base: [fixed, main],
            rows: n,
            ..
        } = exec.compile()?;
        drop(main);
        let count = |op: usize| {
            fixed[op * build::HEIGHT..][..n]
                .iter()
                .filter(|&&v| v == Fp::ONE)
                .count()
        };
        let edges = count(WIRE);
        let nodes = |width| {
            exec.w
                .cells
                .iter()
                .filter(|c| c.width == width && c.carries.is_some())
                .count()
        };
        let (e, k) = (nodes(3), nodes(1));
        assert_eq!(count(NODE), 8 * e + 3 * k);
        let other = n - count(NODE) - edges - count(SOURCE) - count(RANGE);
        std::println!("{e} E nodes, {k} K nodes, hash/statement/routing {other}");
        let choice = if 100 * n <= 85 * (1 << 19) { 25 } else { 26 };
        std::println!(
            "materialized synthetic {synthetic}, rows {n}, wiring {edges}, source {}, arithmetic {}, range {}, n{choice}",
            count(SOURCE),
            count(NODE),
            count(RANGE)
        );
        assert_eq!((n, edges, choice), (432_978, 19_024, 25));
        assert!(n <= 1 << (choice - 6));
        if let Some(expected) = &wiring {
            assert!(
                &fixed == expected,
                "synthetic inputs must not change fixed wiring"
            );
        }
        wiring = Some(fixed);
    }
    Ok(())
}

#[test]
#[cfg_attr(debug_assertions, ignore = "n25 wiring commitment, run in release")]
fn second_aggregate_has_registered_wiring() -> Result<(), std::boxed::Box<dyn std::error::Error>> {
    use crate::proof::late::fixed_commitment;
    use starkryoshka_leanvm_verifier::{AggregateClaims, verify_aggregate};
    use starkryoshka_transcript::poseidon2::encode;

    let claims = AggregateClaims::from_bytes(vectors::SECOND_CLAIMS).ok_or("claims")?;
    let golden = vectors::claims().ok_or("golden")?;
    assert_ne!(claims.da_commitment, golden.da_commitment);
    assert_ne!(vectors::SECOND_PROOF, vectors::PROOF);
    verify_aggregate(&vectors::guest()?, &claims, vectors::SECOND_PROOF)?;

    let (head, opening) =
        include_bytes!("../../../../adapters/leanvm-verifier/fixtures/leanvm_second.opening")
            .split_first_chunk()
            .ok_or("opening")?;
    assert_eq!(head, &vectors::OPENING[..32]);
    let root = sponge::digest(head).ok_or("root")?;
    // Execution::new records a fresh graph from this proof and its own
    // two-claim opening, without ever tracing the golden proof here.
    let exec = Execution::new(
        vectors::SECOND_PROOF,
        &claims,
        *vectors::GUEST_IV,
        root,
        opening,
    )?;
    let Compiled {
        base: [fixed, main],
        rows: n,
        ..
    } = exec.compile()?;
    drop(main);
    drop(exec);
    assert_eq!(n, 432_978);
    let (digest, first) = fixed_commitment(&LeanVm, &fixed)?;
    let registered = include_bytes!("../../../l1-verifier/fixtures/leanvm.key");
    assert_eq!(encode(digest), registered[..32]);
    assert_eq!(first.to_be_bytes(), registered[32..40]);
    Ok(())
}

pub(crate) fn relation<T: build::Program>(
    exec: &build::Binary<T>,
) -> Result<Relation, crate::RvmError> {
    use crate::air::Native;
    use crate::proof::late::{Early, Lookup, Point, Prover};
    let challenge = |i: u64| Ef([i, 5 * i + 2, 17 * i + 1].map(Fp::from_u64));
    let early = Early {
        bus: Lookup::new(&mut Native, challenge(1), challenge(2)),
        rho: challenge(3),
    };
    let q = exec.quotient(&early)?;
    let point = Point::new(&mut Native, early, [challenge(4), challenge(5)], &q);
    let mut public = [Ef::ZERO; 9];
    public[5..].copy_from_slice(&crate::proof::lanes(&exec.pvh).map(Ef::from_base));
    let relation = Relation {
        point,
        bus: Lookup::new(&mut Native, challenge(6), challenge(7)),
        alpha: challenge(8),
        public,
    };
    Ok(relation)
}

#[test]
#[cfg_attr(debug_assertions, ignore = "full n25 row scan, run in release")]
fn leanvm_constraints() -> Result<(), crate::RvmError> {
    let exec = execution()?;
    assert_eq!(exec.check(&relation(&exec)?)?, None);
    Ok(())
}

#[test]
#[cfg_attr(debug_assertions, ignore = "large leanVM tables, run in release")]
fn oracle_parity() -> Result<(), std::boxed::Box<dyn std::error::Error>> {
    use crate::air::Native;
    use build::prover::row;
    use starkryoshka_leanvm_verifier::{verify_aggregate, witness::Input};
    let guest = vectors::guest()?;
    let claims = vectors::claims().ok_or("claims")?;
    verify_aggregate(&guest, &claims, vectors::PROOF)?;
    let exec = execution()?;
    let relation = relation(&exec)?;
    let Compiled { base, rows: n, .. } = exec.compile()?;
    let one = exec.first_with(&base, n, &relation.point)?;
    let two = Execution::second_with(&base, n, &relation.point, &one, &relation.bus)?;
    // Match transport offsets to the actual source slots, including all
    // deferred scalars, the eight shape words and subsequent GKR messages.
    // Mutate the committed row directly, bypassing host admission checks.
    let mut start = 0;
    let mut ordinal = 0;
    for cell in &exec.w.cells {
        if matches!(cell.input, Some(Input::Deferred | Input::Scalar)) {
            let byte = (ordinal * 13 + 7) % 24;
            let bit = ordinal % 8;
            let offset = 24 * ordinal + byte + if ordinal >= 32 { 32 } else { 0 };
            let mut raw = vectors::PROOF.to_vec();
            let r = start + byte / 8;
            let column = (byte % 8) * 8 + bit;
            let mut open = [base[0].as_ref(), base[1].as_ref(), &one, &two].map(|t| row(t, r));
            assert_eq!(raw[offset], cell.word[byte / 8].to_le_bytes()[byte % 8]);
            assert_eq!(LeanVm.evaluate(&mut Native, &open, &relation), Ef::ZERO);
            raw[offset] ^= 1 << bit;
            open[1][column] = Ef::ONE - open[1][column];
            let oracle = verify_aggregate(&guest, &claims, &raw).is_ok();
            let air = LeanVm.evaluate(&mut Native, &open, &relation) == Ef::ZERO;
            assert!(!oracle);
            assert_eq!(air, oracle, "mutation {ordinal} at byte {offset}");
            ordinal += 1;
            if ordinal == 64 {
                break;
            }
        }
        start += cell.width;
    }
    assert_eq!(ordinal, 64);
    // Exercise hash, range, both buses, arithmetic and public bindings
    // at their own rows, with no second call to the witness generator.
    for (op, table, col) in [
        (P2, 1, 30),
        (P2 + 1, 1, 25),
        (P2 + 2, 1, 22),
        (CHI, 1, 24),
        (ROUTE, 1, 8),
        (PUBLIC, 1, 2),
        (RANGE, 1, 0),
        (NODE, 1, 24),
        (WIRE, 2, 15),
        (WIRE, 3, 3),
        (CANON, 1, 0),
        (WORK, 1, 2),
        (SUB, 1, 24),
    ] {
        let r = base[0][op * build::HEIGHT..][..n]
            .iter()
            .position(|&v| v == Fp::ONE)
            .ok_or("missing instruction")?;
        let mut open = [base[0].as_ref(), base[1].as_ref(), &one, &two].map(|t| row(t, r));
        assert_eq!(LeanVm.evaluate(&mut Native, &open, &relation), Ef::ZERO);
        open[table][col] += Ef::ONE;
        assert_ne!(
            LeanVm.evaluate(&mut Native, &open, &relation),
            Ef::ZERO,
            "op {op}"
        );
    }
    Ok(())
}

#[test]
#[cfg_attr(
    debug_assertions,
    ignore = "256 re-witnessed n25 negatives, run in release"
)]
fn rewitnessed_oracle_parity() -> Result<(), std::boxed::Box<dyn std::error::Error>> {
    use alloc::vec::Vec;
    use starkryoshka_leanvm_verifier::{VerifierError, verify_aggregate, witness::Input};
    let guest = vectors::guest()?;
    let claims = vectors::claims().ok_or("claims")?;
    verify_aggregate(&guest, &claims, vectors::PROOF)?;
    let mut exec = execution()?;
    let mut rel = relation(&exec)?;
    let mut replay = build::prover::replay::Replay::new(&exec, &rel)?;

    // The execution's last level opens 18 rows of 16 extension elements.
    // Leaves come from the back cursor, outside the absorbed transcript.
    // Match complete rows to the transport before changing any field.
    let mut leaves = exec
        .w
        .cells
        .iter()
        .enumerate()
        .filter(|(_, c)| c.input == Some(Input::Leaf));
    let mut cases = Vec::new();
    for (i, path) in exec.w.paths.iter().take(129).enumerate() {
        let image: Vec<_> = path.words.iter().flat_map(|w| w.to_le_bytes()).collect();
        let width = if i < 56 { 1 } else { 3 };
        let cells = leaves.by_ref().take(path.words.len() / width);
        if i < 56 + 32 + 23 {
            assert_eq!(cells.count(), path.words.len() / width);
            continue;
        }
        let mut offsets = vectors::PROOF
            .windows(image.len())
            .enumerate()
            .filter(|(_, bytes)| *bytes == image);
        let (start, _) = offsets.next().ok_or("missing leaf")?;
        assert!(offsets.next().is_none());
        for (j, (id, c)) in cells.enumerate() {
            assert_eq!(c.word, path.words[3 * j..3 * j + 3]);
            cases.push((id, start + 24 * j));
        }
    }
    assert_eq!(cases.len(), 18 * 16);
    let mut proof = vectors::PROOF.to_vec();
    for (i, &(id, start)) in cases.iter().take(256).enumerate() {
        let bit = (i * 73 + 17) % 192;
        proof[start + bit / 8] ^= 1 << (bit % 8);
        let oracle = verify_aggregate(&guest, &claims, &proof);
        assert_eq!(oracle, Err(VerifierError::MerkleRootMismatch));
        exec.w.cells[id].word[bit / 64] ^= 1 << (bit % 64);
        let failures = replay.scan(&mut exec, &mut rel, i == 0)?;
        assert_eq!(failures == [0; 3], oracle.is_ok(), "mutation {i}");
        // The false folded equality and the recomputed path's root fail.
        // No stale arithmetic, bus, range or other hash constraint fails.
        assert_eq!(failures, [1, 1, 0], "mutation {i}");
        proof[start + bit / 8] ^= 1 << (bit % 8);
        exec.w.cells[id].word[bit / 64] ^= 1 << (bit % 64);
    }
    Ok(())
}

#[test]
#[ignore = "generate the full n25 opening and trusted wiring for the production pipeline"]
fn production_n25() -> Result<(), std::boxed::Box<dyn std::error::Error>> {
    use crate::proof::late::{FixedCommitment, Prover, prove_prepared};
    use starkryoshka_leanvm_verifier::{AggregateProof, opening};
    use starkryoshka_transcript::poseidon2::encode;
    let now = std::time::Instant::now();
    std::println!(
        "prover workers {}",
        starkryoshka_transcript::prover_threads()
    );
    let output = std::env::var_os("TRACK2_OUTPUT").map(std::path::PathBuf::from);
    let claims = vectors::claims().ok_or("claims")?;
    let proof = AggregateProof::from_bytes(vectors::PROOF, 23).ok_or("proof")?;
    let reduced = proof.reduce(vectors::GUEST_IV, &claims)?;
    let words = vectors::guest_words().ok_or("guest")?;
    let (root, opening) = opening::prove(&words, vectors::GUEST_IV, &reduced)?;
    drop(words);
    assert_eq!(encode(root), vectors::OPENING[..32]);
    assert_eq!(opening, vectors::OPENING[32..]);
    std::println!("guest root and opening regenerated in {:?}", now.elapsed());
    let exec = execution()?;
    let base = exec.base()?;
    let fixed = FixedCommitment::new(&LeanVm, base.columns[0].clone())?;
    let key = Key {
        bytecode: root,
        iv: *vectors::GUEST_IV,
        fixed: fixed.commitment(),
    };
    std::println!("fixed commitment {:?} in {:?}", key.fixed, now.elapsed());
    let public = PublicInputs {
        zkvm_id: ZkVmId::LeanVm,
        program_vkey: key.vk(&LeanVm)?,
        public_values_hash: exec.pvh,
    };
    if let Some(path) = &output {
        let mut data = encode(key.fixed.0).to_vec();
        data.extend(key.fixed.1.to_be_bytes());
        data.extend(public.program_vkey);
        data.extend(public.public_values_hash);
        std::fs::write(path.join("leanvm.key"), data)?;
    }
    let policy = Policy::BRIDGE_N22;
    let (_, circuit) = bridge(&LeanVm, &key, public, None)?;
    let layout = circuit.required_layout(policy.row_log());
    std::println!(
        "bridge {layout:?} rows {} cells {}",
        layout.used_rows(),
        layout.memory * PORTS
    );
    let registered = complete(policy, circuit)?.program_digest();
    let start = std::time::Instant::now();
    let bytes = prove_prepared(&LeanVm, &key, public, &exec, Some(&fixed), (base, None))?;
    std::println!("n25 prove only {:?}", start.elapsed());
    drop(fixed);
    std::println!("n25 proof {} bytes in {:?}", bytes.len(), now.elapsed());
    let (_, circuit) = bridge(&LeanVm, &key, public, Some(&bytes))?;
    if let Some(path) = &output {
        std::fs::write(path.join("leanvm.n25"), &bytes)?;
    }
    std::println!(
        "leanvm.n25 verified {} bytes in {:?}",
        bytes.len(),
        start.elapsed()
    );
    assert_eq!(complete(policy, circuit)?.program_digest(), registered);
    Ok(())
}
