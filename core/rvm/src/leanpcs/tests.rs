extern crate std;
use super::{build::Parameters, *};
use crate::{
    leanvm::{NODE, RANGE, SOURCE, WIRE},
    proof::{Result, RvmError, late::Prover},
};
use alloc::vec;
use starkryoshka_field::Fp;
use starkryoshka_leanpcs::{self as pcs, Duplex, E, HashSuite, K, Poseidon2, witness};
use starkryoshka_leanvm_verifier::{
    pcs::{Transcript, verify_config},
    sponge::{OuterDigest, Sponge},
};
use starkryoshka_membership::{VerifyingKey, statement::Statement, v5z::claims};

#[test]
#[cfg_attr(debug_assertions, ignore = "rebuild the membership index in release")]
fn trusted_index_root() -> Result<()> {
    let index = starkryoshka_membership::Index::<Poseidon2<false>>::new(18, 0)
        .map_err(|_| RvmError::Statement)?;
    assert_eq!(
        Sponge::encode(index.verifying_key().root),
        INDEX_ROOT_LOG18_DEPTH0
    );
    Ok(())
}

// Sizing only. Exercise the actual verifier loops without allocating 2^28
// client words. Record all duplex operations but supply zero test draws,
// zero leaves and zero roots. Every scalar still has its own source ID.
// The recorder then replaces sources with dense words and expands paths.
#[derive(Clone)]
struct Sizing(Sponge);
impl Duplex for Sizing {
    type Root = OuterDigest;
    type Bytes = [u8; 32];
    const ROOT_BYTES: usize = 32;
    fn encode(d: OuterDigest) -> [u8; 32] {
        Sponge::encode(d)
    }
    fn decode(bytes: &[u8]) -> Option<OuterDigest> {
        Sponge::decode(bytes)
    }
    fn outer(d: OuterDigest) -> Option<OuterDigest> {
        Some(d)
    }
    fn leaf(_: &[K]) -> OuterDigest {
        [Fp::ZERO; 4]
    }
    fn pair(_: OuterDigest, _: OuterDigest) -> OuterDigest {
        [Fp::ZERO; 4]
    }
    fn observe(&mut self, x: E) {
        self.0.observe(x);
    }
    fn observe_root(&mut self, d: OuterDigest) {
        self.0.observe_root(d);
    }
    fn sample(&mut self) -> E {
        let _ = self.0.sample();
        E::ZERO
    }
    fn absorb_nonce(&mut self, x: E) -> u64 {
        let _ = self.0.absorb_nonce(x);
        0
    }
}

fn sizing<const LIGHT: bool>(log_rows: usize, depth: usize) -> Result<Execution> {
    let vk = VerifyingKey::<Poseidon2<LIGHT>> {
        log_rows,
        depth,
        root: [Fp::ZERO; 4],
    };
    let public = Statement {
        msg: [0; 40],
        piop: [0; 32],
    };
    let w = witness::generate_leanpcs(true, || {
        let stream = [0; 2 * 32 + 5 * 24];
        let proof = vec![0; 1 << 16];
        for c in claims(&vk, &public, &stream).map_err(|_| pcs::PcsError::WhirShape)? {
            let config = pcs::schedule::<Poseidon2<LIGHT>>(c.n())?;
            let mut t = Transcript::seeded(&proof, Sizing(Poseidon2::<LIGHT>::claim_seed(&c)?));
            verify_config(
                &mut t,
                c.n(),
                64,
                c.value,
                c.root,
                &|x| pcs::eq_eval(x, &c.point),
                &config,
            )?;
        }
        Ok(())
    })
    .map_err(|_| RvmError::Relation)?;
    Ok(Execution {
        w,
        pvh: public.pvh(),
        app: Parameters {
            air: LeanPcsMembership(Poseidon2::<LIGHT>::PROFILE.into()),
            log_rows,
            root: vk.root,
            public,
        },
    })
}
fn measure(exec: &Execution) -> Result<[usize; 7]> {
    let base = exec.base()?;
    let n = base.rows;
    let h = base.columns[0].len() / 64;
    let count = |op: usize| {
        base.columns[0][op * h..][..n]
            .iter()
            .filter(|&&v| v == Fp::ONE)
            .count()
    };
    let nodes = |width| {
        exec.w
            .cells
            .iter()
            .filter(|c| c.width == width && c.carries.is_some())
            .count()
    };
    let (e, k) = (nodes(3), nodes(1));
    assert_eq!(count(NODE), 8 * e + 3 * k);
    let other = n - count(NODE) - count(WIRE) - count(SOURCE) - count(RANGE);
    let stats = [n, e, k, other, count(WIRE), count(SOURCE), count(RANGE)];
    std::println!(
        "{:?} log {} height {h} [U,E,K,hash,wiring,source,range] {stats:?}",
        exec.air(),
        exec.app.log_rows
    );
    assert!(100 * n <= 85 * h);
    Ok(stats)
}
#[test]
fn leanpcs_materialized() -> Result<()> {
    assert_eq!(
        measure(&sizing::<false>(22, 32)?)?,
        [424_975, 19_306, 15_530, 138_271, 24_298, 53_176, 8192]
    );
    assert_eq!(
        measure(&sizing::<true>(22, 32)?)?,
        [554_297, 25_432, 21_180, 175_585, 32_643, 70_881, 8192]
    );
    #[cfg(feature = "test-vectors")]
    assert_eq!(
        measure(&fixture::execution()?)?,
        [358_790, 16_020, 11_667, 117_513, 20_481, 49_443, 8192]
    );
    Ok(())
}

/// Regenerate with fresh OS entropy. Changing the masks changes every
/// downstream proof, even though the fixed commitment stays identical.
#[test]
#[ignore = "full client prover, set LEANPCS_OUTPUT to save a new masked proof"]
fn real_membership_client() -> Result<()> {
    use starkryoshka_membership::{Index, prove, statement::Secret};
    let secret = Secret {
        x: [3; 32],
        siblings: vec![],
        directions: 0,
    };
    let public = secret.statement();
    let index = Index::<Poseidon2<false>>::new(18, 0).map_err(|_| RvmError::Statement)?;
    let vk = index.verifying_key();
    let proof = prove(&index, &public, &secret).map_err(|_| RvmError::Relation)?;
    let exec = Execution::new(&vk, &public, &proof)?;
    assert_eq!(measure(&exec)?[0], 358_790);
    if let Some(dir) = std::env::var_os("LEANPCS_OUTPUT") {
        let mut data = Sponge::encode(vk.root).to_vec();
        data.extend(public.msg);
        data.extend(&proof.stream);
        for p in proof.openings {
            data.extend(
                u32::try_from(p.len())
                    .map_err(|_| RvmError::Encoding)?
                    .to_le_bytes(),
            );
            data.extend(p);
        }
        std::fs::write(std::path::PathBuf::from(dir).join("leanpcs.client"), data)
            .map_err(|_| RvmError::Encoding)?;
    }
    Ok(())
}

#[test]
fn leanpcs_bridge_layout() -> Result<()> {
    use crate::{
        Policy,
        layout::{MAX_CELLS, PORTS},
        proof::late::Key,
        recursion::{complete, late::bridge},
    };
    use starkryoshka_adapter_common::PublicInputs;
    let key = Key {
        iv: [0; 32],
        bytecode: [Fp::TWO; 4],
        fixed: ([Fp::ONE; 4], Fp::ONE),
    };
    for profile in [RateProfile::Rate16, RateProfile::Rate4] {
        let air = LeanPcsMembership(profile);
        let public = PublicInputs {
            zkvm_id: air.zkvm_id(),
            program_vkey: key.vk(&air)?,
            public_values_hash: [0; 32],
        };
        let (_, circuit) = bridge(&air, &key, public, None)?;
        let policy = Policy::BRIDGE_N22;
        let layout = circuit.required_layout(policy.row_log());
        let dimensions = (layout.used_rows(), layout.memory * PORTS);
        std::println!("{profile:?} bridge {dimensions:?}");
        assert!(dimensions.0 <= 65_536 && dimensions.1 <= MAX_CELLS);
        let expected = match profile {
            RateProfile::Rate16 => (36_132, 21_584),
            RateProfile::Rate4 => (47_279, 24_000),
        };
        assert_eq!(dimensions, expected);
        assert_eq!(complete(policy, circuit)?.layout, layout);
    }
    Ok(())
}

#[test]
#[cfg(feature = "test-vectors")]
fn malformed_key_inputs_are_rejected() -> Result<()> {
    use witness::Input;
    let mut exec = fixture::execution()?;
    exec.w.paths[0].zeros = 1;
    assert!(matches!(exec.base(), Err(RvmError::Statement)));
    exec.w.paths[0].zeros = 0;
    // Extra queries used to disappear when paired with a shorter path list.
    exec.w.queries.push(exec.w.queries[0]);
    assert!(matches!(exec.base(), Err(RvmError::Statement)));
    exec.w.queries.pop();
    exec.w.queries[0].1 += 1;
    assert!(matches!(exec.base(), Err(RvmError::Statement)));
    exec.w.queries[0].1 -= 1;
    let mut public = exec
        .w
        .cells
        .iter_mut()
        .filter(|c| c.input == Some(Input::Public));
    assert_eq!(public.by_ref().take(3).count(), 3);
    for cell in public {
        cell.input = Some(Input::Deferred);
    }
    assert!(matches!(exec.base(), Err(RvmError::Statement)));
    Ok(())
}

#[test]
#[cfg(feature = "test-vectors")]
fn leanpcs_rejects_mutations() -> Result<()> {
    let (vk, public, proof) = fixture::client()?;
    let original = claims(&vk, &public, &proof.stream).map_err(|_| RvmError::Statement)?;
    for (claim, opening) in original.iter().zip(&proof.openings) {
        let mut bad = claim.clone();
        bad.value += E::ONE;
        assert!(pcs::verify(&bad, opening).is_err());
        bad = claim.clone();
        bad.point[0] += E::ONE;
        assert!(pcs::verify(&bad, opening).is_err());
        bad = claim.clone();
        bad.root[0] += Fp::ONE;
        assert!(pcs::verify(&bad, opening).is_err());
    }
    let mut wrong = vk;
    wrong.root[0] += Fp::ONE;
    assert!(Execution::new(&wrong, &public, &proof).is_err());
    for i in [0, 32, 64, 88, 112, 136, 160] {
        let mut changed = proof.clone();
        changed.stream[i] ^= 1;
        assert!(Execution::new(&vk, &public, &changed).is_err());
    }
    for i in [0, 31, 39] {
        let mut changed = public;
        changed.msg[i] ^= 1;
        assert!(Execution::new(&vk, &changed, &proof).is_err());
    }
    Ok(())
}

#[test]
#[cfg(feature = "test-vectors")]
#[cfg_attr(debug_assertions, ignore = "full registered wiring commitment")]
fn leanpcs_wiring() -> Result<()> {
    use starkryoshka_transcript::poseidon2::encode;
    let (vk, public, proof) = fixture::client()?;
    let mut exec = Execution::new(&vk, &public, &proof)?;
    let [fixed, _] = exec.base()?.columns;
    exec.w = witness::generate_leanpcs(true, || {
        starkryoshka_membership::verify(&vk, &public, &proof).map_err(|_| pcs::PcsError::WhirShape)
    })
    .map_err(|_| RvmError::Relation)?;
    let [synthetic, _] = exec.base()?.columns;
    assert!(fixed == synthetic, "synthetic witness changed fixed wiring");
    drop(fixed);
    let key = exec.key(crate::proof::late::fixed_commitment(
        &exec.air(),
        &synthetic,
    )?);
    let registered = include_bytes!("../../../l1-verifier/fixtures/leanpcs.key");
    assert_eq!(encode(key.fixed.0), registered[..32]);
    assert_eq!(key.fixed.1.to_be_bytes(), registered[32..40]);
    assert_eq!(key.vk(&exec.air())?, registered[40..72]);
    assert_eq!(exec.pvh, registered[72..]);
    Ok(())
}

#[test]
#[cfg(feature = "test-vectors")]
#[cfg_attr(debug_assertions, ignore = "materialize both late tables in release")]
fn leanpcs_committed_mutations() -> Result<()> {
    use crate::{
        air::Native,
        leanvm::{CANON, PUBLIC, WORK, build::prover::row, tests::relation},
    };
    use starkryoshka_field::Ef;
    use witness::Input;
    let exec = fixture::execution()?;
    let air = exec.air();
    let mut rel = relation(&exec)?;
    let base = exec.base()?;
    let one = exec.first(&base, &rel.point)?;
    let two = exec.second(&base, &rel.point, &one, &rel.bus)?;
    let read = |r| {
        [
            base.columns[0].as_ref(),
            base.columns[1].as_ref(),
            &one,
            &two,
        ]
        .map(|t| row(t, r))
    };
    let check = |r| {
        let mut open = read(r);
        assert_eq!(air.evaluate(&mut Native, &open, &rel), Ef::ZERO);
        open[1][0] = Ef::ONE - open[1][0];
        assert_ne!(air.evaluate(&mut Native, &open, &rel), Ef::ZERO);
    };
    // Bypass admission. Flip a bit of every claim, stream scalar and
    // public source after commitment, retaining all late columns.
    let mut r = 0;
    for cell in exec.w.cells.iter().take_while(|c| c.carries.is_none()) {
        if matches!(
            cell.input,
            Some(Input::Claim | Input::Scalar | Input::Public)
        ) {
            check(r);
        }
        r += cell.width;
    }
    let height = one.len() / 64;
    let find = |op: usize| {
        base.columns[0][op * height..][..base.rows]
            .iter()
            .position(|&v| v == Fp::ONE)
            .ok_or(RvmError::Statement)
    };
    check(find(CANON)?);
    check(find(WORK)?);
    let open = read(find(PUBLIC)?);
    assert_eq!(air.evaluate(&mut Native, &open, &rel), Ef::ZERO);
    rel.public[5] += Ef::ONE;
    assert_ne!(air.evaluate(&mut Native, &open, &rel), Ef::ZERO);
    Ok(())
}

#[test]
#[ignore = "depth 32 client commitment needs a large-memory release host"]
fn full_membership_n25() -> Result<()> {
    use crate::proof::late;
    use starkryoshka_adapter_common::PublicInputs;
    use starkryoshka_membership::{Index, prove, statement::Secret};
    let secret = Secret {
        x: [3; 32],
        siblings: vec![[4; 40]; 32],
        directions: 9,
    };
    let public = secret.statement();
    let index = Index::<Poseidon2<false>>::new(22, 32).map_err(|_| RvmError::Statement)?;
    let proof = prove(&index, &public, &secret).map_err(|_| RvmError::Relation)?;
    let exec = Execution::new(&index.verifying_key(), &public, &proof)?;
    drop(index);
    let air = exec.air();
    let base = exec.base()?;
    assert_eq!(base.rows, 424_975);
    let fixed = late::FixedCommitment::new(&air, base.columns[0].clone())?;
    let key = exec.key(fixed.commitment());
    let public = PublicInputs {
        zkvm_id: air.zkvm_id(),
        program_vkey: key.vk(&air)?,
        public_values_hash: exec.pvh,
    };
    let bytes = late::prove_prepared(&air, &key, public, &exec, Some(&fixed), (base, None))?;
    late::verify(&air, &key, public, &bytes)
}
