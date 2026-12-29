extern crate std;
use super::*;
use crate::proof::{Result, RvmError, late::Prover};
use starkryoshka_gkr_keccak::{self as gkr, KeccakMode, Secret};
use starkryoshka_leanpcs::{Poseidon2, element_bytes};
use starkryoshka_transcript::poseidon2::encode;
fn measure<const LIGHT: bool>() -> Result<()> {
    let secret = Secret {
        secret: [42; 32],
        siblings: (0u8..32).map(|i| [i; 32]).collect(),
        path_bits: (0..32).map(|i| i % 3 == 0).collect(),
    };
    let s = gkr::GkrKeccakMembership::statement(KeccakMode::Keccak256, &secret)
        .ok_or(RvmError::Statement)?;
    let proof =
        gkr::prover::prove::<Poseidon2<LIGHT>>(&s, &secret).map_err(|_| RvmError::Relation)?;
    let mut bytes = s.root.to_vec();
    bytes.extend(s.nullifier);
    bytes.extend(encode(proof.root));
    bytes.extend(
        u32::try_from(proof.stream.len())
            .map_err(|_| RvmError::Encoding)?
            .to_le_bytes(),
    );
    bytes.extend(proof.stream.iter().flat_map(|&x| element_bytes(x)));
    bytes.extend(&proof.opening);
    if !LIGHT && let Some(path) = std::env::var_os("GKR_KECCAK_CLIENT") {
        std::fs::write(path, &bytes).map_err(|_| RvmError::Encoding)?;
    }
    let exec = Execution::new(&s, &proof)?;
    std::println!(
        "{:?} checks {} cells {} wires {} bytes {}",
        exec.air(),
        exec.w.checks.len(),
        exec.w.cells.len(),
        exec.w.wires.len(),
        bytes.len()
    );
    let base = exec.base()?;
    std::println!("rows {}", base.rows);
    let expected = if LIGHT { (334_014, 112) } else { (306_810, 91) };
    assert_eq!((base.rows, exec.w.checks.len()), expected);
    assert!((262_145..=524_288).contains(&base.rows));
    #[cfg(feature = "test-vectors")]
    if !LIGHT {
        let pinned = fixture::execution()?.base()?;
        assert_eq!(pinned.rows, base.rows);
        assert!(
            pinned.columns[0] == base.columns[0],
            "fixed table depends on fresh client randomness"
        );
    }
    Ok(())
}
#[test]
fn gkr_keccak_depth32() -> Result<()> {
    measure::<false>()?;
    measure::<true>()
}

#[test]
#[cfg(feature = "test-vectors")]
fn statement_and_framing() -> Result<()> {
    use crate::proof::late;
    use starkryoshka_adapter_common::PublicInputs;
    use starkryoshka_field::Fp;
    use starkryoshka_transcript::poseidon2::decode;
    let (s, proof) = fixture::client()?;
    let raw = include_bytes!("../../../stage-b-core-pcs/fixtures/gkr_keccak.key");
    let n25 = include_bytes!("../../../stage-b-core-pcs/fixtures/gkr_keccak.n25");
    let exec = Execution::new(&s, &proof)?;
    let key = exec.key((
        decode(raw[..32].try_into().map_err(|_| RvmError::Encoding)?).ok_or(RvmError::Encoding)?,
        Fp::from_be_bytes(raw[32..40].try_into().map_err(|_| RvmError::Encoding)?)
            .ok_or(RvmError::Encoding)?,
    ));
    let air = exec.air();
    let mut public = PublicInputs {
        zkvm_id: air.zkvm_id(),
        program_vkey: key.vk(&air)?,
        public_values_hash: public_hash(&s),
    };
    late::verify(&air, &key, public, n25)?;

    for (i, mut wrong) in [s; 4].into_iter().enumerate() {
        match i {
            0 => wrong.root[0] ^= 1,
            1 => wrong.nullifier[31] ^= 1,
            2 => wrong.depth -= 1,
            _ => wrong.mode = KeccakMode::Shake256_320,
        }
        public.public_values_hash = public_hash(&wrong);
        assert_ne!(public_hash(&s), public.public_values_hash);
        assert!(late::verify(&air, &key, public, n25).is_err());
        assert!(Execution::new(&wrong, &proof).is_err());
    }
    let mut bad = proof.clone();
    bad.stream.push(starkryoshka_leanpcs::E::ZERO);
    assert!(Execution::new(&s, &bad).is_err());
    let mut bad = proof;
    bad.opening.push(0);
    assert!(Execution::new(&s, &bad).is_err());
    Ok(())
}

#[test]
#[cfg(feature = "test-vectors")]
fn malformed_trace() -> Result<()> {
    use starkryoshka_leanpcs::witness::Input;
    let mut exec = fixture::execution()?;
    exec.w.paths[0].zeros = 1;
    assert!(matches!(exec.base(), Err(RvmError::Statement)));
    exec.w.paths[0].zeros = 0;
    let id = exec
        .w
        .cells
        .iter()
        .position(|c| c.input == Some(Input::Public))
        .ok_or(RvmError::Statement)?;
    exec.w.cells[id].input = Some(Input::Deferred);
    assert!(matches!(exec.base(), Err(RvmError::Statement)));
    exec.w.cells[id].input = Some(Input::Public);
    let extra = exec
        .w
        .cells
        .iter()
        .position(|c| c.input == Some(Input::Leaf))
        .ok_or(RvmError::Statement)?;
    exec.w.cells[extra].input = Some(Input::Public);
    assert!(matches!(exec.base(), Err(RvmError::Statement)));
    exec.w.cells[extra].input = Some(Input::Leaf);
    exec.w.queries.pop();
    assert!(matches!(exec.base(), Err(RvmError::Statement)));
    Ok(())
}

#[test]
#[cfg(feature = "test-vectors")]
#[cfg_attr(
    debug_assertions,
    ignore = "build both production late tables in release"
)]
fn committed_columns() -> Result<()> {
    use crate::{
        air::Native,
        leanvm::{CANON, NODE, PUBLIC, WIRE, WORK, build::prover::row, tests::relation},
    };
    use starkryoshka_field::{Ef, Fp};
    use starkryoshka_leanpcs::witness::Input;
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
    let height = one.len() / 64;
    let find = |op: usize| {
        base.columns[0][op * height..][..base.rows]
            .iter()
            .position(|&v| v == Fp::ONE)
            .ok_or(RvmError::Statement)
    };
    // Mutate the transcript words, individual wiring bits and reduced
    // claims while holding both lookup commitments constant.
    let mut r = 0;
    for cell in exec.w.cells.iter().take_while(|c| c.carries.is_none()) {
        if matches!(
            cell.input,
            Some(Input::Public | Input::Scalar | Input::Claim | Input::Inverse)
        ) {
            let mut open = read(r);
            assert_eq!(air.evaluate(&mut Native, &open, &rel), Ef::ZERO);
            open[1][0] = Ef::ONE - open[1][0];
            assert_ne!(air.evaluate(&mut Native, &open, &rel), Ef::ZERO);
        }
        r += cell.width;
    }
    for (op, table, col) in [
        (CANON, 1, 0),
        (WORK, 1, 2),
        (NODE, 1, 24),
        (PUBLIC, 1, 2),
        (WIRE, 2, 15),
        (WIRE, 3, 3),
    ] {
        let mut open = read(find(op)?);
        assert_eq!(air.evaluate(&mut Native, &open, &rel), Ef::ZERO);
        open[table][col] += Ef::ONE;
        assert_ne!(air.evaluate(&mut Native, &open, &rel), Ef::ZERO);
    }
    for i in 0..4 {
        let open = read(find(PUBLIC)? + i);
        rel.public[5 + i] += Ef::ONE;
        assert_ne!(air.evaluate(&mut Native, &open, &rel), Ef::ZERO);
        rel.public[5 + i] -= Ef::ONE;
    }
    Ok(())
}
