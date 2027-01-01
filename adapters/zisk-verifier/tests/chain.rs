//! Replay each layer from independently pinned I-5 inputs.
#![cfg(feature = "prover")]

use hex_literal::hex;
use starkryoshka_adapter_common::{PublicInputs, ZkVmId};
use starkryoshka_l1_verifier::vmless;
use starkryoshka_rvm::{
    self as rvm, Key, Policy,
    layout::Layout,
    proof::late,
    recursion::{self, ProofReader, complete, late::bridge, outer_statement, shrink_key},
    registry::chain_vkey,
};
use starkryoshka_transcript::poseidon2::encode;
use starkryoshka_zisk_verifier::{Execution, Vadcop};

#[test]
fn registered_leaf() -> Result<(), Box<dyn std::error::Error>> {
    let rom = [
        7_446_428_795_450_488_681,
        14_079_471_120_546_152_230,
        10_336_116_091_114_721_665,
        560_677_452_129_968_275,
    ];
    let key = Execution::registration(rom)?;
    let public = PublicInputs {
        zkvm_id: ZkVmId::Zisk,
        program_vkey: hex!("102f48050d190316d9269e3d7a21f04e9fff54ada91a0042d7bc1af10b96d4f1"),
        public_values_hash: hex!(
            "ba2c53e6db3c8a96a6a1d88de15681a22b0828bd99a06cc2dc3e7712317ce3d0"
        ),
    };
    assert_eq!(key.vk(&Vadcop)?, public.program_vkey);
    let leaf = include_bytes!("../fixtures/zisk.n22");
    late::verify(&Vadcop, &key, public, leaf)?;
    let (statement, blank) = bridge(&Vadcop, &key, public, None)?;
    let layout = blank.required_layout(Policy::BRIDGE_N22.row_log());
    assert_eq!(layout.used_rows(), 39_076);
    assert_eq!(layout.memory * 16, 21_088);
    let machine = complete(Policy::BRIDGE_N22, blank)?;
    let adapter = Key {
        policy: Policy::BRIDGE_N22,
        layout: machine.layout,
        program: machine.program_digest(),
    };
    rvm::verify(
        &adapter,
        statement,
        include_bytes!("../fixtures/zisk.bridge.n22"),
    )?;
    let shrink = shrink_key(Policy::SHRINK_N20, &adapter)?;
    assert_eq!(shrink.layout, Layout::SHRINK_N20);
    let inner = outer_statement(&adapter, statement);
    rvm::verify(&shrink, inner, include_bytes!("../fixtures/zisk.n20"))?;
    let outer = outer_statement(&shrink, inner);
    let chain = [key.program(&Vadcop)?, adapter.program, shrink.program];
    assert_eq!(
        chain.map(encode),
        [
            hex!("07684a71a7091ff6a224f32937ea791866b078f76ad900a53c222375a4248603"),
            hex!("2ff28343a423d66993b1fb81a244a5be9c61605505e69eb53b94b440a6e3dbc7"),
            hex!("100f56d165fb1060b20e418bbd34784b1f9f09ae530090d677804cb4d5df74d3"),
        ]
    );
    fits_as_leaf(adapter, statement)?;
    assert_eq!(chain_vkey(&chain, &public.program_vkey), outer.program_vkey);
    assert_eq!(
        outer.program_vkey,
        hex!("b17200644d6fc6bc66b1929612b0d433a28abfea21b0ffbb7f4da94c9400dac2")
    );
    // Compare every input used by the Osaka runner with the Rust derivation.
    let fixture: serde_json::Value = serde_json::from_str(include_str!("../fixtures/zisk.json"))?;
    let word = |bytes: [u8; 32]| format!("0x{}", hex::encode(bytes));
    assert_eq!(
        fixture,
        serde_json::json!({
            "programs": chain.map(encode).map(word),
            "vk": word(public.program_vkey),
            "pvh": word(public.public_values_hash),
            "v": word(outer.program_vkey),
            "wiring": word(encode(key.fixed.0)),
            "first": key.fixed.1.as_u64(),
        })
    );
    vmless::verify_core(outer, include_bytes!("../fixtures/zisk.n19"))?;
    let proof = include_bytes!("../fixtures/zisk.bin");
    assert_eq!(proof.len(), 39_072);
    vmless::verify(outer, proof)?;
    for zkvm_id in [ZkVmId::Sp1, ZkVmId::LeanVm] {
        let wrong = PublicInputs { zkvm_id, ..public };
        assert!(late::verify(&Vadcop, &key, wrong, leaf).is_err());
        assert!(bridge(&Vadcop, &key, wrong, None).is_err());
        assert!(vmless::verify(PublicInputs { zkvm_id, ..outer }, proof).is_err());
    }
    let mut wrong = outer;
    wrong.program_vkey[0] ^= 1;
    assert!(vmless::verify(wrong, proof).is_err());
    wrong = outer;
    wrong.public_values_hash[0] ^= 1;
    assert!(vmless::verify(wrong, proof).is_err());
    let mut bad = proof.to_vec();
    bad[5040] ^= 1;
    assert!(vmless::verify(outer, &bad).is_err());
    Ok(())
}

/// The leaf bridge of an aggregate has more work, and its verifier makes more
/// checks. They fit the same shrink machine.
fn fits_as_leaf(bridge: Key, statement: PublicInputs) -> Result<(), rvm::RvmError> {
    let strong = Key {
        policy: Policy::AGG_BRIDGE_N22,
        ..bridge
    };
    let shrunk = shrink_key(Policy::AGG_SHRINK_N20, &strong)?;
    assert_eq!(shrunk.layout, Layout::SHRINK_N20);
    assert_ne!(shrunk, shrink_key(Policy::AGG_SHRINK_N20, &bridge)?);
    let (_, circuit) = recursion::shrink(&strong, statement, &mut ProofReader::blank())?;
    let used = circuit.required_layout(Policy::AGG_SHRINK_N20.row_log());
    assert_eq!(
        (used.used_rows(), used.digits, used.gates),
        (13_807, 158, 901)
    );
    Ok(())
}
