//! Replay each layer from independently pinned I-5 inputs.
#![cfg(feature = "prover")]

use hex_literal::hex;
use starkryoshka_adapter_common::{PublicInputs, ZkVmId};
use starkryoshka_rvm::{
    self as rvm, Key, Policy,
    layout::Layout,
    proof::late,
    recursion::{complete, late::bridge, outer_statement, shrink_key},
    registry::chain_vkey,
};
use starkryoshka_stage_b_core_pcs::vmless;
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
        program_vkey: hex!("2a24e4b60ba81beff42630761c0285c189560e170fee950c1ac03f7b6dec3e25"),
        public_values_hash: hex!(
            "ba2c53e6db3c8a96a6a1d88de15681a22b0828bd99a06cc2dc3e7712317ce3d0"
        ),
    };
    assert_eq!(key.vk(&Vadcop)?, public.program_vkey);
    let leaf = include_bytes!("../fixtures/zisk.n22");
    late::verify(&Vadcop, &key, public, leaf)?;
    let (statement, blank) = bridge(&Vadcop, &key, public, None)?;
    let machine = complete(Policy::ADAPTER_N24, blank)?;
    let adapter = Key {
        policy: Policy::ADAPTER_N24,
        layout: machine.layout,
        program: machine.program_digest(),
    };
    rvm::verify(&adapter, statement, include_bytes!("../fixtures/zisk.n24"))?;
    let shrink = shrink_key(Policy::SHRINK_N20, &adapter)?;
    assert_eq!(shrink.layout, Layout::SHRINK_N20);
    let inner = outer_statement(&adapter, statement);
    rvm::verify(&shrink, inner, include_bytes!("../fixtures/zisk.n20"))?;
    let outer = outer_statement(&shrink, inner);
    let chain = [key.program(&Vadcop)?, adapter.program, shrink.program];
    assert_eq!(
        chain.map(encode),
        [
            hex!("44ecd1991a98c5f36403f62e21340121b47646af07bc77e7f41b95e3650d700e"),
            hex!("c118f0e7389b3521e2e6034bfd422a098437d4807636df762dafb3c625a3b086"),
            hex!("749763e7522f17ef930b44da9353b1cc2e93518397e55cfb1f3191ecd561ef36"),
        ]
    );
    assert_eq!(chain_vkey(&chain, &public.program_vkey), outer.program_vkey);
    assert_eq!(
        outer.program_vkey,
        hex!("ed86d8fde3af78b9d96b56b0c28c6630c8d5d9274b08dfd4485ab1966c88f86b")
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
    assert_eq!(proof.len(), 38_784);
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
