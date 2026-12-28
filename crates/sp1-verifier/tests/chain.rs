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
use starkryoshka_sp1_verifier::{Execution, PROGRAM, Shrink};
use starkryoshka_stage_b_core_pcs::vmless;
use starkryoshka_transcript::poseidon2::encode;

#[test]
fn registered_leaf() -> Result<(), Box<dyn std::error::Error>> {
    let key = Execution::registration(PROGRAM)?;
    let execution = Execution::new(PROGRAM, include_bytes!("../fixtures/shrink.words"))?;
    assert_eq!(execution.rows(), 933_524);
    assert_eq!(
        encode(key.bytecode),
        hex!("5df256245a94dcff0337120706e4b0cb6e9f28853d4024fd749eaccb35f3cbd9")
    );
    assert_eq!(
        key.iv,
        hex!("6ddcf57746ec175b1342710d3465988d4215a3c05d074e002f66a9ee108292ac")
    );
    // Commit the populated witness independently of blank registration.
    let [fixed, main] = late::Prover::base(&execution)?.columns;
    drop(main);
    assert_eq!(late::fixed_commitment(&Shrink, &fixed)?, key.fixed);
    drop(fixed);
    let public = PublicInputs {
        zkvm_id: ZkVmId::Sp1,
        program_vkey: hex!("44fa74662159ac1105c3f8f6dba50e5776e4b8e1a366ddf37b319c9904379c99"),
        public_values_hash: hex!(
            "1d766a2b6be658a5fc4129c745fb4985ea1250ef7651d2e2644d95bfaf9c7a2e"
        ),
    };
    assert_eq!(key.vk(&Shrink)?, public.program_vkey);
    assert_eq!(execution.hash(), public.public_values_hash);
    let leaf = include_bytes!("../fixtures/sp1.n26");
    late::verify(&Shrink, &key, public, leaf)?;
    for i in [0, leaf.len() / 2, leaf.len() - 1] {
        let mut bad = leaf.to_vec();
        bad[i] ^= 1;
        assert!(late::verify(&Shrink, &key, public, &bad).is_err());
    }
    let (statement, blank) = bridge(&Shrink, &key, public, None)?;
    let layout = blank.required_layout(Policy::BRIDGE_N22.row_log());
    assert_eq!(layout.used_rows(), 50_286);
    assert_eq!(layout.memory * 16, 28_320);
    let machine = complete(Policy::BRIDGE_N22, blank)?;
    let adapter = Key {
        policy: Policy::BRIDGE_N22,
        layout: machine.layout,
        program: machine.program_digest(),
    };
    rvm::verify(&adapter, statement, include_bytes!("../fixtures/sp1.n22"))?;
    let shrink = shrink_key(Policy::SHRINK_N20, &adapter)?;
    assert_eq!(shrink.layout, Layout::SHRINK_N20);
    let inner = outer_statement(&adapter, statement);
    rvm::verify(&shrink, inner, include_bytes!("../fixtures/sp1.n20"))?;
    let outer = outer_statement(&shrink, inner);
    let chain = [key.program(&Shrink)?, adapter.program, shrink.program];
    assert_eq!(
        chain.map(encode),
        [
            hex!("9f5d45142ec34a3203203d77649c4cb3e3583c0f60433fbb6a40fdf1306cfdfb"),
            hex!("c33e5b6336c7a5548961d011d4daa3064bb3217bab86321d7f50528af5bcae79"),
            hex!("bdd80def72593bcffc2aca9175a3d2a1fb81b5c7ea229cb6189a824d523219c4"),
        ]
    );
    assert_eq!(chain_vkey(&chain, &public.program_vkey), outer.program_vkey);
    assert_eq!(
        outer.program_vkey,
        hex!("bf0e404799911e6e36f9a1d06c97e1e103ed7be2aa09fb75bfbd82fb4c360bf2")
    );
    // Compare every input used by the Osaka runner with the Rust derivation.
    let fixture: serde_json::Value = serde_json::from_str(include_str!("../fixtures/sp1.json"))?;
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
    vmless::verify_core(outer, include_bytes!("../fixtures/sp1.n19"))?;
    let proof = include_bytes!("../fixtures/sp1.bin");
    assert_eq!(proof.len(), 39_072);
    vmless::verify(outer, proof)?;
    for zkvm_id in [ZkVmId::Zisk, ZkVmId::LeanVm] {
        let wrong = PublicInputs { zkvm_id, ..public };
        assert!(late::verify(&Shrink, &key, wrong, leaf).is_err());
        assert!(bridge(&Shrink, &key, wrong, None).is_err());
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
