//! Replay each layer from independently pinned I-5 inputs.
#![cfg(feature = "prover")]

use hex_literal::hex;
use starkryoshka_adapter_common::{PublicInputs, ZkVmId};
use starkryoshka_field::Fp;
use starkryoshka_rvm::{
    self as rvm, Key, Policy,
    layout::Layout,
    proof::late,
    recursion::{complete, late::bridge, outer_statement, shrink_key},
    registry::chain_vkey,
};
use starkryoshka_sp1_verifier::{PROGRAM, Shrink, verify};
use starkryoshka_stage_b_core_pcs::vmless;
use starkryoshka_transcript::poseidon2::{decode, encode};

#[test]
fn registered_leaf() -> Result<(), Box<dyn std::error::Error>> {
    // The example derives this commitment from a blank program. Reuse
    // the independent pin here to keep normal replay inexpensive.
    let key = late::Key {
        bytecode: decode(&hex!(
            "5df256245a94dcff0337120706e4b0cb6e9f28853d4024fd749eaccb35f3cbd9"
        ))
        .ok_or("program")?,
        iv: hex!("6ddcf57746ec175b1342710d3465988d4215a3c05d074e002f66a9ee108292ac"),
        fixed: (
            decode(&hex!(
                "4fdd98b7440c02c46da7d11b369fe4a8f8d64b4cc2d213f8e88b0eb5134353b9"
            ))
            .ok_or("wiring")?,
            Fp::TWO,
        ),
    };
    let public = PublicInputs {
        zkvm_id: ZkVmId::Sp1,
        program_vkey: hex!("945358541ee14ea3463344d26d8ab010e898ba27646bf80ce54056ea24275a64"),
        public_values_hash: hex!(
            "1d766a2b6be658a5fc4129c745fb4985ea1250ef7651d2e2644d95bfaf9c7a2e"
        ),
    };
    assert_eq!(key.vk(&Shrink)?, public.program_vkey);
    assert_eq!(
        verify(PROGRAM, include_bytes!("../fixtures/shrink.words"))?,
        public.public_values_hash
    );
    let leaf = include_bytes!("../fixtures/sp1.n26");
    late::verify(&Shrink, &key, public, leaf)?;
    for i in [0, leaf.len() / 2, leaf.len() - 1] {
        let mut bad = leaf.to_vec();
        bad[i] ^= 1;
        assert!(late::verify(&Shrink, &key, public, &bad).is_err());
    }
    let (statement, blank) = bridge(&Shrink, &key, public, None)?;
    let layout = blank.required_layout(18);
    assert_eq!(layout.used_rows(), 32_133);
    assert_eq!(layout.memory * 16, 21_344);
    let machine = complete(Policy::ADAPTER_N24, blank)?;
    let adapter = Key {
        policy: Policy::ADAPTER_N24,
        layout: machine.layout,
        program: machine.program_digest(),
    };
    rvm::verify(&adapter, statement, include_bytes!("../fixtures/sp1.n24"))?;
    let shrink = shrink_key(Policy::SHRINK_N20, &adapter)?;
    assert_eq!(shrink.layout, Layout::SHRINK_N20);
    let inner = outer_statement(&adapter, statement);
    rvm::verify(&shrink, inner, include_bytes!("../fixtures/sp1.n20"))?;
    let outer = outer_statement(&shrink, inner);
    let chain = [key.program(&Shrink)?, adapter.program, shrink.program];
    assert_eq!(
        chain.map(encode),
        [
            hex!("123e61c57b236e75e4618927a9b4cfc4dcb11925c91b54f4923959f193639750"),
            hex!("c523ee13b2d483ef8e298e6b122ba2edc8d1538297378dc50fe8ccab655d1985"),
            hex!("f39cb51fc8be278c03d355bd6c33a63fc659481df8a523a39c561c8174c6c544"),
        ]
    );
    assert_eq!(chain_vkey(&chain, &public.program_vkey), outer.program_vkey);
    assert_eq!(
        outer.program_vkey,
        hex!("a7cf466e29c2a96451b28fa9ff205980112961ea701ad2669165274cea9d9e54")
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
