//! Cross-check the compiled wire and constraint sizes against soundcalc.
extern crate std;

#[cfg(feature = "prover")]
mod track2;

use crate::{PRODUCTION, Replay, claims, layout, reduce, select, vmless::verify};
use starkryoshka_adapter_common::{PublicInputs, ZkVmId};
use starkryoshka_beep::recursive::{PUBLIC, Q, WORK};
use starkryoshka_field::Ef;

#[test]
fn schedule() {
    assert_eq!((layout::NT, layout::NP, layout::USED), (175, 673, 2046));
    assert_eq!(
        (layout::ROWS, layout::COLS, layout::OPENINGS),
        (2048, 64, 90)
    );
    assert_eq!((PUBLIC, Q, WORK), (5008, [14, 10], [24, 21]));
    assert_eq!(PRODUCTION.domain_log, [22, 21]);
    assert_eq!(PRODUCTION.queries, [14, 10]);
    assert_eq!(PRODUCTION.work, [22, 21]);
}

#[test]
fn selectors_agree_with_all_rows() {
    for row in 0..layout::ROWS {
        let point = core::array::from_fn(|i| Ef::from_u64(((row >> i) & 1) as u64));
        let selected =
            layout::selectors().map(|ap| Ef::from_u64(u64::from(select::contains(ap, row))));
        assert_eq!(select::evaluate(&point), selected, "row {row}");
    }
}

struct Locations;
impl claims::Sink for Locations {
    fn term(&mut self, row: usize, pattern: claims::Pattern, _: Ef) {
        assert!(row < layout::USED);
        pattern.each(|col, _| assert!(col < layout::COLS));
    }
    fn value(&mut self, _: Ef) {}
}

fn check(raw: &[u8; 65], proof: &[u8]) -> Result<(), crate::Error> {
    assert_eq!(raw[0], 3);
    let public = PublicInputs {
        zkvm_id: ZkVmId::LeanVm,
        program_vkey: core::array::from_fn(|i| raw[1 + i]),
        public_values_hash: core::array::from_fn(|i| raw[33 + i]),
    };
    assert!(proof.len() <= 39_424);
    verify(public, proof)?;
    let p = reduce(public, &proof[32..32 + PUBLIC])?;
    let replay = Replay::new(public, &p);
    let (n, copies) = claims::emit(
        &replay,
        &p,
        Ef::ONE,
        Ef::from_u64(3),
        Ef::ONE,
        &mut Locations,
    );
    assert_eq!((n + layout::OPENINGS as u64, copies), (321, 223));
    for zkvm_id in [ZkVmId::Zisk, ZkVmId::Sp1] {
        assert!(verify(PublicInputs { zkvm_id, ..public }, proof).is_err());
    }
    let mut wrong = public;
    wrong.program_vkey[3] ^= 1;
    assert!(verify(wrong, proof).is_err());
    wrong = public;
    wrong.public_values_hash[31] ^= 1;
    assert!(verify(wrong, proof).is_err());
    let mut changed = std::vec![0u8; crate::MAX_BYTES];
    changed[..proof.len()].copy_from_slice(proof);
    for i in [
        0,
        32,
        32 + 128,
        32 + 3704,
        32 + 3840,
        32 + 4584,
        32 + 4624,
        32 + 4984,
        32 + PUBLIC,
        proof.len() - 336,
        proof.len() - 1,
    ] {
        changed[i] ^= 1;
        assert!(
            verify(public, &changed[..proof.len()]).is_err(),
            "offset {i}"
        );
        changed[i] ^= 1;
    }
    for end in [
        0,
        31,
        32 + PUBLIC - 1,
        proof.len() - 1,
        proof.len() + 1,
        crate::MAX_BYTES,
    ] {
        assert!(verify(public, &changed[..end]).is_err(), "length {end}");
    }
    Ok(())
}

#[test]
fn all_routes() -> Result<(), crate::Error> {
    macro_rules! fixture {
        ($name:literal) => {
            check(
                include_bytes!(concat!("../fixtures/", $name, ".statement")),
                include_bytes!(concat!("../fixtures/vmless/", $name, ".bin")),
            )?
        };
    }
    fixture!("production");
    fixture!("counter");
    fixture!("case_a");
    Ok(())
}

#[cfg(feature = "prover")]
#[test]
fn registered_keys_bind_the_chain() -> Result<(), crate::Error> {
    use crate::{Error, vmless};
    use hex_literal::hex;
    use starkryoshka_rvm::registry::Registry;
    use starkryoshka_transcript::poseidon2::decode;
    let programs: &[&[[u8; 32]]] = &[
        &[
            hex!("2de1a5d4a240621636798f0cb74f601a65730b717786adec514ffc2c430f22f2"),
            *include_bytes!("../../rvm/fixtures/shrink_n20.program"),
        ],
        &[
            hex!("636f756e74657201000000000000000200000000000000030000000000000004"),
            hex!("291181d20a0a3793fcfa354e5f34df1726d30e8fcf2fe9585b62c6362da51097"),
        ],
        &[
            hex!("7b02d32ea1c0e042b13c5042ef09bc8e5244429ca32d0747531dcc98b35c4032"),
            hex!("599b82f79a98f910e51d336ddb4615799e8ca7fe71d56e813f28ef64117efbd2"),
            hex!("cb8605bea9466c96a04452bd09789ea8e459e08e7dac70cfc0b175f92ccf083b"),
        ],
    ];
    let keys = [
        hex!("0000000000000001000000000000000200000000000000030000000000000004"),
        [7; 32],
        hex!("e5daba087b69d33d96cee81ca43fb26fa88397b6d07145f83d83963a6bef48f3"),
    ];
    let statements = [
        include_bytes!("../fixtures/production.statement"),
        include_bytes!("../fixtures/counter.statement"),
        include_bytes!("../fixtures/case_a.statement"),
    ];
    let proofs: &[&[u8]] = &[
        include_bytes!("../fixtures/vmless/production.bin"),
        include_bytes!("../fixtures/vmless/counter.bin"),
        include_bytes!("../fixtures/vmless/case_a.bin"),
    ];
    let id = ZkVmId::LeanVm;
    let mut registry = Registry::new();
    for (chain, bytes) in (0u32..).zip(programs) {
        let digests = bytes
            .iter()
            .map(decode)
            .collect::<Option<std::vec::Vec<_>>>()
            .ok_or(Error::Encoding)?;
        assert_eq!(registry.add_chain(id, &digests), Ok(chain));
        // Register every key on every chain, including the wrong ones.
        for vk in keys {
            registry
                .register(id, chain, &vk)
                .map_err(|_| Error::Relation)?;
        }
    }
    for (i, (raw, proof)) in statements.iter().zip(proofs).enumerate() {
        for (j, vk) in keys.iter().enumerate() {
            for chain in 0..3u32 {
                let public = PublicInputs {
                    zkvm_id: id,
                    program_vkey: registry.key_of(id, chain, vk).ok_or(Error::Relation)?,
                    public_values_hash: core::array::from_fn(|k| raw[33 + k]),
                };
                let matches = i == j && chain as usize == i;
                assert_eq!(public.program_vkey == raw[1..33], matches);
                assert_eq!(vmless::verify(public, proof).is_ok(), matches);
            }
        }
    }
    Ok(())
}
