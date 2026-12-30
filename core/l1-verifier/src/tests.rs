//! Cross-check the compiled wire and constraint sizes against soundcalc.
extern crate std;

#[cfg(feature = "prover")]
mod leanpcs;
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
    fixture!("leanvm");
    fixture!("leanpcs");
    fixture!("gkr_keccak");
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
            hex!("d675bcbeb7c5ebfa17a1ef13401b92c655d9467e1cd08196b12697e3dba7fcf7"),
            *include_bytes!("../../rvm/fixtures/shrink_n20.program"),
        ],
        &[
            hex!("636f756e74657201000000000000000200000000000000030000000000000004"),
            hex!("34c19f2cda16324459e6f3642370e787075d46424f1cd8cebe485d9d1956ed9c"),
        ],
        &[
            hex!("619edd2ec2866809083af5ad41a4eb8b081e83fd8a490a4d5e9b402b548bd6ca"),
            hex!("03926feb4c14e67200a63078607d6db504f88904c860f6166598bb51e4b384b4"),
            hex!("d02b2f9aaa67b6506812b06242c39ed6bcf53a7b180f928164849dfb679054dd"),
        ],
        &[
            hex!("934d36e91da5ac8a92a152908ab6097e55d960119f28d36506135b265ce50925"),
            hex!("ec450dcc9e6e5c386099c6ab8a93e9feeeaf3f28b68c00924606afcb57d4aed0"),
            hex!("d02b2f9aaa67b6506812b06242c39ed6bcf53a7b180f928164849dfb679054dd"),
        ],
        &[
            hex!("a47da0b3dd78a04b256b0ae648d96dffa8f44d5e3138adf0d43d1d28f443583d"),
            hex!("6d814b698dc8e287fdb5452e42cc810e6a230d975f32f01e835dbb48b378cf9b"),
            hex!("d02b2f9aaa67b6506812b06242c39ed6bcf53a7b180f928164849dfb679054dd"),
        ],
    ];
    let keys = [
        hex!("0000000000000001000000000000000200000000000000030000000000000004"),
        [7; 32],
        hex!("82c1c2270d10ead689fe83d3537ac551e9a15b074882fd03b458ccba5cb2df96"),
        hex!("92c0fda475ba04ed7a2fc012dff5d93468730e92807964243a3e296dd7bc58e9"),
        hex!("3d34f19074d6f05f9a4744bfe7a26ce142ff14ca7a3f87f4342b762d7689f1f2"),
    ];
    let statements = [
        include_bytes!("../fixtures/production.statement"),
        include_bytes!("../fixtures/counter.statement"),
        include_bytes!("../fixtures/leanvm.statement"),
        include_bytes!("../fixtures/leanpcs.statement"),
        include_bytes!("../fixtures/gkr_keccak.statement"),
    ];
    let proofs: &[&[u8]] = &[
        include_bytes!("../fixtures/vmless/production.bin"),
        include_bytes!("../fixtures/vmless/counter.bin"),
        include_bytes!("../fixtures/vmless/leanvm.bin"),
        include_bytes!("../fixtures/vmless/leanpcs.bin"),
        include_bytes!("../fixtures/vmless/gkr_keccak.bin"),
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
            for chain in (0u32..).take(programs.len()) {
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

type SdkExample = (
    starkryoshka_sdk::Blueprint,
    starkryoshka_sdk::Inputs,
    std::vec::Vec<u64>,
);

/// The deterministic SDK circuit and public words behind `sdk_blueprint`.
/// Append a checked sum to a depth-two tree with one occupied leaf.
fn sdk_example() -> Result<SdkExample, crate::Error> {
    use starkryoshka_sdk::{CircuitBuilder, Inputs, KeccakMode::Keccak256};
    use std::vec::Vec;

    let mut c = CircuitBuilder::new();
    let a = c.private_word96();
    let b = c.private_word96();
    let sum = c.checked_add96(a, b);
    let limit = c.public_word96();
    c.assert_le96(sum, limit);
    let leaf = c.keccak256(&sum.words());
    let mut frontier = [c.private_digest(), c.const_digest([0; 32])];
    let count = c.public_word64();
    let old = c.merkle_frontier_root_bound(Keccak256, &frontier, count);
    let before = c.public_digest();
    c.assert_eq_digest(old, before);
    let next = c.merkle_frontier_append(Keccak256, &mut frontier, count, leaf);
    let new = c.merkle_frontier_root_bound(Keccak256, &frontier, next);
    let after = c.public_digest();
    c.assert_eq_digest(new, after);
    let bp = c.compile().map_err(|_| crate::Error::Relation)?;

    let hash = |words: &[u64]| {
        let input: Vec<_> = words.iter().flat_map(|w| w.to_le_bytes()).collect();
        let block = starkryoshka_leanpcs::sponge_block(&input, 1);
        core::array::from_fn::<_, 4, _>(|i| u64::from_le_bytes(block.as_chunks().0[i]))
    };
    let left = [7; 4];
    let empty = hash(&[0; 8]);
    let bound = |right, count| {
        let parent = hash(&[left, right].concat());
        let root = hash(&[parent, empty].concat());
        hash(&[
            u64::from_le_bytes(*b"front/v1"),
            root[0],
            root[1],
            root[2],
            root[3],
            count,
        ])
    };
    let inputs = Inputs {
        words: [[u64::MAX, 0, 3, 0], left].concat(),
        bits: std::vec![],
    };
    let mut public = std::vec![10, 1, 1];
    public.extend(bound([0; 4], 1));
    public.extend(bound(hash(&[2, 1]), 2));
    Ok((bp, inputs, public))
}

struct SdkFixture {
    metadata: &'static str,
    statement: &'static [u8; 65],
    proof: &'static [u8],
}

const SDK_POSEIDON2: SdkFixture = SdkFixture {
    metadata: include_str!("../fixtures/sdk_blueprint.json"),
    statement: include_bytes!("../fixtures/sdk_blueprint.statement"),
    proof: include_bytes!("../fixtures/vmless/sdk_blueprint.bin"),
};
const SDK_KECCAK: SdkFixture = SdkFixture {
    metadata: include_str!("../fixtures/sdk_blueprint_keccak.json"),
    statement: include_bytes!("../fixtures/sdk_blueprint_keccak.statement"),
    proof: include_bytes!("../fixtures/vmless/sdk_blueprint_keccak.bin"),
};

impl SdkFixture {
    /// Check the pinned statement, registration and proof. Return the inner program key.
    fn check(&self, hash: fn(&[u64]) -> [u8; 32]) -> Result<[u8; 32], crate::Error> {
        use crate::Error;
        use starkryoshka_rvm::registry::chain_vkey;
        use starkryoshka_transcript::poseidon2::decode;

        // The pinned statement must stay tied to the deterministic SDK example.
        let (bp, inputs, public) = sdk_example()?;
        assert!(bp.eval_native(&inputs, &public));
        let pvh = hash(&public);

        let metadata: serde_json::Value =
            serde_json::from_str(self.metadata).map_err(|_| Error::Encoding)?;
        let bytes = |field: &serde_json::Value| {
            let hex = field
                .as_str()
                .and_then(|x| x.strip_prefix("0x"))
                .ok_or(Error::Encoding)?;
            let mut raw = [0; 32];
            hex::decode_to_slice(hex, &mut raw).map_err(|_| Error::Encoding)?;
            Ok::<_, Error>(raw)
        };
        let programs = metadata["programs"].as_array().ok_or(Error::Encoding)?;
        assert_eq!(programs.len(), 3);
        let chain = programs
            .iter()
            .map(|entry| decode(&bytes(entry)?).ok_or(Error::Encoding))
            .collect::<Result<std::vec::Vec<_>, _>>()?;
        let vk = bytes(&metadata["vk"])?;
        let v = chain_vkey(&chain, &vk);
        assert_eq!(v, bytes(&metadata["v"])?);
        assert_eq!(self.statement[1..33], v);
        assert_eq!(self.statement[33..], bytes(&metadata["pvh"])?);
        assert_eq!(
            self.statement[33..],
            pvh,
            "SDK example drifted from the pinned statement"
        );
        for i in 0..public.len() {
            let mut changed = public.clone();
            changed[i] ^= 1;
            let changed = hash(&changed);
            assert_ne!(changed, pvh);
            assert!(verify(self.public(changed), self.proof).is_err());
        }
        // Exercise the same statement, framing and proof-section mutations as the other routes.
        check(self.statement, self.proof)?;
        Ok(vk)
    }

    /// The pinned program with the given public values hash.
    fn public(&self, public_values_hash: [u8; 32]) -> PublicInputs {
        PublicInputs {
            zkvm_id: ZkVmId::LeanVm,
            program_vkey: core::array::from_fn(|i| self.statement[1 + i]),
            public_values_hash,
        }
    }
}

#[test]
fn sdk_blueprint_vmless_verifies() -> Result<(), crate::Error> {
    SDK_POSEIDON2
        .check(starkryoshka_rvm::gkr_keccak::blueprint_hash)
        .map(|_| ())
}

#[test]
fn sdk_blueprint_keccak_vmless_verifies() -> Result<(), crate::Error> {
    use starkryoshka_rvm::gkr_keccak::{blueprint_hash, blueprint_keccak_hash};

    // Applications recompute the same digest from the SDK alone.
    let (_, _, public) = sdk_example()?;
    let keccak = blueprint_keccak_hash(&public);
    let poseidon = blueprint_hash(&public);
    assert_eq!(starkryoshka_sdk::blueprint_keccak_hash(&public), keccak);
    let vk = SDK_KECCAK.check(blueprint_keccak_hash)?;
    assert_ne!(vk, SDK_POSEIDON2.check(blueprint_hash)?);

    // Neither mode accepts the other proof, program or digest of the same words.
    for (program, own, other) in [
        (&SDK_KECCAK, keccak, &SDK_POSEIDON2),
        (&SDK_POSEIDON2, poseidon, &SDK_KECCAK),
    ] {
        verify(program.public(own), program.proof)?;
        for hash in [keccak, poseidon] {
            assert!(verify(program.public(hash), other.proof).is_err());
            assert_eq!(
                verify(program.public(hash), program.proof).is_ok(),
                hash == own
            );
        }
    }
    Ok(())
}
