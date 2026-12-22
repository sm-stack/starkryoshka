//! Same saved inputs and mutations for the native and Wasm runners.
use starkryoshka_wrapper_core::{
    Digest, PublicInputs, SetupMode, WrapMode, ZkVmId,
    mini::{Error, Fixed, Policy},
};
use std::collections::BTreeMap;

pub type Result = std::result::Result<(), Box<dyn std::error::Error>>;

struct Vector {
    policy: Policy,
    public: PublicInputs,
    frontier: Vec<Digest>,
    proof: Vec<u8>,
}

impl Vector {
    fn read(case: usize) -> std::result::Result<Self, Box<dyn std::error::Error>> {
        macro_rules! fixture {
            ($name:literal) => {
                include_str!(concat!(
                    "../../../../contracts/test/fixtures/e2e-fast-",
                    $name,
                    ".json"
                ))
            };
        }
        let data = [
            fixture!("direct"),
            fixture!("direct-zk"),
            fixture!("tree"),
            fixture!("tree-zk"),
        ];
        let policy = Policy::test_only(
            if case & 1 == 0 {
                WrapMode::NonZk
            } else {
                WrapMode::Zk
            },
            if case < 2 {
                SetupMode::DirectEval
            } else {
                SetupMode::CommittedTree
            },
        );
        let f: BTreeMap<String, String> = serde_json::from_str(data[case])?;
        let get = |key: &str| hex::decode(&f[key][2..]);
        assert_eq!(get("params")?, policy.param_digest()?);
        assert_eq!(get("setupRoot")?, policy.setup_root());
        let public = PublicInputs {
            zkvm_id: ZkVmId::Zisk,
            program_vkey: get("programVkey")?.try_into().map_err(|_| "bad key")?,
            public_values_hash: get("publicValuesHash")?
                .try_into()
                .map_err(|_| "bad digest")?,
        };
        let bytes = get("frontier")?;
        let (nodes, tail) = bytes.as_chunks::<32>();
        assert_eq!(tail.len(), 0);
        Ok(Self {
            policy,
            public,
            frontier: nodes.to_vec(),
            proof: get("proof")?,
        })
    }
    fn fixed(&self) -> Fixed<'_> {
        Fixed {
            root: self.policy.setup_root(),
            frontier: (!self.frontier.is_empty()).then_some(&self.frontier),
        }
    }
}

pub fn check(case: usize) -> Result {
    let mut v = Vector::read(case)?;
    let p = v.policy;
    let public = v.public;
    let fixed = v.fixed();
    p.verify(public, fixed, &v.proof)?;
    assert!(
        Policy::new(p.mode, p.setup)
            .verify(public, fixed, &v.proof)
            .is_err()
    );
    for other in [case ^ 1, case ^ 2] {
        let wrong = Vector::read(other)?;
        assert!(
            wrong
                .policy
                .verify(public, wrong.fixed(), &v.proof)
                .is_err()
        );
    }
    let mut bad = public;
    bad.zkvm_id = ZkVmId::Sp1;
    assert!(p.verify(bad, fixed, &v.proof).is_err());
    bad = public;
    bad.program_vkey[31] ^= 1;
    assert!(p.verify(bad, fixed, &v.proof).is_err());
    bad = public;
    bad.public_values_hash[31] ^= 1;
    assert!(p.verify(bad, fixed, &v.proof).is_err());

    // Root, zerocheck rounds and values (plus the two ZK masks), then WHIR.
    let zk = usize::from(p.mode == WrapMode::Zk);
    let pcs = 32 + 24 * (12 * 8 + 8 + 2 * zk);
    let mut proof = v.proof.clone();
    let mut flip = |i: usize| {
        proof[i] ^= 1;
        assert!(p.verify(public, fixed, &proof).is_err(), "accepted {i}");
        proof[i] ^= 1;
    };
    for i in [
        31,
        32 + 47,
        pcs - 1,
        pcs + 23,
        v.proof.len() / 2,
        v.proof.len() - 1,
    ] {
        flip(i);
    }
    if zk == 1 {
        flip(32 + 23);
    }
    assert!(p.verify(public, fixed, &proof[..proof.len() - 1]).is_err());
    assert!(p.verify(public, fixed, &proof[..31]).is_err());
    proof.push(0);
    assert!(matches!(
        p.verify(public, fixed, &proof),
        Err(Error::Whir(starkryoshka_whir::Error::Encoding))
    ));
    let mut wrong = fixed;
    wrong.root[0] ^= 1;
    assert!(p.verify(public, wrong, &v.proof).is_err());
    if p.setup == SetupMode::CommittedTree {
        v.frontier[0][0] ^= 1;
        assert!(p.verify(public, v.fixed(), &v.proof).is_err());
    }
    Ok(())
}
