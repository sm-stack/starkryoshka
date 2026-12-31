//! Two real client proofs of different systems in one L1 proof.
use super::check_as;
use crate::{Error, vmless::verify};
use starkryoshka_adapter_common::{PublicInputs, ZkVmId};
use starkryoshka_rvm::{
    aggregate::{AGGREGATE_VKEY_V1, Aggregate, AggregateLeaf, aggregate_l1_statement},
    registry::chain_vkey,
};
use starkryoshka_transcript::poseidon2::{Digest, decode};

const STATEMENT: &[u8; 65] = include_bytes!("../../fixtures/aggregate.statement");
const PROOF: &[u8] = include_bytes!("../../fixtures/vmless/aggregate.bin");

fn metadata() -> Result<serde_json::Value, Error> {
    serde_json::from_str(include_str!("../../fixtures/aggregate.json")).map_err(|_| Error::Encoding)
}

fn bytes(field: &serde_json::Value) -> Result<[u8; 32], Error> {
    let hex = field.as_str().and_then(|x| x.strip_prefix("0x"));
    let mut raw = [0; 32];
    hex::decode_to_slice(hex.ok_or(Error::Encoding)?, &mut raw).map_err(|_| Error::Encoding)?;
    Ok(raw)
}

/// A consumer recomputes the L1 statement from what it knows of each child.
fn leaves() -> Result<[AggregateLeaf; 2], Error> {
    let metadata = metadata()?;
    let leaf = |entry: &serde_json::Value| {
        let programs = entry["programs"].as_array().ok_or(Error::Encoding)?;
        assert_eq!((entry["zkvmId"].as_u64(), programs.len()), (Some(3), 3));
        let mut chain = [Digest::default(); 3];
        for (digest, program) in chain.iter_mut().zip(programs) {
            *digest = decode(&bytes(program)?).ok_or(Error::Encoding)?;
        }
        Ok::<_, Error>(AggregateLeaf {
            zkvm_id: ZkVmId::LeanVm,
            chain_vkey: chain_vkey(&chain, &bytes(&entry["vk"])?),
            public_values_hash: bytes(&entry["pvh"])?,
        })
    };
    let entries = metadata["leaves"].as_array().ok_or(Error::Encoding)?;
    assert_eq!(entries.len(), 2);
    Ok([leaf(&entries[0])?, leaf(&entries[1])?])
}

fn l1(leaves: [AggregateLeaf; 2]) -> Result<PublicInputs, Error> {
    aggregate_l1_statement(&leaves).map_err(|_| Error::Relation)
}

#[test]
fn aggregate_vmless_verifies() -> Result<(), Error> {
    let [first, second] = leaves()?;
    let public = l1([first, second])?;
    assert_eq!(STATEMENT[0], ZkVmId::Aggregate as u8);
    assert_eq!(STATEMENT[1..33], public.program_vkey);
    assert_eq!(STATEMENT[33..], public.public_values_hash);
    check_as(ZkVmId::Aggregate, STATEMENT, PROOF)?;

    for zkvm_id in [ZkVmId::LeanVm, ZkVmId::Airbender] {
        assert!(verify(PublicInputs { zkvm_id, ..public }, PROOF).is_err());
    }
    // The key of the aggregate program is not the key of its chain.
    let unchained = PublicInputs {
        program_vkey: AGGREGATE_VKEY_V1,
        ..public
    };
    assert!(verify(unchained, PROOF).is_err());
    let [aggregate, shrink] = Aggregate::programs();
    for chain in [&[aggregate][..], &[shrink], &[shrink, aggregate]] {
        let program_vkey = chain_vkey(chain, &AGGREGATE_VKEY_V1);
        let wrong = PublicInputs {
            program_vkey,
            ..public
        };
        assert!(verify(wrong, PROOF).is_err());
    }
    for wrong in [[second, first], [first, first], [second, second]] {
        assert!(verify(l1(wrong)?, PROOF).is_err());
    }
    for i in 0..2 {
        let edits: [fn(&mut AggregateLeaf); 3] = [
            |leaf| leaf.zkvm_id = ZkVmId::Zisk,
            |leaf| leaf.chain_vkey[31] ^= 1,
            |leaf| leaf.public_values_hash[31] ^= 1,
        ];
        for edit in edits {
            let mut wrong = [first, second];
            edit(&mut wrong[i]);
            assert!(verify(l1(wrong)?, PROOF).is_err());
        }
    }
    // Each child alone has its own L1 proof under another chain.
    for leaf in [first, second] {
        let alone = PublicInputs {
            zkvm_id: leaf.zkvm_id,
            program_vkey: leaf.chain_vkey,
            public_values_hash: leaf.public_values_hash,
        };
        assert!(verify(alone, PROOF).is_err());
    }
    Ok(())
}

#[cfg(feature = "prover")]
mod chain {
    use super::super::{
        leanpcs::{read_commitment, registered_bridge},
        track2,
    };
    use super::*;
    use crate::vmless;
    use starkryoshka_rvm::{
        self as rvm, Key, Policy, aggregate as agg,
        layout::Layout,
        leanvm::LeanVm,
        proof::late::{self, Air},
        recursion::{ProofReader, complete, late::bridge, shrink, shrink_key},
    };
    use starkryoshka_transcript::poseidon2::encode;
    use std::{format, fs, path::PathBuf, string::String, time::Instant, vec::Vec};

    type Result<T = ()> = core::result::Result<T, std::boxed::Box<dyn std::error::Error>>;

    /// Proves each layer, or replays its fixture.
    struct Run {
        dir: PathBuf,
        prove: bool,
        output: Option<PathBuf>,
    }

    struct Normalized {
        chain: [Digest; 3],
        vk: [u8; 32],
        public: PublicInputs,
        proof: Vec<u8>,
    }

    impl Run {
        fn new(prove: bool) -> Self {
            Self {
                dir: track2::fixture_dir(),
                prove,
                output: std::env::var_os("AGGREGATE_OUTPUT")
                    .filter(|_| prove)
                    .map(PathBuf::from),
            }
        }
        fn read(&self, name: &str) -> Result<Vec<u8>> {
            Ok(fs::read(self.dir.join(name))?)
        }
        /// Compare with the pinned fixture, or export to the given directory.
        fn check(&self, name: &str, bytes: &[u8]) -> Result {
            if let Some(output) = &self.output {
                let path = output.join(name);
                fs::create_dir_all(path.parent().ok_or("path")?)?;
                fs::write(path, bytes)?;
            } else {
                assert!(self.read(name)? == bytes, "fixture drift {name}");
            }
            Ok(())
        }
        fn layer<M: rvm::air::Air>(
            &self,
            name: &str,
            key: &Key<M>,
            public: PublicInputs,
            trace: impl FnOnce() -> rvm::witness::Trace<M>,
        ) -> Result<Vec<u8>> {
            let start = Instant::now();
            let bytes = if self.prove {
                rvm::prove(key, public, &trace())?
            } else {
                self.read(name)?
            };
            rvm::verify(key, public, &bytes)?;
            std::println!("{name} {} bytes in {:?}", bytes.len(), start.elapsed());
            self.check(name, &bytes)?;
            Ok(bytes)
        }
        /// Take a client proof to the shape of all children. A replay needs
        /// only the last proof, because every key is compiled without one.
        fn child(
            &self,
            route: &str,
            air: &impl Air,
            key: &late::Key,
            public: PublicInputs,
        ) -> Result<Normalized> {
            let (statement, bridge_key) =
                registered_bridge(Policy::AGG_BRIDGE_N22, air, key, public)?;
            let shrunk = shrink_key(Policy::AGG_SHRINK_N20, &bridge_key)?;
            assert_eq!(shrunk, agg::Child::key(shrunk.program));
            let inner = rvm::recursion::outer_statement(&bridge_key, statement);
            let name = format!("aggregate_{route}.n20");
            let proof = if self.prove {
                let n25 = self.read(&format!("{route}.n25"))?;
                let (bound, circuit) = bridge(air, key, public, Some(&n25))?;
                assert_eq!(bound, statement);
                let compiled = complete(bridge_key.policy, circuit)?;
                assert_eq!(compiled.program_digest(), bridge_key.program);
                let start = Instant::now();
                let n22 = rvm::prove(&bridge_key, statement, &compiled.trace())?;
                drop(compiled);
                rvm::verify(&bridge_key, statement, &n22)?;
                std::println!("{route} n22 {} bytes in {:?}", n22.len(), start.elapsed());
                let (bound, circuit) = shrink(&bridge_key, statement, &mut ProofReader::new(&n22))?;
                assert_eq!(bound, inner);
                let compiled = complete(shrunk.policy, circuit)?;
                assert_eq!(compiled.program_digest(), shrunk.program);
                self.layer(&name, &shrunk, inner, || compiled.trace())?
            } else {
                self.layer(&name, &shrunk, inner, || unreachable!())?
            };
            Ok(Normalized {
                chain: [key.program(air)?, bridge_key.program, shrunk.program],
                vk: public.program_vkey,
                public: inner,
                proof,
            })
        }
    }

    fn list(programs: &[Digest]) -> String {
        let hex: Vec<_> = programs
            .iter()
            .map(|&d| format!("\"0x{}\"", hex::encode(encode(d))))
            .collect();
        hex.join(", ")
    }

    fn pipeline(prove: bool) -> Result {
        let run = Run::new(prove);
        let (key, public, _) = track2::inputs(&run.dir)?;
        let leanvm = run.child("leanvm", &LeanVm, &key, public)?;

        let exec = rvm::gkr_keccak::fixture::execution()?;
        let air = exec.air();
        let commitment = read_commitment(&run.dir.join("gkr_keccak.key"))?;
        let key = rvm::gkr_keccak::Execution::key(&exec, commitment);
        let public = PublicInputs {
            zkvm_id: air.zkvm_id(),
            program_vkey: key.vk(&air)?,
            public_values_hash: exec.pvh,
        };
        let gkr_keccak = run.child("gkr_keccak", &air, &key, public)?;
        drop(exec);

        let normalized = [&leanvm, &gkr_keccak];
        let children = normalized.map(|n| agg::Child {
            program: n.chain[2],
            public: n.public,
            proof: ProofReader::new(&n.proof),
        });
        let leaves = normalized.map(|n| AggregateLeaf::new(&n.chain[2], n.public));
        for (n, leaf) in normalized.iter().zip(&leaves) {
            assert_eq!(leaf.chain_vkey, chain_vkey(&n.chain, &n.vk));
        }
        // Different systems. The last program is the same for all bridges of
        // one layout, because it reads their program from the statement.
        assert_ne!(leanvm.chain[..2], gkr_keccak.chain[..2]);
        assert_ne!(leaves[0].chain_vkey, leaves[1].chain_vkey);

        let key = Aggregate::KEY;
        assert_eq!(agg::key()?, key);
        let (statement, machine) = agg::aggregate(children)?;
        // The machine of the real children, also when only replaying.
        let trace = machine.trace();
        drop(machine);
        let compiled = Key {
            policy: key.policy,
            layout: trace.layout,
            program: trace.program,
        };
        assert_eq!(compiled, key);
        assert_eq!(compiled.description()?, key.description()?);
        let n22 = run.layer("aggregate.n22", &key, statement, || trace)?;

        let key20 = Key {
            policy: Policy::SHRINK_N20,
            layout: Layout::SHRINK_N20,
            program: Aggregate::SHRINK_PROGRAM,
        };
        assert_eq!(
            shrink_key(Policy::CORE_SHRINK_N19, &key20)?,
            Key::CORE_SHRINK
        );
        let (inner, circuit) = shrink(&key, statement, &mut ProofReader::new(&n22))?;
        let compiled = complete(key20.policy, circuit)?;
        assert_eq!(
            (compiled.layout, compiled.program_digest()),
            (key20.layout, key20.program)
        );
        let n20 = run.layer("aggregate.n20", &key20, inner, || compiled.trace())?;

        let (outer, table) = rvm::fixed::materialize(key20.program, inner, &n20)?;
        assert_eq!(outer, l1(leaves)?);
        let start = Instant::now();
        let (n19, n17) = if prove {
            let (core, checked) = vmless::prove_checked_core(outer, &table)?;
            (core, checked.prove()?)
        } else {
            (
                run.read("aggregate.n19")?,
                run.read("vmless/aggregate.bin")?,
            )
        };
        vmless::verify_core(outer, &n19)?;
        vmless::verify(outer, &n17)?;
        std::println!(
            "n19 {} and n17 {} bytes in {:?}",
            n19.len(),
            n17.len(),
            start.elapsed()
        );
        run.check("aggregate.n19", &n19)?;
        run.check("vmless/aggregate.bin", &n17)?;

        let mut raw = std::vec![outer.zkvm_id as u8];
        raw.extend(outer.program_vkey);
        raw.extend(outer.public_values_hash);
        run.check("aggregate.statement", &raw)?;
        let entries = normalized.map(|n| {
            format!(
                "    {{\n      \"zkvmId\": {},\n      \"programs\": [{}],\n      \"vk\": \"0x{}\",\n      \"pvh\": \"0x{}\"\n    }}",
                n.public.zkvm_id as u8,
                list(&n.chain),
                hex::encode(n.vk),
                hex::encode(n.public.public_values_hash)
            )
        });
        let json = format!(
            "{{\n  \"leaves\": [\n{}\n  ],\n  \"programs\": [{}],\n  \"vk\": \"0x{}\",\n  \"pvh\": \"0x{}\",\n  \"v\": \"0x{}\"\n}}\n",
            entries.join(",\n"),
            list(&Aggregate::programs()),
            hex::encode(AGGREGATE_VKEY_V1),
            hex::encode(outer.public_values_hash),
            hex::encode(outer.program_vkey)
        );
        run.check("aggregate.json", json.as_bytes())
    }

    #[test]
    #[ignore = "prove both children, the aggregate and its chain from pinned client proofs"]
    fn generate_aggregate_chain() -> Result {
        pipeline(true)
    }

    #[test]
    #[cfg_attr(debug_assertions, ignore = "replay all stages in release")]
    fn aggregate_chain_verifies() -> Result {
        pipeline(false)
    }
}
