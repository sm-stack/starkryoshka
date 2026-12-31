//! Two or four real client proofs of different systems in one L1 proof.
use super::{check_as, std::vec::Vec};
use crate::{Error, vmless::verify};
use starkryoshka_adapter_common::{PublicInputs, ZkVmId};
use starkryoshka_rvm::{
    aggregate::{
        AGGREGATE_VKEY_V1, Aggregate, Aggregate4, AggregateLeaf, aggregate_l1_statement,
        aggregate_statement,
    },
    registry::chain_vkey,
};
use starkryoshka_transcript::poseidon2::{Digest, decode};

const STATEMENT: &[u8; 65] = include_bytes!("../../fixtures/aggregate.statement");
const PROOF: &[u8] = include_bytes!("../../fixtures/vmless/aggregate.bin");
const STATEMENT4: &[u8; 65] = include_bytes!("../../fixtures/aggregate4.statement");
const PROOF4: &[u8] = include_bytes!("../../fixtures/vmless/aggregate4.bin");

fn bytes(field: &serde_json::Value) -> Result<[u8; 32], Error> {
    let hex = field.as_str().and_then(|x| x.strip_prefix("0x"));
    let mut raw = [0; 32];
    hex::decode_to_slice(hex.ok_or(Error::Encoding)?, &mut raw).map_err(|_| Error::Encoding)?;
    Ok(raw)
}

/// A consumer recomputes the L1 statement from what it knows of each child.
fn leaves<const K: usize>(metadata: &str) -> Result<[AggregateLeaf; K], Error> {
    let metadata: serde_json::Value =
        serde_json::from_str(metadata).map_err(|_| Error::Encoding)?;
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
    let leaves = entries.iter().map(leaf).collect::<Result<Vec<_>, _>>()?;
    leaves.try_into().map_err(|_| Error::Encoding)
}

fn l1(leaves: [AggregateLeaf; 2]) -> Result<PublicInputs, Error> {
    aggregate_l1_statement(&leaves).map_err(|_| Error::Relation)
}

#[test]
fn aggregate_vmless_verifies() -> Result<(), Error> {
    let [first, second] = leaves(include_str!("../../fixtures/aggregate.json"))?;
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

fn l1_of_four(leaves: &[AggregateLeaf; 4]) -> Result<PublicInputs, Error> {
    Aggregate4::l1_statement(leaves).map_err(|_| Error::Relation)
}

/// The unchanged L1 verifier accepts an aggregate of four. Every other claim
/// about its leaves is another statement.
#[test]
fn aggregate4_vmless_verifies() -> Result<(), Error> {
    let four = leaves(include_str!("../../fixtures/aggregate4.json"))?;
    let public = l1_of_four(&four)?;
    assert_eq!(STATEMENT4[0], ZkVmId::Aggregate as u8);
    assert_eq!(STATEMENT4[1..33], public.program_vkey);
    assert_eq!(STATEMENT4[33..], public.public_values_hash);
    check_as(ZkVmId::Aggregate, STATEMENT4, PROOF4)?;

    // leanVM, gkr-keccak, gkr-keccak, leanVM.
    let [first, second, ..] = four;
    assert_eq!(four, [first, second, second, first]);
    assert_ne!(first, second);
    for i in 0..4 {
        let edits: [fn(&mut AggregateLeaf); 3] = [
            |leaf| leaf.zkvm_id = ZkVmId::Zisk,
            |leaf| leaf.chain_vkey[31] ^= 1,
            |leaf| leaf.public_values_hash[31] ^= 1,
        ];
        for edit in edits {
            let mut wrong = four;
            edit(&mut wrong[i]);
            assert!(verify(l1_of_four(&wrong)?, PROOF4).is_err());
        }
        // Another order, which changes a leaf unless both are equal.
        for j in 0..i {
            let mut wrong = four;
            wrong.swap(i, j);
            assert_eq!(verify(l1_of_four(&wrong)?, PROOF4).is_ok(), wrong == four);
        }
    }

    // Neither size passes for the other: not under its programs, not with its
    // commitment and not with its proof.
    let [aggregate, shrink] = Aggregate4::programs();
    let chains = [
        &Aggregate::programs()[..],
        &[aggregate],
        &[shrink],
        &[shrink, aggregate],
        &[Aggregate::KEY.program, shrink],
        &[aggregate, Aggregate::SHRINK_PROGRAM],
    ];
    for chain in chains {
        let program_vkey = chain_vkey(chain, &AGGREGATE_VKEY_V1);
        let wrong = PublicInputs {
            program_vkey,
            ..public
        };
        assert!(verify(wrong, PROOF4).is_err());
    }
    for pair in [[first, second], [second, first]] {
        let two = aggregate_statement(&pair).map_err(|_| Error::Relation)?;
        let wrong = PublicInputs {
            public_values_hash: two.public_values_hash,
            ..public
        };
        assert!(verify(wrong, PROOF4).is_err());
        assert!(verify(l1(pair)?, PROOF4).is_err());
    }
    assert!(verify(public, PROOF).is_err());
    let two = l1(leaves(include_str!("../../fixtures/aggregate.json"))?)?;
    assert!(verify(two, PROOF4).is_err());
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
        gkr_keccak::GkrKeccakMembership,
        layout::Layout,
        leanvm::LeanVm,
        proof::late::{self, Air, MoreWork, Prover},
        recursion::{ProofReader, complete, late::bridge, shrink, shrink_key},
        witness::Trace,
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
        /// Take a first proof to the shape of all children. A replay needs
        /// only the last proof, because every key is compiled without one.
        fn child(
            &self,
            name: &str,
            air: &impl Air,
            key: &late::Key,
            public: PublicInputs,
            first: impl FnOnce() -> Result<Vec<u8>>,
        ) -> Result<Normalized> {
            let (statement, bridge_key) =
                registered_bridge(Policy::AGG_BRIDGE_N22, air, key, public)?;
            let shrunk = shrink_key(Policy::AGG_SHRINK_N20, &bridge_key)?;
            assert_eq!(shrunk, agg::Child::key(shrunk.program));
            let inner = rvm::recursion::outer_statement(&bridge_key, statement);
            let proof = if self.prove {
                let (bound, circuit) = bridge(air, key, public, Some(&first()?))?;
                assert_eq!(bound, statement);
                let compiled = complete(bridge_key.policy, circuit)?;
                assert_eq!(compiled.program_digest(), bridge_key.program);
                let start = Instant::now();
                let n22 = rvm::prove(&bridge_key, statement, &compiled.trace())?;
                drop(compiled);
                rvm::verify(&bridge_key, statement, &n22)?;
                std::println!(
                    "bridge of {name} {} bytes in {:?}",
                    n22.len(),
                    start.elapsed()
                );
                let (bound, circuit) = shrink(&bridge_key, statement, &mut ProofReader::new(&n22))?;
                assert_eq!(bound, inner);
                let compiled = complete(shrunk.policy, circuit)?;
                assert_eq!(compiled.program_digest(), shrunk.program);
                self.layer(name, &shrunk, inner, || compiled.trace())?
            } else {
                self.layer(name, &shrunk, inner, || unreachable!())?
            };
            Ok(Normalized {
                chain: [key.program(air)?, bridge_key.program, shrunk.program],
                vk: public.program_vkey,
                public: inner,
                proof,
            })
        }
        /// The pinned leanVM proof as a child of either aggregate.
        fn leanvm(&self) -> Result<Normalized> {
            let (key, public, _) = track2::inputs(&self.dir)?;
            self.child("aggregate_leanvm.n20", &LeanVm, &key, public, || {
                self.read("leanvm.n25")
            })
        }
    }

    impl Normalized {
        fn child(&self) -> agg::Child<'_> {
            agg::Child {
                program: self.chain[2],
                public: self.public,
                proof: ProofReader::new(&self.proof),
            }
        }
        fn leaf(&self) -> AggregateLeaf {
            let leaf = AggregateLeaf::new(&self.chain[2], self.public);
            assert_eq!(leaf.chain_vkey, chain_vkey(&self.chain, &self.vk));
            leaf
        }
    }

    /// Key and statement of a gkr-keccak client whose fixed table is pinned.
    fn gkr_keccak_inputs(
        run: &Run,
        exec: &rvm::gkr_keccak::Execution,
        air: &impl Air,
    ) -> Result<(late::Key, PublicInputs)> {
        let commitment = read_commitment(&run.dir.join("gkr_keccak.key"))?;
        let key = exec.key(commitment);
        let public = PublicInputs {
            zkvm_id: air.zkvm_id(),
            program_vkey: key.vk(air)?,
            public_values_hash: exec.pvh,
        };
        Ok((key, public))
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
        let leanvm = run.leanvm()?;
        let exec = rvm::gkr_keccak::fixture::execution()?;
        let air = exec.air();
        let (key, public) = gkr_keccak_inputs(&run, &exec, &air)?;
        drop(exec);
        let gkr_keccak = run.child("aggregate_gkr_keccak.n20", &air, &key, public, || {
            run.read("gkr_keccak.n25")
        })?;

        let normalized = [&leanvm, &gkr_keccak];
        let leaves = normalized.map(Normalized::leaf);
        // Different systems. The last program is the same for all bridges of
        // one layout, because it reads their program from the statement.
        assert_ne!(leanvm.chain[..2], gkr_keccak.chain[..2]);
        assert_ne!(leaves[0].chain_vkey, leaves[1].chain_vkey);

        assert_eq!(agg::key()?, Aggregate::KEY);
        let (statement, machine) = agg::aggregate(normalized.map(Normalized::child))?;
        // The machine of the real children, also when only replaying.
        let trace = machine.trace();
        drop(machine);
        let proved = (Aggregate::KEY, Aggregate::programs());
        chain(
            &run,
            "aggregate",
            &normalized,
            proved,
            (statement, trace),
            l1(leaves)?,
        )
    }

    /// The first proof with the work that a batch of four requires. Its key,
    /// and so its leaf, differ from those of the pinned proof.
    fn strong_gkr_keccak(run: &Run) -> Result<Normalized> {
        let exec = rvm::gkr_keccak::fixture::execution()?;
        let weak: GkrKeccakMembership = exec.air();
        let air = MoreWork::new(weak).ok_or("schedule")?;
        assert!(Aggregate4::admits(&air) && !Aggregate4::admits(&weak));
        let (key, public) = gkr_keccak_inputs(run, &exec, &air)?;
        let (weak_key, weak_public) = gkr_keccak_inputs(run, &exec, &weak)?;
        // The same fixed table and client, but another key for more work.
        assert_eq!(key.fixed, weak_key.fixed);
        assert_ne!(public.program_vkey, weak_public.program_vkey);
        assert!(agg::leaf_programs4(&weak, &weak_key).is_err());
        let pinned = run.read("gkr_keccak.n25")?;
        late::verify(&weak, &weak_key, weak_public, &pinned)?;
        assert!(late::verify(&air, &key, public, &pinned).is_err());
        assert!(late::verify(&air, &key, weak_public, &pinned).is_err());
        assert!(bridge(&air, &key, public, Some(&pinned)).is_err());

        let programs = agg::leaf_programs4(&air, &key)?;
        let first = move || -> Result<Vec<u8>> {
            let start = Instant::now();
            let base = exec.base()?;
            let fixed = late::FixedCommitment::new(&air, base.columns[0].clone())?;
            assert_eq!(fixed.commitment(), key.fixed);
            let n25 = late::prove_prepared(&air, &key, public, &exec, Some(&fixed), (base, None))?;
            late::verify(&air, &key, public, &n25)?;
            assert!(late::verify(&weak, &weak_key, weak_public, &n25).is_err());
            std::println!("first proof {} bytes in {:?}", n25.len(), start.elapsed());
            Ok(n25)
        };
        let child = run.child("aggregate4_gkr_keccak.n20", &air, &key, public, first)?;
        assert_eq!(child.chain, programs);
        Ok(child)
    }

    /// Two systems, each twice. Both kinds of leaf are admitted with their
    /// client errors as `soundcalc_wrapper/aggregate.py` states them.
    fn pipeline4(prove: bool) -> Result {
        let run = Run::new(prove);
        let gkr_keccak = strong_gkr_keccak(&run)?;
        let leanvm = run.leanvm()?;
        let normalized = [&leanvm, &gkr_keccak, &gkr_keccak, &leanvm];
        let leaves = normalized.map(Normalized::leaf);

        assert_eq!(agg::key4()?, Aggregate4::KEY);
        let (statement, machine) = agg::aggregate4(normalized.map(Normalized::child))?;
        let trace = machine.trace();
        drop(machine);
        let proved = (Aggregate4::KEY, Aggregate4::programs());
        let outer = l1_of_four(&leaves)?;
        chain(
            &run,
            "aggregate4",
            &normalized,
            proved,
            (statement, trace),
            outer,
        )
    }

    /// Prove or replay an aggregate and the frozen layers above it.
    fn chain<M: rvm::air::Air>(
        run: &Run,
        name: &str,
        normalized: &[&Normalized],
        (key, programs): (Key<M>, [Digest; 2]),
        (statement, trace): (PublicInputs, Trace<M>),
        l1: PublicInputs,
    ) -> Result {
        let compiled = Key {
            policy: key.policy,
            layout: trace.layout,
            program: trace.program,
        };
        assert_eq!(compiled, key);
        assert_eq!(compiled.description()?, key.description()?);
        assert_eq!(programs[0], key.program);
        let n22 = run.layer(&format!("{name}.n22"), &key, statement, || trace)?;

        let key20 = Key {
            policy: Policy::SHRINK_N20,
            layout: Layout::SHRINK_N20,
            program: programs[1],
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
        let n20 = run.layer(&format!("{name}.n20"), &key20, inner, || compiled.trace())?;

        let (outer, table) = rvm::fixed::materialize(key20.program, inner, &n20)?;
        assert_eq!(outer, l1);
        let start = Instant::now();
        let (n19, n17) = if run.prove {
            let (core, checked) = vmless::prove_checked_core(outer, &table)?;
            (core, checked.prove()?)
        } else {
            (
                run.read(&format!("{name}.n19"))?,
                run.read(&format!("vmless/{name}.bin"))?,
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
        run.check(&format!("{name}.n19"), &n19)?;
        run.check(&format!("vmless/{name}.bin"), &n17)?;

        let mut raw = std::vec![outer.zkvm_id as u8];
        raw.extend(outer.program_vkey);
        raw.extend(outer.public_values_hash);
        run.check(&format!("{name}.statement"), &raw)?;
        let entry = |n: &&Normalized| {
            format!(
                "    {{\n      \"zkvmId\": {},\n      \"programs\": [{}],\n      \"vk\": \"0x{}\",\n      \"pvh\": \"0x{}\"\n    }}",
                n.public.zkvm_id as u8,
                list(&n.chain),
                hex::encode(n.vk),
                hex::encode(n.public.public_values_hash)
            )
        };
        let entries: Vec<_> = normalized.iter().map(entry).collect();
        let json = format!(
            "{{\n  \"leaves\": [\n{}\n  ],\n  \"programs\": [{}],\n  \"vk\": \"0x{}\",\n  \"pvh\": \"0x{}\",\n  \"v\": \"0x{}\"\n}}\n",
            entries.join(",\n"),
            list(&programs),
            hex::encode(AGGREGATE_VKEY_V1),
            hex::encode(outer.public_values_hash),
            hex::encode(outer.program_vkey)
        );
        run.check(&format!("{name}.json"), json.as_bytes())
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

    #[test]
    #[ignore = "prove a first proof with more work, four children, the aggregate and its chain"]
    fn generate_aggregate4_chain() -> Result {
        pipeline4(true)
    }

    #[test]
    #[cfg_attr(debug_assertions, ignore = "replay all stages in release")]
    fn aggregate4_chain_verifies() -> Result {
        pipeline4(false)
    }
}
