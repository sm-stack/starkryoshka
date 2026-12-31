//! The proof stages shared by `cuda-prove` and the wrap service: registered
//! wiring for the first proof, then bridge n22, n20, n19 and n17.
use crate::{Result, budget::Budget, lane};
use starkryoshka_adapter_common::PublicInputs;
use starkryoshka_field::Fp;
use starkryoshka_l1_verifier::vmless;
use starkryoshka_rvm::{
    self as rvm, Key, Policy, RvmError,
    leanvm::Wiring,
    proof::late,
    recursion::{
        ProofReader, complete,
        late::{bridge, build_bridge},
        shrink, shrink_key,
    },
};
use starkryoshka_transcript::{phase, prover_pool};
use std::sync::{Arc, OnceLock};

// Peak device GiB of each stage beyond the shared tables, rounded up from
// the table dimensions. The n20 trees span 2^28 points at rate 1/256.
/// First proof at n25, excluding its registered fixed tree.
pub const N25_GIB: u64 = 13;
/// Registered n25 wiring: coefficients, codeword and tree.
pub const FIXED_GIB: u64 = 3;
/// First proof at n26. Its live tables take 16 GiB. This also covers the peak
/// of 25.47 GiB that the whole device reached for one n26 proof of SP1.
pub const N26_GIB: u64 = 20;
/// Registered n26 wiring. Both sizes have codewords of 2^28 elements.
pub const FIXED_N26_GIB: u64 = 4;
const BRIDGE_GIB: u64 = 3;
const SHRINK_GIB: u64 = 8;
const OUTER_GIB: u64 = 1;

/// The device stream of one wrap.
#[derive(Clone, Copy)]
pub struct Lane<'a> {
    pub index: usize,
    /// Present only when other wraps share the device.
    pub budget: Option<&'a Budget>,
}
impl Lane<'_> {
    /// Run one accelerated stage on this wrap's lane. The wait for device
    /// memory stays outside the pool, whose workers all wraps share.
    pub fn run<T: Send>(&self, gib: u64, f: impl FnOnce() -> T + Send) -> Result<T> {
        let _permit = self.budget.map(|b| b.acquire(gib << 30));
        Ok(prover_pool()?.install(|| lane::scoped(self.index, f)))
    }
}

/// Fixed wiring with its commitment resident on the device.
pub struct Fixed {
    pub table: Arc<Vec<Fp>>,
    pub key: late::Key,
    pub commitment: late::FixedCommitment,
    /// Lets later proofs of the same program skip rebuilding the table.
    pub wiring: Option<Wiring>,
}
impl Fixed {
    /// What [`late::Prover::base_with`] needs to reuse the table.
    pub fn registered(&self) -> Option<(&Arc<Vec<Fp>>, Wiring)> {
        self.wiring.map(|wiring| (&self.table, wiring))
    }
}

/// Replace a rebuilt table by the registered one, or fail if they differ. A
/// table that already is the registered one needs no comparison.
pub fn reuse(registered: &Arc<Vec<Fp>>, table: &mut Arc<Vec<Fp>>) -> Result<()> {
    use rayon::prelude::*;
    if Arc::ptr_eq(registered, table) {
        return Ok(());
    }
    let same = registered.len() == table.len()
        && prover_pool()?.install(|| {
            let pairs = registered.par_chunks(1 << 16);
            pairs.zip(table.par_chunks(1 << 16)).all(|(a, b)| a == b)
        });
    if !same {
        return Err("fixed table differs from its registration".into());
    }
    *table = registered.clone();
    Ok(())
}

/// Bridge and shrink keys of one inner program, built by its first wrap.
#[derive(Clone, Copy)]
pub struct Keys {
    program_vkey: [u8; 32],
    statement: PublicInputs,
    pub bridge: Key,
    pub shrink: Key,
}

/// Receives each proof as soon as it exists. An error stops the wrap.
pub trait Observer {
    /// Stages count from zero, the first proof.
    fn proof(&mut self, stage: usize, bytes: &[u8]) -> Result<()>;
    /// The L1 statement, before the last two proofs.
    fn outer(&mut self, _: PublicInputs) -> Result<()> {
        Ok(())
    }
}

/// The four stages behind the first proof.
pub struct Tail<'a> {
    pub lane: Lane<'a>,
    pub keys: &'a OnceLock<Keys>,
    /// Add the native checks of the first three proofs.
    pub verify_intermediate: bool,
}
impl Tail<'_> {
    /// Compress a first proof to the L1 proof and verify the result.
    pub fn finish(
        &self,
        air: &(impl late::Air + Sync),
        key: late::Key,
        public: PublicInputs,
        proof: Vec<u8>,
        observer: &mut impl Observer,
    ) -> Result<(PublicInputs, Keys, Vec<u8>)> {
        observer.proof(0, &proof)?;
        let timer = phase("prep");
        let pool = prover_pool()?;
        let keys = self.keys.get().copied();
        let keys = keys.filter(|k| k.program_vkey == public.program_vkey);
        let (trusted, actual) = pool.install(|| {
            rayon::join(
                || {
                    if let Some(mut keys) = keys {
                        keys.statement.public_values_hash = public.public_values_hash;
                        return Ok((keys.statement, keys.bridge));
                    }
                    let (statement, blank) = bridge(air, &key, public, None)?;
                    let machine = complete(Policy::BRIDGE_N22, blank)?;
                    Ok::<_, RvmError>((
                        statement,
                        Key {
                            policy: Policy::BRIDGE_N22,
                            layout: machine.layout,
                            program: machine.program_digest(),
                        },
                    ))
                },
                || {
                    let (bound, circuit) = if self.verify_intermediate {
                        bridge(air, &key, public, Some(&proof))?
                    } else {
                        build_bridge(air, &key, public, Some(&proof))?
                    };
                    Ok::<_, RvmError>((bound, complete(Policy::BRIDGE_N22, circuit)?.trace()))
                },
            )
        });
        let (statement, bridge_key) = trusted?;
        // Trace construction already hashed the program to populate memory.
        let (bound, trace) = actual?;
        if bound != statement || trace.program != bridge_key.program {
            return Err("bridge binding".into());
        }
        drop(timer);
        let proof = self
            .lane
            .run(BRIDGE_GIB, || rvm::prove(&bridge_key, statement, &trace))??;
        drop(trace);
        if self.verify_intermediate {
            let _timer = phase("verify");
            rvm::verify(&bridge_key, statement, &proof)?;
        }
        observer.proof(1, &proof)?;

        let timer = phase("prep");
        let (key20, actual) = pool.install(|| {
            rayon::join(
                || {
                    keys.map_or_else(
                        || shrink_key(Policy::SHRINK_N20, &bridge_key),
                        |keys| Ok(keys.shrink),
                    )
                },
                || {
                    let (n20, circuit) =
                        shrink(&bridge_key, statement, &mut ProofReader::new(&proof))?;
                    Ok::<_, RvmError>((n20, complete(Policy::SHRINK_N20, circuit)?.trace()))
                },
            )
        });
        let key20 = key20?;
        let (n20, trace) = actual?;
        if trace.program != key20.program {
            return Err("shrink binding".into());
        }
        let keys = Keys {
            program_vkey: public.program_vkey,
            statement,
            bridge: bridge_key,
            shrink: key20,
        };
        self.keys.get_or_init(|| keys);
        drop(timer);
        let proof = self
            .lane
            .run(SHRINK_GIB, || rvm::prove(&key20, n20, &trace))??;
        drop(trace);
        if self.verify_intermediate {
            let _timer = phase("verify");
            rvm::verify(&key20, n20, &proof)?;
        }
        observer.proof(2, &proof)?;

        let timer = phase("prep");
        let (outer, table) = rvm::fixed::materialize_proved(&key20, n20, &proof)?;
        if outer.zkvm_id != public.zkvm_id {
            return Err("outer statement binding".into());
        }
        observer.outer(outer)?;
        drop(timer);
        let (core, checked) = self
            .lane
            .run(OUTER_GIB, || vmless::prove_checked_core(outer, &table))??;
        observer.proof(3, &core)?;
        let proof = self.lane.run(OUTER_GIB, || checked.prove())??;
        {
            let _timer = phase("verify");
            vmless::verify(outer, &proof)?;
        }
        observer.proof(4, &proof)?;
        Ok((outer, keys, proof))
    }
}

#[test]
fn registered_wiring_is_reused_only_for_the_same_table() -> Result<()> {
    let registered = Arc::new(vec![Fp::ONE; 3 << 16]);
    let mut table = Arc::new(registered.to_vec());
    reuse(&registered, &mut table)?;
    assert!(Arc::ptr_eq(&registered, &table));
    for i in [0, 1 << 16, (3 << 16) - 1] {
        let mut other = registered.to_vec();
        other[i] = Fp::TWO;
        assert!(reuse(&registered, &mut Arc::new(other)).is_err());
    }
    let short = registered[1..].to_vec();
    assert!(reuse(&registered, &mut Arc::new(short)).is_err());
    Ok(())
}
