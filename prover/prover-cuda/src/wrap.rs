//! Wrap indexed proofs of any `Blueprint` into L1 proofs. With the `cuda`
//! feature the stages run on the installed device, otherwise on the CPU.
use crate::{
    budget::{Budget, Permit},
    cache::Cache,
    stages::{FIXED_GIB, Fixed, Keys, Lane, N25_GIB, Observer, Tail, reuse},
};
use starkryoshka_adapter_common::{PublicInputs, ZkVmId};
use starkryoshka_gkr_keccak::{BlueprintVk, SuccinctProof};
use starkryoshka_leanpcs::Poseidon2;
use starkryoshka_rvm::{
    gkr_keccak::BlueprintExecution,
    proof::late::{self, Prover},
    registry::chain_vkey,
};
use starkryoshka_transcript::{phase, poseidon2::encode};
use std::{
    fmt,
    sync::{Arc, Condvar, Mutex, OnceLock, PoisonError},
    time::Instant,
};

/// Digest of the public words that the L1 statement exposes.
pub use starkryoshka_rvm::gkr_keccak::PublicHash as WrapHash;
/// Rate of the submitted proof.
pub use starkryoshka_rvm::leanpcs::RateProfile as WrapProfile;

/// Most wraps that can share the prover's worker pool.
pub const MAX_LANES: usize = 8;
/// Default number of cached keys. A device lowers it to its memory. On the
/// CPU each key keeps a 256 MiB table in RAM and its tree in a scratch file.
pub const DEFAULT_CACHED_VKS: usize = if cfg!(feature = "cuda") { 32 } else { 4 };

/// One indexed proof under its encoded verifying key.
#[derive(Clone, Debug)]
pub struct WrapRequest {
    pub profile: WrapProfile,
    pub hash: WrapHash,
    /// `BlueprintVk::to_bytes`.
    pub vk_bytes: Vec<u8>,
    pub public: Vec<u64>,
    /// `SuccinctProof::to_bytes`.
    pub proof_bytes: Vec<u8>,
}

/// A verified L1 proof and its statement.
#[derive(Clone, Debug)]
pub struct WrapResponse {
    pub zkvm_id: ZkVmId,
    /// Program key of the L1 statement, derived from `inner_vkey` and `chain`.
    pub program_vkey: [u8; 32],
    /// Key of the first recursive proof. Registries store this one.
    pub inner_vkey: [u8; 32],
    /// Programs below the L1 core, innermost first.
    pub chain: Vec<[u8; 32]>,
    pub public_values_hash: [u8; 32],
    pub proof: Vec<u8>,
    /// Wall time of each step in order, including waits for device memory.
    pub stage_ms: Vec<(&'static str, f64)>,
    pub total_ms: f64,
    /// Whether the registered wiring of this key was reused.
    pub cached_fixed: bool,
}

#[derive(Debug, PartialEq, Eq)]
pub enum WrapError {
    /// The key, public words or proof were rejected.
    Invalid(String),
    /// The prover failed on a valid request.
    Internal(String),
}
impl fmt::Display for WrapError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let (Self::Invalid(message) | Self::Internal(message)) = self;
        f.write_str(message)
    }
}
impl std::error::Error for WrapError {}

/// Everything that depends only on the verifying key and public hash.
struct Program {
    fixed: Fixed,
    keys: OnceLock<Keys>,
    // Returned only after the commitment above is gone.
    _memory: Option<Permit<Arc<Budget>>>,
}
// Profile, public hash, key commitment and index root.
type ProgramId = (WrapProfile, WrapHash, [u8; 40], [u8; 32]);

/// Long-lived prover state. Calls to [`Self::wrap`] may run concurrently.
pub struct WrapService {
    lanes: Lanes,
    // Present only with a device.
    budget: Option<Arc<Budget>>,
    programs: Cache<ProgramId, Program>,
}

impl WrapService {
    /// Install the device if this build has one. A process can do so once.
    /// On a device, `max_cached_vks` is lowered to what its memory can hold.
    pub fn new(lanes: usize, max_cached_vks: usize) -> crate::Result<Self> {
        if !(1..=MAX_LANES).contains(&lanes) || max_cached_vks == 0 {
            return Err(
                format!("expected 1..{MAX_LANES} lanes and at least one cached key").into(),
            );
        }
        let (budget, capacity) = if cfg!(feature = "cuda") {
            // Leave room for query buffers and allocator rounding.
            let device = crate::install_lanes(lanes)?;
            let memory = device.available()?.saturating_sub(1 << 30);
            let capacity = resident_capacity(memory, max_cached_vks)?;
            (Some(Arc::new(Budget::new(memory))), capacity)
        } else {
            (None, max_cached_vks)
        };
        Ok(Self {
            lanes: Lanes::new(lanes),
            budget,
            programs: Cache::new(capacity),
        })
    }
    pub fn lanes(&self) -> usize {
        self.lanes.count
    }
    pub fn cached_vks(&self) -> usize {
        self.programs.len()
    }
    pub fn max_cached_vks(&self) -> usize {
        self.programs.capacity()
    }

    /// Verify the submitted proof, prove all five stages afresh and verify the
    /// L1 proof. Blocks until a lane is free. Do not call from a prover worker.
    pub fn wrap(&self, request: &WrapRequest) -> Result<WrapResponse, WrapError> {
        match request.profile {
            WrapProfile::Rate16 => self.admit::<false>(request),
            WrapProfile::Rate4 => self.admit::<true>(request),
        }
    }

    fn admit<const LIGHT: bool>(&self, request: &WrapRequest) -> Result<WrapResponse, WrapError> {
        let mut clock = Clock::start();
        let vk = BlueprintVk::<Poseidon2<LIGHT>>::from_bytes(&request.vk_bytes)
            .map_err(|e| WrapError::Invalid(format!("verifying key: {e}")))?;
        let proof = SuccinctProof::from_bytes(&request.proof_bytes)
            .map_err(|e| WrapError::Invalid(format!("proof: {e}")))?;
        if request.public.len() != vk.public_count() {
            return Err(WrapError::Invalid(format!(
                "expected {} public words, got {}",
                vk.public_count(),
                request.public.len()
            )));
        }
        let lane = self.lanes.acquire();
        clock.lap("queue");
        // This runs `verify_succinct` while recording it.
        let exec = BlueprintExecution::with_public_hash(vk, &request.public, &proof, request.hash)
            .map_err(|e| WrapError::Invalid(format!("proof rejected: {e}")))?;
        clock.lap("client");
        let id = (
            request.profile,
            request.hash,
            vk.commitment(),
            encode(vk.index_root()),
        );
        self.prove(lane.index, id, exec, clock)
            .map_err(|e| WrapError::Internal(e.to_string()))
    }

    fn prove<const LIGHT: bool>(
        &self,
        lane: usize,
        id: ProgramId,
        exec: BlueprintExecution<LIGHT>,
        mut clock: Clock,
    ) -> crate::Result<WrapResponse> {
        let lane = Lane {
            index: lane,
            budget: self.budget.as_deref(),
        };
        let air = exec.air();
        let lease = self.programs.lease(id);
        let timer = phase("prep");
        // The compiler emits the fixed columns together with the witness.
        let mut base = exec.base()?;
        let (program, cached_fixed) = lease.get_or_build(|| {
            let memory = self.budget.as_ref().map(|b| b.reserve(FIXED_GIB << 30));
            let table = base.columns[0].clone();
            // The reservation already covers this commitment.
            let commitment = lane.run(0, || late::FixedCommitment::new(&air, table.clone()))??;
            Ok(Program {
                fixed: Fixed {
                    key: exec.key(commitment.commitment()),
                    table,
                    commitment,
                },
                keys: OnceLock::new(),
                _memory: memory,
            })
        })?;
        let Fixed {
            table,
            key,
            commitment,
        } = &program.fixed;
        if cached_fixed {
            reuse(table, &mut base.columns[0])?;
        }
        let public = PublicInputs {
            zkvm_id: late::Air::zkvm_id(&air),
            program_vkey: key.vk(&air)?,
            public_values_hash: exec.pvh,
        };
        drop(timer);
        clock.lap("prep");
        let first = lane.run(N25_GIB, || {
            late::prove_prepared(&air, key, public, &exec, Some(commitment), (base, None))
        })??;
        drop(exec);
        // The tail ends with `vmless::verify` under the returned statement.
        let tail = Tail {
            lane,
            keys: &program.keys,
            verify_intermediate: false,
        };
        let (outer, keys, proof) = tail.finish(&air, *key, public, first, &mut clock)?;
        let chain = [key.program(&air)?, keys.bridge.program, keys.shrink.program];
        if chain_vkey(&chain, &public.program_vkey) != outer.program_vkey
            || outer.public_values_hash != public.public_values_hash
        {
            return Err("L1 statement differs from the submitted program".into());
        }
        Ok(WrapResponse {
            zkvm_id: outer.zkvm_id,
            program_vkey: outer.program_vkey,
            inner_vkey: public.program_vkey,
            chain: chain.map(encode).to_vec(),
            public_values_hash: outer.public_values_hash,
            proof,
            total_ms: ms(clock.start),
            stage_ms: clock.laps,
            cached_fixed,
        })
    }
}

/// Registered trees that fit beside one first proof, the largest stage.
/// Stages then always make progress, whatever is cached.
fn resident_capacity(memory: u64, requested: usize) -> crate::Result<usize> {
    let fit = memory.saturating_sub(N25_GIB << 30) / (FIXED_GIB << 30);
    if fit == 0 {
        return Err(format!(
            "wrapping needs {} GiB of free device memory, found {:.1}",
            N25_GIB + FIXED_GIB,
            memory as f64 / f64::from(1 << 30)
        )
        .into());
    }
    Ok(requested.min(usize::try_from(fit)?))
}

fn ms(start: Instant) -> f64 {
    start.elapsed().as_secs_f64() * 1000.
}

struct Clock {
    start: Instant,
    last: Instant,
    laps: Vec<(&'static str, f64)>,
}
impl Clock {
    fn start() -> Self {
        let now = Instant::now();
        Self {
            start: now,
            last: now,
            laps: Vec::new(),
        }
    }
    fn lap(&mut self, name: &'static str) {
        self.laps.push((name, ms(self.last)));
        self.last = Instant::now();
    }
}
impl Observer for Clock {
    fn proof(&mut self, stage: usize, _: &[u8]) -> crate::Result<()> {
        self.lap(["n25", "n22", "n20", "n19", "n17"][stage]);
        Ok(())
    }
}

/// Lanes own scratch that a proof writes in place, so each serves one wrap.
struct Lanes {
    count: usize,
    free: Mutex<Vec<usize>>,
    released: Condvar,
}
struct LaneGuard<'a> {
    lanes: &'a Lanes,
    index: usize,
}
impl Lanes {
    fn new(count: usize) -> Self {
        Self {
            count,
            free: Mutex::new((0..count).rev().collect()),
            released: Condvar::new(),
        }
    }
    fn acquire(&self) -> LaneGuard<'_> {
        let mut free = self.free.lock().unwrap_or_else(PoisonError::into_inner);
        loop {
            if let Some(index) = free.pop() {
                return LaneGuard { lanes: self, index };
            }
            let guard = self.released.wait(free);
            free = guard.unwrap_or_else(PoisonError::into_inner);
        }
    }
}
impl Drop for LaneGuard<'_> {
    fn drop(&mut self) {
        let free = self.lanes.free.lock();
        free.unwrap_or_else(PoisonError::into_inner)
            .push(self.index);
        self.lanes.released.notify_one();
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::sdk_example::sdk_example;
    use starkryoshka_l1_verifier::vmless;
    use starkryoshka_sdk::Poseidon2Goldilocks;

    #[test]
    fn cached_trees_leave_room_for_the_largest_stage() {
        let gib = |n: u64| n << 30;
        // A 32 GB card has about 28 GiB left after installation.
        assert_eq!(resident_capacity(gib(28), 32).unwrap(), 5);
        assert_eq!(resident_capacity(gib(28), 2).unwrap(), 2);
        assert_eq!(resident_capacity(gib(16), 32).unwrap(), 1);
        assert_eq!(resident_capacity(gib(200), 32).unwrap(), 32);
        for memory in [0, gib(13), gib(16) - 1] {
            assert!(resident_capacity(memory, 32).is_err());
        }
    }

    #[test]
    fn each_lane_serves_one_wrap() {
        use std::sync::atomic::{AtomicUsize, Ordering::SeqCst};
        let lanes = Lanes::new(3);
        let users: [AtomicUsize; 3] = Default::default();
        std::thread::scope(|scope| {
            for _ in 0..8 {
                scope.spawn(|| {
                    for _ in 0..50 {
                        let lane = lanes.acquire();
                        assert_eq!(users[lane.index].fetch_add(1, SeqCst), 0);
                        std::thread::yield_now();
                        users[lane.index].fetch_sub(1, SeqCst);
                    }
                });
            }
        });
        assert_eq!(lanes.free.lock().unwrap().len(), 3);
    }

    // The device can be installed only once, by the live test.
    #[cfg(not(feature = "cuda"))]
    #[test]
    fn malformed_requests_never_reach_the_prover() {
        assert!(WrapService::new(0, 1).is_err());
        assert!(WrapService::new(MAX_LANES + 1, 1).is_err());
        assert!(WrapService::new(1, 0).is_err());
        let service = WrapService::new(1, 4).unwrap();
        let root = [starkryoshka_field::Fp::ONE; 4];
        let vk = BlueprintVk::<Poseidon2<false>>::from_parts([7; 40], root, 64, 0, 1, 16).unwrap();
        let proof = SuccinctProof::<Poseidon2<false>> {
            proof: starkryoshka_gkr_keccak::Proof {
                root,
                stream: Vec::new(),
                opening: Vec::new(),
            },
        };
        let request = WrapRequest {
            profile: WrapProfile::Rate16,
            hash: WrapHash::Keccak256,
            vk_bytes: vk.to_bytes(),
            public: vec![1],
            proof_bytes: proof.to_bytes(),
        };
        let reject = |change: fn(&mut WrapRequest), message: &str| {
            let mut bad = request.clone();
            change(&mut bad);
            match service.wrap(&bad) {
                Err(WrapError::Invalid(e)) => assert!(e.starts_with(message), "{e}"),
                other => panic!("{message}: {other:?}"),
            }
        };
        reject(|_| (), "proof rejected");
        reject(|r| r.profile = WrapProfile::Rate4, "verifying key");
        reject(|r| r.vk_bytes[20] ^= 1, "verifying key");
        reject(|r| r.proof_bytes.push(0), "proof: ");
        reject(|r| r.public.push(0), "expected 1 public words");
        assert_eq!(service.cached_vks(), 0);
        assert_eq!(service.lanes.free.lock().unwrap().len(), 1);
    }

    /// Client proofs use fresh masks, so the bytes of the pinned L1 proof
    /// belong to one lost client proof. Its statement is reproducible, and the
    /// wrap itself is deterministic for a given client proof.
    #[test]
    #[ignore = "proves all five stages twice, run in release or on a device"]
    fn wrap_sdk_blueprint_keccak_matches_fixture() -> crate::Result<()> {
        const STATEMENT: &[u8; 65] =
            include_bytes!("../../../core/l1-verifier/fixtures/sdk_blueprint_keccak.statement");
        const PROOF: &[u8] =
            include_bytes!("../../../core/l1-verifier/fixtures/vmless/sdk_blueprint_keccak.bin");
        let metadata: serde_json::Value = serde_json::from_str(include_str!(
            "../../../core/l1-verifier/fixtures/sdk_blueprint_keccak.json"
        ))?;

        let (blueprint, inputs, public) = sdk_example()?;
        let key = blueprint.preprocess::<Poseidon2Goldilocks>()?;
        let client = || key.prove_succinct(&inputs, &public).map_err(|_| "client");
        let request = WrapRequest {
            profile: WrapProfile::Rate16,
            hash: WrapHash::Keccak256,
            vk_bytes: key.vk().to_bytes(),
            public: public.clone(),
            proof_bytes: client()?.to_bytes(),
        };
        let service = WrapService::new(1, 32)?;
        let cold = service.wrap(&request)?;
        let warm = service.wrap(&request)?;
        println!("cold {:.0} ms {:?}", cold.total_ms, cold.stage_ms);
        println!("warm {:.0} ms {:?}", warm.total_ms, warm.stage_ms);
        assert!(!cold.cached_fixed && warm.cached_fixed);
        assert_eq!(service.cached_vks(), 1);
        assert!(cold.proof == warm.proof, "warm wrap changed the proof");

        let hex = |bytes: &[u8; 32]| crate::server::hex(bytes);
        for response in [&cold, &warm] {
            assert_eq!(response.zkvm_id as u8, STATEMENT[0]);
            assert_eq!(response.program_vkey, STATEMENT[1..33]);
            assert_eq!(response.public_values_hash, STATEMENT[33..]);
            assert_eq!(metadata["vk"], hex(&response.inner_vkey));
            let chain: Vec<_> = response.chain.iter().map(hex).collect();
            assert_eq!(metadata["programs"], serde_json::json!(chain));
            // The pinned proof and the new one attest the same statement.
            let statement = PublicInputs {
                zkvm_id: response.zkvm_id,
                program_vkey: response.program_vkey,
                public_values_hash: response.public_values_hash,
            };
            vmless::verify(statement, PROOF)?;
            vmless::verify(statement, &response.proof)?;
        }
        Ok(())
    }
}
