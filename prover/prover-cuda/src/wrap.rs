//! Wrap indexed proofs of any `Blueprint` into L1 proofs, alone or two in one
//! aggregate. With the `cuda` feature the stages run on the installed device,
//! otherwise on the CPU.
use crate::{
    budget::{Budget, Permit},
    cache::{Cache, Need},
    stages::{
        self, FIXED_GIB, FIXED_N26_GIB, Fixed, Keys, Lane, N25_GIB, N26_GIB, Normalized, Observer,
        Tail, reuse,
    },
};
use starkryoshka_adapter_common::{PublicInputs, ZkVmId};
use starkryoshka_gkr_keccak::{BlueprintVk, SuccinctProof};
use starkryoshka_leanpcs::Poseidon2;
use starkryoshka_rvm::{
    aggregate::{AGGREGATE_VKEY_V1, ARITY, Aggregate, AggregateLeaf},
    gkr_keccak::{BlueprintExecution, GkrKeccakMembership},
    proof::{
        RvmError,
        late::{self, Prover},
    },
    registry::chain_vkey,
};
use starkryoshka_transcript::{
    phase,
    poseidon2::{decode, encode},
    prover_pool,
};
use std::{
    fmt,
    sync::{Arc, Condvar, Mutex, OnceLock, PoisonError},
    time::Instant,
};

/// Size of the first recursive proof.
pub use starkryoshka_rvm::gkr_keccak::BlueprintSchedule as WrapSchedule;
/// Digest of the public words that the L1 statement exposes.
pub use starkryoshka_rvm::gkr_keccak::PublicHash as WrapHash;
/// Rate of the submitted proof.
pub use starkryoshka_rvm::leanpcs::RateProfile as WrapProfile;

/// Most wraps that can share the prover's worker pool.
pub const MAX_LANES: usize = 8;
/// Default number of cached keys. A device lowers it to its memory. On the
/// CPU each key keeps its fixed table, 256 MiB at n25 and 512 MiB at n26, in
/// RAM and its tree in a scratch file.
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
    /// Size of the first proof, or `None` for the smallest that fits. Each
    /// size is a program of its own with its own keys.
    pub schedule: Option<WrapSchedule>,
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
    /// Size of the first proof, also the name of its stage.
    pub schedule: WrapSchedule,
    /// Wall time of each step in order, including waits for device memory.
    pub stage_ms: Vec<(&'static str, f64)>,
    pub total_ms: f64,
    /// Whether the registered wiring of this key was reused.
    pub cached_fixed: bool,
}

/// A proof under `AGG_SHRINK_N20` that some prover made for an aggregate.
#[derive(Clone, Debug)]
pub struct NormalizedProof {
    pub zkvm_id: ZkVmId,
    /// Program of the last machine of its chain.
    pub program: [u8; 32],
    /// Program key of its statement, which covers the machines below.
    pub program_vkey: [u8; 32],
    pub public_values_hash: [u8; 32],
    pub proof: Vec<u8>,
}

/// One of the statements to join.
#[derive(Clone, Debug)]
pub enum AggregateChild {
    /// A client proof. It is wrapped up to its normalized proof first.
    Wrap(WrapRequest),
    Normalized(NormalizedProof),
}

/// Statements to join in this order. An aggregate always has two.
#[derive(Clone, Debug)]
pub struct AggregateRequest {
    pub children: [AggregateChild; ARITY],
}

/// What an aggregate says about one child, and how the child was made.
#[derive(Clone, Debug)]
pub struct AggregatedLeaf {
    pub leaf: AggregateLeaf,
    /// Last program of its chain. Consumers accept only programs that verify a
    /// bridge under `AGG_BRIDGE_N22`.
    pub program: [u8; 32],
    /// Present for a child that this request wrapped.
    pub wrapped: Option<WrappedLeaf>,
    /// Wall time of the steps of this child in order. `client` verifies the
    /// submitted proof. A client proof also has `prep`, `n25` or `n26`, `n22`
    /// and `n20`. They split up `client` and `children` of
    /// [`AggregateResponse::stage_ms`] and do not add to them.
    pub stage_ms: Vec<(&'static str, f64)>,
}

/// The chain of a child, which is not the chain of its own L1 proof.
#[derive(Clone, Debug)]
pub struct WrappedLeaf {
    pub inner_vkey: [u8; 32],
    /// Programs below the aggregate, innermost first.
    pub chain: Vec<[u8; 32]>,
    pub schedule: WrapSchedule,
    pub cached_fixed: bool,
}

/// A verified L1 proof of two statements.
///
/// It shows that both have a proof, and not that a consumer should accept their
/// programs. Consumers check each `chain_vkey` against their own allowlist.
#[derive(Clone, Debug)]
pub struct AggregateResponse {
    pub zkvm_id: ZkVmId,
    /// Program key of the L1 statement, derived from `inner_vkey` and `chain`.
    pub program_vkey: [u8; 32],
    /// The key of every aggregate. Registries store this one.
    pub inner_vkey: [u8; 32],
    /// Programs below the L1 core, the same for every aggregate.
    pub chain: Vec<[u8; 32]>,
    /// `aggregate_public_hash` of the leaves, in this order.
    pub public_values_hash: [u8; 32],
    pub proof: Vec<u8>,
    pub leaves: [AggregatedLeaf; ARITY],
    /// Wall time of the steps of the aggregate in order:
    ///
    /// - `queue` decodes the request and waits for a lane.
    /// - `client` verifies both submitted proofs, of either kind.
    /// - `children` proves the client proofs among them up to n20, one after
    ///   the other. It is about zero if both are normalized already.
    /// - `n22`, `n20`, `n19` and `n17` are the proofs of the aggregate itself.
    pub stage_ms: Vec<(&'static str, f64)>,
    pub total_ms: f64,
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
impl WrapError {
    /// Name the child of an aggregate that caused the error.
    fn of_child(self, i: usize) -> Self {
        match self {
            Self::Invalid(e) => Self::Invalid(format!("child {i}: {e}")),
            Self::Internal(e) => Self::Internal(format!("child {i}: {e}")),
        }
    }
}

/// Everything that depends only on the verifying key, public hash and size.
struct Program {
    fixed: Fixed,
    /// Machines above the first proof for its own L1 proof.
    keys: OnceLock<Keys>,
    /// The same as a child of an aggregate.
    leaf_keys: OnceLock<Keys>,
    // Returned only after the commitment above is gone.
    _memory: Option<Permit<Arc<Budget>>>,
}
// The index root and commitment identify a verifying key.
#[derive(Clone, Copy, PartialEq, Eq)]
struct ProgramId {
    profile: WrapProfile,
    hash: WrapHash,
    schedule: WrapSchedule,
    commitment: [u8; 40],
    index_root: [u8; 32],
}

/// Device memory of the registered wiring and of the largest stage.
fn need(schedule: WrapSchedule) -> Need {
    let (resident, stage) = match schedule {
        WrapSchedule::N25 => (FIXED_GIB, N25_GIB),
        WrapSchedule::N26 => (FIXED_N26_GIB, N26_GIB),
    };
    Need {
        resident: resident << 30,
        stage: stage << 30,
    }
}

/// A decoded client proof.
struct Client<'a, const LIGHT: bool> {
    request: &'a WrapRequest,
    vk: BlueprintVk<Poseidon2<LIGHT>>,
    proof: SuccinctProof<Poseidon2<LIGHT>>,
}
impl<'a, const LIGHT: bool> Client<'a, LIGHT> {
    fn decode(request: &'a WrapRequest) -> Result<Self, WrapError> {
        let vk = BlueprintVk::from_bytes(&request.vk_bytes)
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
        Ok(Self { request, vk, proof })
    }
    /// Run `verify_succinct` while recording it.
    fn verify(&self) -> Result<Verified<LIGHT>, WrapError> {
        let Self { request, vk, proof } = self;
        let (hash, schedule) = (request.hash, request.schedule);
        let exec = BlueprintExecution::with_schedule(*vk, &request.public, proof, hash, schedule)
            .map_err(|e| WrapError::Invalid(rejection(schedule, &e)))?;
        let id = ProgramId {
            profile: request.profile,
            hash,
            schedule: exec.schedule(),
            commitment: vk.commitment(),
            index_root: encode(vk.index_root()),
        };
        Ok(Verified { id, exec })
    }
}
/// The recorded verification of a valid client proof.
struct Verified<const LIGHT: bool> {
    id: ProgramId,
    exec: BlueprintExecution<LIGHT>,
}
/// A first proof with everything that its later stages need.
struct First<'a> {
    program: &'a Program,
    air: GkrKeccakMembership,
    public: PublicInputs,
    proof: Vec<u8>,
}

/// A child through the steps of its admission.
enum Decoded<'a> {
    Rate16(Client<'a, false>),
    Rate4(Client<'a, true>),
    Normalized(Normalized),
}
enum Admitted {
    Rate16(Verified<false>),
    Rate4(Verified<true>),
    Normalized(Normalized),
}
impl NormalizedProof {
    fn decode(&self) -> Result<Normalized, WrapError> {
        if self.zkvm_id == ZkVmId::Aggregate {
            return Err(WrapError::Invalid("an aggregate cannot be a child".into()));
        }
        // Another encoding of a program would be echoed in the response.
        let program = decode(&self.program)
            .ok_or_else(|| WrapError::Invalid("program is not canonical".into()))?;
        Ok(Normalized {
            program,
            public: PublicInputs {
                zkvm_id: self.zkvm_id,
                program_vkey: self.program_vkey,
                public_values_hash: self.public_values_hash,
            },
            proof: self.proof.clone(),
        })
    }
}

/// Long-lived prover state. Calls to [`Self::wrap`] and [`Self::aggregate`] may
/// run concurrently.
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
        let memory = budget.as_ref().map_or(u64::MAX, |b| b.total());
        Ok(Self {
            lanes: Lanes::new(lanes),
            budget,
            programs: Cache::new(capacity, memory),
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
        let client = self.decode::<LIGHT>(request)?;
        let lane = self.lanes.acquire();
        clock.lap("queue");
        let verified = client.verify()?;
        clock.lap("client");
        self.check_memory(verified.id.schedule)?;
        self.prove(self.lane(&lane), verified, clock)
            .map_err(|e| WrapError::Internal(e.to_string()))
    }

    /// Verify both children, prove those that are not normalized up to n20,
    /// join them in one L1 proof and verify it. All of this runs on one lane.
    /// Blocks until a lane is free. Do not call from a prover worker.
    pub fn aggregate(&self, request: &AggregateRequest) -> Result<AggregateResponse, WrapError> {
        let mut clock = Clock::start();
        // As for a single wrap, what can be refused at once takes no lane.
        let decoded = try_each(request.children.each_ref(), |child| match child {
            AggregateChild::Wrap(r) => Ok(match r.profile {
                WrapProfile::Rate16 => Decoded::Rate16(self.decode(r)?),
                WrapProfile::Rate4 => Decoded::Rate4(self.decode(r)?),
            }),
            AggregateChild::Normalized(proof) => proof.decode().map(Decoded::Normalized),
        })?;
        let guard = self.lanes.acquire();
        let lane = self.lane(&guard);
        clock.lap("queue");
        // Neither child costs any proving unless both are valid.
        let admitted = try_each(decoded, |child| {
            let mut clock = Clock::start();
            let child = match child {
                Decoded::Rate16(client) => Admitted::Rate16(client.verify()?),
                Decoded::Rate4(client) => Admitted::Rate4(client.verify()?),
                Decoded::Normalized(child) => {
                    child
                        .verify()
                        .map_err(|e| WrapError::Invalid(format!("proof rejected: {e}")))?;
                    Admitted::Normalized(child)
                }
            };
            match &child {
                Admitted::Rate16(v) => self.check_memory(v.id.schedule)?,
                Admitted::Rate4(v) => self.check_memory(v.id.schedule)?,
                Admitted::Normalized(_) => {}
            }
            clock.lap("client");
            Ok((child, clock))
        })?;
        clock.lap("client");
        let internal = |e: Box<dyn std::error::Error>| WrapError::Internal(e.to_string());
        // One after the other. Each lets go of its registered wiring before
        // the next one asks the cache for room.
        let children = try_each(admitted, |(child, mut clock)| {
            clock.resume();
            let (child, wrapped) = match child {
                Admitted::Rate16(v) => self.normalize(lane, v, &mut clock).map_err(internal)?,
                Admitted::Rate4(v) => self.normalize(lane, v, &mut clock).map_err(internal)?,
                Admitted::Normalized(child) => (child, None),
            };
            let leaf = AggregatedLeaf {
                leaf: child.leaf(),
                program: encode(child.program),
                wrapped,
                stage_ms: clock.laps,
            };
            Ok((child, leaf))
        })?;
        clock.lap("children");
        let [(first, left), (second, right)] = children;
        // This ends with `vmless::verify` under the returned statement.
        let (outer, proof) =
            stages::aggregate(&lane, [&first, &second], false, &mut clock).map_err(internal)?;
        Ok(AggregateResponse {
            zkvm_id: outer.zkvm_id,
            program_vkey: outer.program_vkey,
            inner_vkey: AGGREGATE_VKEY_V1,
            chain: Aggregate::programs().map(encode).to_vec(),
            public_values_hash: outer.public_values_hash,
            proof,
            leaves: [left, right],
            total_ms: ms(clock.start),
            stage_ms: clock.laps,
        })
    }

    /// An explicit size that can never run costs neither a lane nor a
    /// verification. The automatic choice is only known after both.
    fn decode<'a, const LIGHT: bool>(
        &self,
        request: &'a WrapRequest,
    ) -> Result<Client<'a, LIGHT>, WrapError> {
        if let Some(schedule) = request.schedule {
            self.check_memory(schedule)?;
        }
        Client::decode(request)
    }

    fn check_memory(&self, schedule: WrapSchedule) -> Result<(), WrapError> {
        let memory = self.budget.as_ref().map_or(u64::MAX, |b| b.total());
        check_memory(schedule, memory).map_err(WrapError::Invalid)
    }

    fn lane(&self, guard: &LaneGuard<'_>) -> Lane<'_> {
        Lane {
            index: guard.index,
            budget: self.budget.as_deref(),
        }
    }

    /// Make the first proof and pass it to `then`, which runs while the
    /// registered wiring is in use. Also returns whether it was cached. The
    /// caller holds no other wiring.
    fn first<const LIGHT: bool, T>(
        &self,
        lane: Lane<'_>,
        verified: Verified<LIGHT>,
        clock: &mut Clock,
        then: impl FnOnce(First<'_>, &mut Clock) -> crate::Result<T>,
    ) -> crate::Result<(T, bool)> {
        let Verified { id, exec } = verified;
        let air = exec.air();
        let need = need(id.schedule);
        clock.first = id.schedule.name();
        let lease = self.programs.lease(id, need);
        let timer = phase("prep");
        // The compiler emits the fixed columns together with the witness. For
        // a registered program it only takes their fingerprint. `id` covers
        // everything the columns depend on, so this is the same program.
        let registered = lease.get().map(|p| &p.fixed.table);
        let (mut base, table) = prover_pool()?.install(|| exec.base_with(registered))?;
        let (program, cached_fixed) = lease.get_or_build(|| {
            let memory = self.budget.as_ref().map(|b| b.reserve(need.resident));
            // The reservation already covers this commitment.
            let columns = table.table().clone();
            let commitment = lane.run(0, || late::FixedCommitment::new(&air, columns))??;
            Ok(Program {
                fixed: Fixed {
                    key: exec.key(commitment.commitment()),
                    table,
                    commitment,
                },
                keys: OnceLock::new(),
                leaf_keys: OnceLock::new(),
                _memory: memory,
            })
        })?;
        let Fixed {
            table,
            key,
            commitment,
        } = &program.fixed;
        if cached_fixed {
            reuse(table.table(), &mut base.columns[0])?;
        }
        let public = PublicInputs {
            zkvm_id: late::Air::zkvm_id(&air),
            program_vkey: key.vk(&air)?,
            public_values_hash: exec.pvh,
        };
        drop(timer);
        clock.lap("prep");
        let proof = lane.run(need.stage >> 30, || {
            late::prove_prepared(&air, key, public, &exec, Some(commitment), (base, None))
        })??;
        drop(exec);
        let first = First {
            program,
            air,
            public,
            proof,
        };
        Ok((then(first, clock)?, cached_fixed))
    }

    fn prove<const LIGHT: bool>(
        &self,
        lane: Lane<'_>,
        verified: Verified<LIGHT>,
        mut clock: Clock,
    ) -> crate::Result<WrapResponse> {
        let schedule = verified.id.schedule;
        let finish = |first: First<'_>, clock: &mut Clock| {
            let First {
                program,
                air,
                public,
                proof,
            } = first;
            let key = program.fixed.key;
            // The tail ends with `vmless::verify` under the returned statement.
            let tail = Tail {
                lane,
                keys: &program.keys,
                verify_intermediate: false,
            };
            let (outer, keys, proof) = tail.finish(&air, key, public, proof, clock)?;
            let chain = [key.program(&air)?, keys.bridge.program, keys.shrink.program];
            if chain_vkey(&chain, &public.program_vkey) != outer.program_vkey
                || outer.public_values_hash != public.public_values_hash
            {
                return Err("L1 statement differs from the submitted program".into());
            }
            Ok((outer, public.program_vkey, chain, proof))
        };
        let ((outer, inner_vkey, chain, proof), cached_fixed) =
            self.first(lane, verified, &mut clock, finish)?;
        Ok(WrapResponse {
            zkvm_id: outer.zkvm_id,
            program_vkey: outer.program_vkey,
            inner_vkey,
            chain: chain.map(encode).to_vec(),
            public_values_hash: outer.public_values_hash,
            proof,
            schedule,
            total_ms: ms(clock.start),
            stage_ms: clock.laps,
            cached_fixed,
        })
    }

    /// Prove a client proof up to a child for an aggregate.
    fn normalize<const LIGHT: bool>(
        &self,
        lane: Lane<'_>,
        verified: Verified<LIGHT>,
        clock: &mut Clock,
    ) -> crate::Result<(Normalized, Option<WrappedLeaf>)> {
        let schedule = verified.id.schedule;
        let finish = |first: First<'_>, clock: &mut Clock| {
            let First {
                program,
                air,
                public,
                proof,
            } = first;
            let key = program.fixed.key;
            let tail = Tail {
                lane,
                keys: &program.leaf_keys,
                verify_intermediate: false,
            };
            let (keys, child) = tail.normalize(&air, key, public, proof, clock)?;
            let chain = [key.program(&air)?, keys.bridge.program, keys.shrink.program];
            if chain_vkey(&chain, &public.program_vkey) != child.leaf().chain_vkey
                || child.public.public_values_hash != public.public_values_hash
            {
                return Err("child differs from the submitted program".into());
            }
            Ok((child, public.program_vkey, chain))
        };
        let ((child, inner_vkey, chain), cached_fixed) =
            self.first(lane, verified, clock, finish)?;
        let wrapped = WrappedLeaf {
            inner_vkey,
            chain: chain.map(encode).to_vec(),
            schedule,
            cached_fixed,
        };
        Ok((child, Some(wrapped)))
    }
}

/// Apply `f` to the children in order, up to the first error.
fn try_each<T, U>(
    children: [T; ARITY],
    mut f: impl FnMut(T) -> Result<U, WrapError>,
) -> Result<[U; ARITY], WrapError> {
    let [first, second] = children;
    let first = f(first).map_err(|e| e.of_child(0))?;
    let second = f(second).map_err(|e| e.of_child(1))?;
    Ok([first, second])
}

fn rejection(schedule: Option<WrapSchedule>, error: &RvmError) -> String {
    let largest = schedule.unwrap_or(WrapSchedule::N26);
    // The recorded proof may be valid but have more rows than its size holds.
    let hint = match error {
        RvmError::Statement => format!(
            ", or its verification exceeds the {} rows of {}",
            largest.height(),
            largest.name()
        ),
        _ => String::new(),
    };
    format!("proof rejected: {error}{hint}")
}

/// The device must hold one first proof beside its own fixed tree.
fn check_memory(schedule: WrapSchedule, memory: u64) -> Result<(), String> {
    let Need { resident, stage } = need(schedule);
    if resident + stage > memory {
        return Err(format!(
            "wrapping at {} needs {} GiB of free device memory, found {:.1}",
            schedule.name(),
            (resident + stage) >> 30,
            memory as f64 / f64::from(1 << 30)
        ));
    }
    Ok(())
}

/// Registered n25 trees that fit beside one n25 proof. The cache also counts
/// bytes, so that fewer entries are kept while n26 proofs are in use.
fn resident_capacity(memory: u64, requested: usize) -> crate::Result<usize> {
    check_memory(WrapSchedule::N25, memory)?;
    let fit = memory.saturating_sub(N25_GIB << 30) / (FIXED_GIB << 30);
    Ok(requested.min(usize::try_from(fit)?))
}

fn ms(start: Instant) -> f64 {
    start.elapsed().as_secs_f64() * 1000.
}

struct Clock {
    start: Instant,
    last: Instant,
    /// Name of the first proof.
    first: &'static str,
    laps: Vec<(&'static str, f64)>,
}
impl Clock {
    fn start() -> Self {
        let now = Instant::now();
        Self {
            start: now,
            last: now,
            first: WrapSchedule::default().name(),
            laps: Vec::new(),
        }
    }
    fn lap(&mut self, name: &'static str) {
        self.laps.push((name, ms(self.last)));
        self.last = Instant::now();
    }
    /// Leave out the time since the last lap.
    fn resume(&mut self) {
        self.last = Instant::now();
    }
}
impl Observer for Clock {
    fn proof(&mut self, stage: usize, _: &[u8]) -> crate::Result<()> {
        self.lap([self.first, "n22", "n20", "n19", "n17"][stage]);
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
    use crate::{sdk_example::sdk_example, stages::pinned_children};
    use starkryoshka_l1_verifier::vmless;
    use starkryoshka_rvm::aggregate::{
        AGG_SHRINK_N26_PROGRAM, AGG_SHRINK_PROGRAM, aggregate_l1_statement,
    };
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
        // A 24 GB card serves n25 but refuses n26 instead of waiting for it.
        assert!(check_memory(WrapSchedule::N26, gib(24)).is_ok());
        assert!(check_memory(WrapSchedule::N25, gib(20)).is_ok());
        let error = check_memory(WrapSchedule::N26, gib(20)).unwrap_err();
        assert_eq!(
            error,
            "wrapping at n26 needs 24 GiB of free device memory, found 20.0"
        );
    }

    // Runs without the device, whose memory the budget stands for.
    #[test]
    fn an_explicit_size_beyond_the_device_is_rejected_first() {
        let memory = 20 << 30;
        let service = WrapService {
            lanes: Lanes::new(1),
            budget: Some(Arc::new(Budget::new(memory))),
            programs: Cache::new(1, memory),
        };
        // Neither the key nor the proof parse, so this has to come before
        // both, and the only lane is taken.
        let _lane = service.lanes.acquire();
        let mut request = WrapRequest {
            profile: WrapProfile::Rate4,
            hash: WrapHash::Keccak256,
            vk_bytes: Vec::new(),
            public: Vec::new(),
            proof_bytes: Vec::new(),
            schedule: Some(WrapSchedule::N26),
        };
        let mut reason = |schedule| {
            request.schedule = schedule;
            service.wrap(&request).unwrap_err().to_string()
        };
        let error = "wrapping at n26 needs 24 GiB of free device memory, found 20.0";
        assert_eq!(reason(Some(WrapSchedule::N26)), error);
        for schedule in [None, Some(WrapSchedule::N25)] {
            assert!(reason(schedule).starts_with("verifying key: "));
        }
    }

    /// A child that is normalized already, as a client would submit it.
    fn submitted(child: Normalized) -> NormalizedProof {
        NormalizedProof {
            zkvm_id: child.public.zkvm_id,
            program: encode(child.program),
            program_vkey: child.public.program_vkey,
            public_values_hash: child.public.public_values_hash,
            proof: child.proof,
        }
    }
    fn invalid(service: &WrapService, children: [&AggregateChild; ARITY]) -> String {
        let children = children.map(Clone::clone);
        match service.aggregate(&AggregateRequest { children }) {
            Err(WrapError::Invalid(e)) => e,
            other => panic!("{other:?}"),
        }
    }

    // Runs without the device, whose memory the budget stands for.
    #[test]
    fn aggregates_are_checked_before_any_proving() -> crate::Result<()> {
        let memory = 20 << 30;
        let service = WrapService {
            lanes: Lanes::new(1),
            budget: Some(Arc::new(Budget::new(memory))),
            programs: Cache::new(1, memory),
        };
        let [first, second] = pinned_children()?.map(submitted);
        let good = AggregateChild::Normalized(first);
        let with = |change: &dyn Fn(&mut NormalizedProof)| {
            let mut child = second.clone();
            change(&mut child);
            AggregateChild::Normalized(child)
        };
        let raw = |schedule| {
            AggregateChild::Wrap(WrapRequest {
                profile: WrapProfile::Rate4,
                hash: WrapHash::Keccak256,
                vk_bytes: Vec::new(),
                public: Vec::new(),
                proof_bytes: Vec::new(),
                schedule,
            })
        };

        // All of these are refused while the only lane is taken.
        let lane = service.lanes.acquire();
        let nested = with(&|c| c.zkvm_id = ZkVmId::Aggregate);
        let reason = "an aggregate cannot be a child";
        assert_eq!(
            invalid(&service, [&good, &nested]),
            format!("child 1: {reason}")
        );
        assert_eq!(
            invalid(&service, [&nested, &good]),
            format!("child 0: {reason}")
        );
        let alias = with(&|c| c.program[..8].fill(0xff));
        assert_eq!(
            invalid(&service, [&good, &alias]),
            "child 1: program is not canonical"
        );
        let error = invalid(&service, [&good, &raw(None)]);
        assert!(error.starts_with("child 1: verifying key: "), "{error}");
        assert_eq!(
            invalid(&service, [&raw(Some(WrapSchedule::N26)), &good]),
            "child 0: wrapping at n26 needs 24 GiB of free device memory, found 20.0"
        );
        drop(lane);

        // The native verifier covers every field of the statement.
        let edits: [&dyn Fn(&mut NormalizedProof); 6] = [
            &|c| c.zkvm_id = ZkVmId::Sp1,
            &|c| c.program[31] ^= 1,
            &|c| c.program_vkey[31] ^= 1,
            &|c| c.public_values_hash[0] ^= 1,
            &|c| c.proof[1000] ^= 1,
            &|c| c.proof.truncate(1000),
        ];
        for edit in edits {
            let error = invalid(&service, [&good, &with(edit)]);
            assert!(error.starts_with("child 1: proof rejected"), "{error}");
        }
        // The n20 proof of a single chain has another schedule.
        let single = with(&|c| {
            let proof = include_bytes!("../../../core/l1-verifier/fixtures/gkr_keccak.n20");
            c.proof = proof.to_vec();
        });
        let error = invalid(&service, [&single, &good]);
        assert!(error.starts_with("child 0: proof rejected"), "{error}");
        assert_eq!(service.cached_vks(), 0);
        assert_eq!(service.lanes.free.lock().unwrap().len(), 1);
        drop(service.budget.unwrap().acquire(memory));
        Ok(())
    }

    /// The response names both statements. Its proof is the checked-in one.
    fn check_aggregate(response: &AggregateResponse) -> crate::Result<()> {
        let leaves = response.leaves.each_ref().map(|child| child.leaf);
        let statement = PublicInputs {
            zkvm_id: response.zkvm_id,
            program_vkey: response.program_vkey,
            public_values_hash: response.public_values_hash,
        };
        assert_eq!(statement, aggregate_l1_statement(&leaves)?);
        let chain = Aggregate::programs();
        assert_eq!(response.chain, chain.map(encode));
        assert_eq!(
            response.program_vkey,
            chain_vkey(&chain, &response.inner_vkey)
        );
        vmless::verify(statement, &response.proof)?;
        let names: Vec<_> = response.stage_ms.iter().map(|lap| lap.0).collect();
        assert_eq!(
            names,
            ["queue", "client", "children", "n22", "n20", "n19", "n17"]
        );
        println!(
            "aggregate {:.0} ms {:?}",
            response.total_ms, response.stage_ms
        );
        Ok(())
    }

    #[test]
    #[ignore = "proves the four stages of an aggregate, run in release or on a device"]
    fn aggregate_of_normalized_children_matches_fixture() -> crate::Result<()> {
        const PROOF: &[u8] =
            include_bytes!("../../../core/l1-verifier/fixtures/vmless/aggregate.bin");
        let children = pinned_children()?.map(|c| AggregateChild::Normalized(submitted(c)));
        let service = WrapService::new(1, 1)?;
        let response = service.aggregate(&AggregateRequest { children })?;
        check_aggregate(&response)?;
        assert!(
            response.proof == PROOF,
            "aggregate differs from its fixture"
        );
        for (leaf, child) in response.leaves.iter().zip(pinned_children()?) {
            assert_eq!(
                (leaf.leaf, leaf.program),
                (child.leaf(), encode(child.program))
            );
            assert!(leaf.wrapped.is_none());
            assert_eq!(leaf.stage_ms.len(), 1);
        }
        assert_eq!(service.cached_vks(), 0);
        Ok(())
    }

    /// Prove a circuit once, for a Keccak-256 public hash and any size.
    fn client<const LIGHT: bool>(
        (blueprint, inputs, public): (
            starkryoshka_sdk::Blueprint,
            starkryoshka_sdk::Inputs,
            Vec<u64>,
        ),
    ) -> crate::Result<WrapRequest> {
        let key = blueprint.preprocess::<Poseidon2<LIGHT>>()?;
        let proof = key.prove_succinct(&inputs, &public);
        Ok(WrapRequest {
            profile: if LIGHT {
                WrapProfile::Rate4
            } else {
                WrapProfile::Rate16
            },
            hash: WrapHash::Keccak256,
            vk_bytes: key.vk().to_bytes(),
            public,
            proof_bytes: proof.map_err(|_| "client")?.to_bytes(),
            schedule: None,
        })
    }

    /// 65,536 permutations at Rate4 with a Keccak-256 public hash exceed the
    /// rows of n25, so the automatic choice is n26.
    fn large_client() -> crate::Result<WrapRequest> {
        use starkryoshka_leanpcs::sponge_block;
        use starkryoshka_sdk::{CircuitBuilder, Inputs};
        // The 17-lane first message takes two permutations.
        const ROUNDS: usize = (1 << 15) - 1;
        let mut c = CircuitBuilder::new();
        let seed = c.private_word64();
        let mut digest = c.keccak256(&[seed; 17]);
        for _ in 0..ROUNDS {
            digest = c.keccak256(&digest);
        }
        let expected = c.public_digest();
        c.assert_eq_digest(digest, expected);
        let blueprint = c.compile().map_err(|_| "compile")?;
        assert_eq!(blueprint.batch_size(), 1 << 16);

        let mut digest = sponge_block(&[7; 136], 1);
        for _ in 0..ROUNDS {
            digest = sponge_block(&digest[..32], 1);
        }
        let words = digest[..32].as_chunks().0;
        let public = words.iter().map(|w| u64::from_le_bytes(*w)).collect();
        let inputs = Inputs {
            words: vec![u64::from_le_bytes([7; 8])],
            bits: Vec::new(),
        };
        client::<true>((blueprint, inputs, public))
    }

    /// A client proof next to a normalized one. Its wiring is shared with
    /// `wrap`, whose chain ends in another program.
    #[test]
    #[ignore = "proves four chains with an n25 proof each, run on a device"]
    fn aggregate_of_a_client_proof_is_warm_after_a_wrap() -> crate::Result<()> {
        let request = client::<false>(sdk_example()?)?;
        let service = WrapService::new(1, 32)?;
        let [pinned, _] = pinned_children()?;
        let normalized = AggregateChild::Normalized(submitted(pinned.clone()));
        let children = [AggregateChild::Wrap(request.clone()), normalized];
        let aggregate = AggregateRequest { children };
        let cold = service.aggregate(&aggregate)?;
        let warm = service.aggregate(&aggregate)?;
        let single = service.wrap(&request)?;
        let again = service.aggregate(&aggregate)?;
        for response in [&cold, &warm, &again] {
            check_aggregate(response)?;
            assert!(
                response.proof == cold.proof,
                "warm aggregate changed the proof"
            );
            let [client, other] = &response.leaves;
            println!("child {:?}", client.stage_ms);
            assert_eq!(other.leaf, pinned.leaf());
            // Both chains end in the program that verifies their bridges.
            assert_eq!(client.program, other.program);
            let wrapped = client.wrapped.as_ref().ok_or("wrapped")?;
            assert_eq!(wrapped.chain.last(), Some(&client.program));
            assert_eq!(wrapped.inner_vkey, single.inner_vkey);
            assert_eq!(client.leaf.public_values_hash, single.public_values_hash);
            // A leaf key is never the key of the single chain.
            assert_eq!(wrapped.chain[..2], single.chain[..2]);
            assert_ne!(wrapped.chain[2], single.chain[2]);
            assert_ne!(client.leaf.chain_vkey, single.program_vkey);
        }
        let cached = |r: &AggregateResponse| r.leaves[0].wrapped.as_ref().map(|w| w.cached_fixed);
        assert_eq!((cached(&cold), cached(&warm)), (Some(false), Some(true)));
        assert!(single.cached_fixed && cached(&again) == Some(true));
        assert_eq!(service.cached_vks(), 1);
        Ok(())
    }

    /// Two client proofs of different circuits, rates and first proof sizes. The
    /// cache holds one key, so each child evicts the wiring of the other, and
    /// the last child of an aggregate is the only warm one of the next.
    #[test]
    #[ignore = "proves a 65,536 permutation client and three pairs of n25 and n26, run on a device"]
    fn aggregate_of_two_client_proofs_with_one_cached_key() -> crate::Result<()> {
        let clients = [
            (
                client::<false>(sdk_example()?)?,
                WrapSchedule::N25,
                AGG_SHRINK_PROGRAM,
            ),
            (large_client()?, WrapSchedule::N26, AGG_SHRINK_N26_PROGRAM),
        ];
        let service = WrapService::new(1, 1)?;
        assert_eq!(service.max_cached_vks(), 1);
        let run = |order: [usize; ARITY], warm| -> crate::Result<AggregateResponse> {
            let children = order.map(|i| AggregateChild::Wrap(clients[i].0.clone()));
            let response = service.aggregate(&AggregateRequest { children })?;
            check_aggregate(&response)?;
            let mut cached = Vec::new();
            for (child, i) in response.leaves.iter().zip(order) {
                println!("child {:?}", child.stage_ms);
                let (request, schedule, last) = &clients[i];
                let wrapped = child.wrapped.as_ref().ok_or("wrapped")?;
                assert_eq!(wrapped.schedule, *schedule);
                let stages: Vec<_> = child.stage_ms.iter().map(|lap| lap.0).collect();
                assert_eq!(stages, ["client", "prep", schedule.name(), "n22", "n20"]);
                // The leaf is the statement of this client, under the chain
                // that a consumer puts on its allowlist.
                assert_eq!(child.leaf.zkvm_id, ZkVmId::LeanVm);
                let hash = request.hash.digest(&request.public);
                assert_eq!(child.leaf.public_values_hash, hash);
                assert_eq!(child.program, encode(*last));
                assert_eq!(wrapped.chain.last(), Some(&child.program));
                let chain: Option<Vec<_>> = wrapped.chain.iter().map(decode).collect();
                let chain = chain.ok_or("program")?;
                assert_eq!(
                    child.leaf.chain_vkey,
                    chain_vkey(&chain, &wrapped.inner_vkey)
                );
                cached.push(wrapped.cached_fixed);
            }
            assert_eq!(cached, warm);
            assert_eq!(service.cached_vks(), 1);
            Ok(response)
        };
        let cold = run([0, 1], [false, false])?;
        let swapped = run([1, 0], [true, false])?;
        let again = run([0, 1], [true, false])?;
        assert!(again.proof == cold.proof, "eviction changed the proof");

        let leaves = |r: &AggregateResponse| r.leaves.each_ref().map(|child| child.leaf);
        let [small, large] = leaves(&cold);
        assert_ne!(small.chain_vkey, large.chain_vkey);
        assert_eq!(leaves(&swapped), [large, small]);
        assert_eq!(leaves(&again), [small, large]);
        // The order is part of the statement.
        assert_ne!(swapped.public_values_hash, cold.public_values_hash);
        let statement = aggregate_l1_statement(&[large, small])?;
        vmless::verify(statement, &swapped.proof)?;
        assert!(vmless::verify(statement, &cold.proof).is_err());
        Ok(())
    }

    /// Two wraps of a small key overlap at all times. Each runs its stages
    /// under the real memory needs. A large wrap in between has to finish, and
    /// so has an aggregate, whose last stages hold no tree.
    #[test]
    fn mixed_sizes_finish_under_sustained_small_traffic() {
        use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering::SeqCst};
        // One n25 and one n26 tree leave 21 GiB, just over the 20 of n26.
        let budget = Arc::new(Budget::new(28 << 30));
        let cache = Cache::new(5, budget.total());
        let (done, wraps) = (AtomicBool::new(false), AtomicUsize::new(0));
        let stages = |needs: &[u64]| {
            for gib in needs {
                let _permit = budget.acquire(gib << 30);
                std::thread::yield_now();
            }
        };
        let wrap = |schedule| {
            let need = need(schedule);
            let lease = cache.lease(schedule, need);
            let build = || Ok(budget.reserve(need.resident));
            lease.get_or_build(build).unwrap();
            stages(&[need.stage >> 30, 3, 8, 1, 1]);
            wraps.fetch_add(1, SeqCst);
        };
        std::thread::scope(|scope| {
            for _ in 0..3 {
                scope.spawn(|| {
                    while !done.load(SeqCst) {
                        wrap(WrapSchedule::N25);
                    }
                });
            }
            while wraps.load(SeqCst) < 3 {
                std::thread::yield_now();
            }
            for _ in 0..20 {
                wrap(WrapSchedule::N26);
            }
            for _ in 0..10 {
                wrap(WrapSchedule::N25);
                wrap(WrapSchedule::N26);
                stages(&[3, 8, 1, 1]);
            }
            done.store(true, SeqCst);
        });
        assert_eq!(cache.len(), 2);
        // Only the two trees still hold memory.
        drop(budget.acquire(21 << 30));
    }

    #[test]
    fn schedules_never_share_a_cache_entry_or_a_label() {
        let id = |schedule| ProgramId {
            profile: WrapProfile::Rate4,
            hash: WrapHash::Keccak256,
            schedule,
            commitment: [7; 40],
            index_root: [8; 32],
        };
        let cache = Cache::<ProgramId, u8>::new(4, u64::MAX);
        for (i, schedule) in (0..).zip(WrapSchedule::ALL) {
            let lease = cache.lease(id(schedule), need(schedule));
            assert_eq!(lease.get_or_build(|| Ok(i)).unwrap(), (&i, false));
            let mut clock = Clock::start();
            clock.first = schedule.name();
            for stage in 0..5 {
                clock.proof(stage, &[]).unwrap();
            }
            let names: Vec<_> = clock.laps.iter().map(|lap| lap.0).collect();
            assert_eq!(
                names,
                [["n25", "n26"][i as usize], "n22", "n20", "n19", "n17"]
            );
        }
        assert_eq!(cache.len(), 2);
        assert_eq!(
            cache
                .lease(id(WrapSchedule::N26), need(WrapSchedule::N26))
                .get(),
            Some(&1)
        );
    }

    #[test]
    fn rejections_name_the_row_limit() {
        let reason = |schedule| rejection(schedule, &RvmError::Statement);
        assert!(reason(Some(WrapSchedule::N25)).ends_with("exceeds the 524288 rows of n25"));
        assert!(reason(None).ends_with("exceeds the 1048576 rows of n26"));
        let relation = rejection(None, &RvmError::Relation);
        assert_eq!(relation, "proof rejected: RVM Relation");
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
            schedule: None,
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
            schedule: None,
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

    /// Wrap one request twice. The warm proof must equal the cold one and both
    /// must verify under the returned statement.
    fn cold_and_warm(service: &WrapService, request: &WrapRequest) -> crate::Result<WrapResponse> {
        let cold = service.wrap(request)?;
        let warm = service.wrap(request)?;
        for (pass, response) in [("cold", &cold), ("warm", &warm)] {
            let (total, stages) = (response.total_ms, &response.stage_ms);
            println!(
                "{} {pass} {total:.0} ms {stages:?}",
                response.schedule.name()
            );
            let first = stages.iter().find(|s| s.0.starts_with("n2"));
            assert_eq!(first.unwrap().0, response.schedule.name());
            assert_eq!(
                response.public_values_hash,
                request.hash.digest(&request.public)
            );
            let statement = PublicInputs {
                zkvm_id: response.zkvm_id,
                program_vkey: response.program_vkey,
                public_values_hash: response.public_values_hash,
            };
            vmless::verify(statement, &response.proof)?;
        }
        assert!(!cold.cached_fixed && warm.cached_fixed);
        assert_eq!(cold.schedule, warm.schedule);
        assert_eq!(cold.program_vkey, warm.program_vkey);
        assert_eq!(cold.inner_vkey, warm.inner_vkey);
        assert_eq!(cold.chain, warm.chain);
        assert!(cold.proof == warm.proof, "warm wrap changed the proof");
        Ok(warm)
    }

    /// A small circuit fits n25. An explicit n26 is a separate program.
    #[test]
    #[ignore = "proves n26 and n25 chains twice, run in release or on a device"]
    fn wrap_blueprint_rate4_keccak_n26() -> crate::Result<()> {
        let (blueprint, inputs, public) = sdk_example()?;
        let key = blueprint.preprocess::<Poseidon2<true>>()?;
        let proof = key.prove_succinct(&inputs, &public);
        let mut request = WrapRequest {
            profile: WrapProfile::Rate4,
            hash: WrapHash::Keccak256,
            vk_bytes: key.vk().to_bytes(),
            public,
            proof_bytes: proof.map_err(|_| "client")?.to_bytes(),
            schedule: Some(WrapSchedule::N26),
        };
        let service = WrapService::new(1, 32)?;
        let large = cold_and_warm(&service, &request)?;
        assert_eq!(large.schedule, WrapSchedule::N26);
        request.schedule = None;
        let small = cold_and_warm(&service, &request)?;
        assert_eq!(small.schedule, WrapSchedule::N25);
        assert_ne!(small.inner_vkey, large.inner_vkey);
        assert_ne!(small.program_vkey, large.program_vkey);
        assert_eq!(small.public_values_hash, large.public_values_hash);
        // Both keys stay cached, and returning to n26 changes nothing.
        assert_eq!(service.cached_vks(), 2);
        request.schedule = Some(WrapSchedule::N26);
        let again = service.wrap(&request)?;
        assert!(again.cached_fixed && again.proof == large.proof);
        Ok(())
    }

    #[test]
    #[ignore = "proves a 65,536 permutation client and n26 twice, run on a device"]
    fn wrap_blueprint_rate4_keccak_65536_n26() -> crate::Result<()> {
        let mut request = large_client()?;
        let service = WrapService::new(1, 32)?;
        assert_eq!(
            cold_and_warm(&service, &request)?.schedule,
            WrapSchedule::N26
        );
        request.schedule = Some(WrapSchedule::N25);
        assert!(matches!(
            service.wrap(&request),
            Err(WrapError::Invalid(e)) if e.contains("524288 rows of n25")
        ));
        Ok(())
    }
}
