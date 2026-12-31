//! JSON over HTTP for a [`WrapService`]. There is no authentication or TLS:
//! listen on loopback or behind a proxy that provides both.
use crate::{
    threads::together,
    wrap::{
        AggregateChild, AggregateChildren, AggregateRequest, AggregateResponse, AggregatedLeaf,
        NormalizedProof, WrapError, WrapHash, WrapProfile, WrapRequest, WrapResponse, WrapSchedule,
        WrapService,
    },
};
use serde::{
    Deserialize, Deserializer,
    de::{Error, MapAccess, SeqAccess, Visitor},
};
use serde_json::{Map, Value, json, value::RawValue};
use starkryoshka_adapter_common::ZkVmId;
use std::{
    collections::BTreeMap,
    fmt::{self, Write},
    io,
    marker::PhantomData,
    net::{TcpListener, TcpStream},
    panic::{AssertUnwindSafe, catch_unwind},
    sync::atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering::Relaxed},
    thread,
    time::Duration,
};

mod http;
use http::{Failure, Head, Socket, TIMEOUT, failure};

/// Connections served beyond the admitted wraps, so that health checks and
/// rejections stay prompt while every wrap is busy.
const SPARE: usize = 4;
/// Most wraps that can be admitted at once.
pub const MAX_INFLIGHT: usize = 256;

/// The prover behind the server.
pub trait Backend: Sync {
    /// Serve `POST /wrap`: one client proof to one L1 proof.
    fn wrap(&self, request: &WrapRequest) -> Result<WrapResponse, WrapError>;
    /// Serve `POST /aggregate`: join two or four children, in this order, in one
    /// L1 proof. A backend must verify all before it proves anything and return
    /// [`WrapError::Invalid`] with the index of the one that it rejects.
    ///
    /// The default is for backends that only wrap. It rejects every request.
    fn aggregate(&self, _: &AggregateRequest) -> Result<AggregateResponse, WrapError> {
        let reason = "this server does not support aggregates";
        Err(WrapError::Invalid(reason.into()))
    }
    fn lanes(&self) -> usize;
    fn cached_vks(&self) -> usize;
    fn max_cached_vks(&self) -> usize;
}
impl Backend for WrapService {
    fn wrap(&self, request: &WrapRequest) -> Result<WrapResponse, WrapError> {
        self.wrap(request)
    }
    fn aggregate(&self, request: &AggregateRequest) -> Result<AggregateResponse, WrapError> {
        self.aggregate(request)
    }
    fn lanes(&self) -> usize {
        self.lanes()
    }
    fn cached_vks(&self) -> usize {
        self.cached_vks()
    }
    fn max_cached_vks(&self) -> usize {
        self.max_cached_vks()
    }
}

pub struct Server<B> {
    backend: B,
    max_body_bytes: usize,
    max_inflight: usize,
    inflight: AtomicUsize,
    completed: AtomicU64,
    // Set by the first panic in the prover, which may have lost a lane.
    degraded: AtomicBool,
}

/// One admitted wrap or aggregate, running or waiting for a lane.
struct Admission<'a>(&'a AtomicUsize);
impl Drop for Admission<'_> {
    fn drop(&mut self) {
        self.0.fetch_sub(1, Relaxed);
    }
}

impl<B: Backend> Server<B> {
    /// `max_inflight` is limited to [`MAX_INFLIGHT`].
    pub fn new(backend: B, max_body_bytes: usize, max_inflight: usize) -> Self {
        Self {
            backend,
            max_body_bytes,
            max_inflight: max_inflight.clamp(1, MAX_INFLIGHT),
            inflight: AtomicUsize::new(0),
            completed: AtomicU64::new(0),
            degraded: AtomicBool::new(false),
        }
    }

    /// Serve until the process exits. Returns only if a worker cannot start,
    /// after stopping the others and before any connection is accepted.
    pub fn run(&self, listener: &TcpListener) -> io::Result<()> {
        let worker = |i| {
            let name = format!("http-{i}");
            Ok(thread::Builder::new().name(name).stack_size(1 << 20))
        };
        together(self.max_inflight + SPARE, worker, |_| self.accept(listener)).map(drop)
    }

    fn accept(&self, listener: &TcpListener) {
        loop {
            match listener.accept() {
                Ok((stream, _)) => {
                    // The process outlives any single connection.
                    let _ = catch_unwind(AssertUnwindSafe(|| self.serve(stream)));
                }
                Err(e) => {
                    // Usually out of descriptors. Let other workers finish.
                    eprintln!("accept: {e}");
                    thread::sleep(Duration::from_millis(100));
                }
            }
        }
    }

    fn serve(&self, stream: TcpStream) {
        let mut socket = Socket::new(stream);
        let result = self.route(&mut socket);
        if let Err(e) = &result
            && e.status == 500
        {
            eprintln!("500 {}", e.body);
        }
        // The client may already be gone.
        let _ = socket.respond(result);
    }

    fn route(&self, socket: &mut Socket) -> Result<Value, Failure> {
        let (head, start) = Head::read(socket)?;
        let allow = match &*head.path {
            "/health" => "GET",
            "/wrap" | "/aggregate" => "POST",
            _ => return Err(failure(404, "unknown path")),
        };
        if head.method != allow {
            return Err(Failure {
                header: Some(("Allow", allow)),
                ..failure(405, format!("use {allow}"))
            });
        }
        if head.path == "/health" {
            return self.health();
        }
        // Refuse before asking for the body. `admit` does so atomically.
        if self.inflight.load(Relaxed) >= self.max_inflight {
            return Err(busy());
        }
        socket.restart(TIMEOUT);
        let body = head.body(socket, start, self.max_body_bytes)?;
        let malformed = |e| failure(400, e);
        if head.path == "/aggregate" {
            let request = parse_aggregate(&body).map_err(malformed)?;
            drop(body);
            let response = self.admit(|| self.backend.aggregate(&request))?;
            eprintln!(
                "aggregated 0x{:.8} in {:.0} ms",
                &hex(&response.public_values_hash)[2..],
                response.total_ms
            );
            return Ok(render_aggregate(&response));
        }
        let request = parse(&body).map_err(malformed)?;
        drop(body);
        let response = self.admit(|| self.backend.wrap(&request))?;
        eprintln!(
            "wrapped 0x{:.8} in {:.0} ms, cached {}",
            &hex(&response.program_vkey)[2..],
            response.total_ms,
            response.cached_fixed
        );
        Ok(render(&response))
    }

    fn health(&self) -> Result<Value, Failure> {
        let degraded = self.degraded.load(Relaxed);
        let body = json!({
            "status": if degraded { "degraded" } else { "ok" },
            "degraded": degraded,
            "cuda": cfg!(feature = "cuda"),
            "lanes": self.backend.lanes(),
            "cached_vks": self.backend.cached_vks(),
            "max_cached_vks": self.backend.max_cached_vks(),
            "inflight": self.inflight.load(Relaxed),
            "completed": self.completed.load(Relaxed),
        });
        if degraded {
            return Err(Failure {
                status: 503,
                body,
                header: None,
            });
        }
        Ok(body)
    }

    /// Run one request on the backend, within the limit that all share.
    fn admit<T: Send>(
        &self,
        work: impl FnOnce() -> Result<T, WrapError> + Send,
    ) -> Result<T, Failure> {
        let admit = |n| (n < self.max_inflight).then_some(n + 1);
        if self.inflight.try_update(Relaxed, Relaxed, admit).is_err() {
            return Err(busy());
        }
        let _admission = Admission(&self.inflight);
        // The verifier records into thread-local state, which a panic would
        // leave behind for the next request on the same thread.
        let result = thread::scope(|scope| {
            let worker = thread::Builder::new().name("wrap".into());
            let worker = worker.spawn_scoped(scope, work);
            worker.map(thread::ScopedJoinHandle::join)
        });
        match result {
            Ok(Ok(Ok(response))) => {
                self.completed.fetch_add(1, Relaxed);
                Ok(response)
            }
            Ok(Ok(Err(WrapError::Invalid(e)))) => Err(failure(422, e)),
            Ok(Ok(Err(WrapError::Internal(e)))) => Err(failure(500, e)),
            Ok(Err(_)) => {
                self.degraded.store(true, Relaxed);
                Err(failure(500, "prover panicked"))
            }
            Err(e) => Err(failure(503, format!("could not start the wrap: {e}"))),
        }
    }
}

fn busy() -> Failure {
    Failure {
        header: Some(("Retry-After", "1")),
        ..failure(503, "all wrap slots are busy, retry later")
    }
}

/// The fields of one JSON object. Raw values keep a large `public` list and the
/// proofs out of a generic JSON tree.
struct Fields<V>(BTreeMap<String, V>);
impl<V> Fields<V> {
    /// Take any names. The last value of a repeated name wins.
    fn parse<'a>(body: &'a [u8]) -> Result<Self, String>
    where
        V: Deserialize<'a>,
    {
        let fields = serde_json::from_slice(body).map_err(|e| format!("invalid JSON: {e}"))?;
        Ok(Self(fields))
    }
    /// Take each of the `known` names at most once. Reading stops at the first
    /// name that is unknown or repeated.
    fn strict<'a>(body: &'a [u8], known: &[&str]) -> Result<Self, String>
    where
        V: Deserialize<'a>,
    {
        let mut json = serde_json::Deserializer::from_slice(body);
        let fields = json.deserialize_map(Strict(known, PhantomData));
        let fields = fields.and_then(|fields| json.end().map(|()| fields));
        fields.map(Self).map_err(|e| {
            if !e.is_data() {
                return format!("invalid JSON: {e}");
            }
            // The position would be relative to `body`, which can be a child.
            let place = format!(" at line {} column {}", e.line(), e.column());
            let reason = e.to_string();
            reason.strip_suffix(&place).unwrap_or(&reason).into()
        })
    }
}
impl<'a> Fields<&'a RawValue> {
    fn raw(&self, name: &str) -> Result<&'a str, String> {
        let value = self.0.get(name);
        value.map_or_else(|| Err(missing(name)), |v| Ok(v.get()))
    }
    fn text(&self, name: &str) -> Result<&'a str, String> {
        serde_json::from_str(self.raw(name)?).map_err(|_| format!("\"{name}\" is not a string"))
    }
    fn bytes(&self, name: &str) -> Result<Vec<u8>, String> {
        unhex(self.text(name)?).ok_or_else(|| format!("\"{name}\" is not 0x-prefixed hexadecimal"))
    }
    fn word(&self, name: &str) -> Result<[u8; 32], String> {
        let bytes = self.bytes(name)?.try_into();
        bytes.map_err(|_| format!("\"{name}\" is not 32 bytes long"))
    }
}
fn missing(name: &str) -> String {
    format!("missing \"{name}\"")
}

/// Visitor behind [`Fields::strict`].
struct Strict<'k, V>(&'k [&'k str], PhantomData<V>);
impl<'de, V: Deserialize<'de>> Visitor<'de> for Strict<'_, V> {
    type Value = BTreeMap<String, V>;
    fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("an object")
    }
    fn visit_map<A: MapAccess<'de>>(self, mut map: A) -> Result<Self::Value, A::Error> {
        let mut fields = BTreeMap::new();
        // Names are compared after their escapes are resolved.
        while let Some(name) = map.next_key::<String>()? {
            if !self.0.contains(&name.as_str()) {
                return Err(A::Error::custom(format_args!("unknown field {name:?}")));
            }
            if fields.contains_key(&name) {
                return Err(A::Error::custom(format_args!("duplicate field {name:?}")));
            }
            fields.insert(name, map.next_value()?);
        }
        Ok(fields)
    }
}

/// The unparsed children of an aggregate, as slices of the request body. The
/// server has read that body as a whole, up to `max_body_bytes`. Parsing stops
/// where a fifth child begins, without deserializing or allocating it.
struct Children<'a>(AggregateChildren<&'a RawValue>);
impl<'de: 'a, 'a> Deserialize<'de> for Children<'a> {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        struct List;
        impl<'de> Visitor<'de> for List {
            type Value = Children<'de>;
            fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                f.write_str("a list of 2 or 4 children")
            }
            fn visit_seq<A: SeqAccess<'de>>(self, mut list: A) -> Result<Self::Value, A::Error> {
                let mut children = Vec::with_capacity(4);
                while children.len() < 4 {
                    let Some(child) = list.next_element()? else {
                        break;
                    };
                    children.push(child);
                }
                Ok(Children(match children[..] {
                    [a, b] => [a, b].into(),
                    [a, b, c, d] => {
                        list.next_element::<Excess>()?;
                        [a, b, c, d].into()
                    }
                    _ => return Err(count(children.len())),
                }))
            }
        }
        /// Fails before it reads any of its element.
        struct Excess;
        impl<'de> Deserialize<'de> for Excess {
            fn deserialize<D: Deserializer<'de>>(_: D) -> Result<Self, D::Error> {
                Err(count("more"))
            }
        }
        fn count<E: Error>(got: impl fmt::Display) -> E {
            E::custom(format_args!("expected 2 or 4 children, got {got}"))
        }
        deserializer.deserialize_seq(List)
    }
}

/// The body of `/wrap`, which may hold other fields too.
fn parse(body: &[u8]) -> Result<WrapRequest, String> {
    wrap_request(&Fields::parse(body)?)
}

fn wrap_request(fields: &Fields<&RawValue>) -> Result<WrapRequest, String> {
    let raw = |name: &str| fields.raw(name);
    let text = |name: &str| fields.text(name);
    let bytes = |name: &str| fields.bytes(name);
    Ok(WrapRequest {
        profile: match text("profile")? {
            "rate16" => WrapProfile::Rate16,
            "rate4" => WrapProfile::Rate4,
            _ => return Err("\"profile\" must be \"rate16\" or \"rate4\"".into()),
        },
        hash: match text("hash")? {
            "keccak256" => WrapHash::Keccak256,
            "poseidon2" => WrapHash::Poseidon2,
            _ => return Err("\"hash\" must be \"keccak256\" or \"poseidon2\"".into()),
        },
        public: serde_json::from_str(raw("public")?)
            .map_err(|_| "\"public\" is not a list of unsigned 64-bit integers")?,
        vk_bytes: bytes("vk_hex")?,
        proof_bytes: bytes("proof_hex")?,
        schedule: match fields.0.contains_key("schedule").then(|| text("schedule")) {
            None => None,
            Some(name) => schedule(name?)?,
        },
    })
}

/// Two or four children, each `{"wrap": ...}` with the body of `/wrap` or
/// `{"normalized": ...}`. Unlike `/wrap`, this refuses unknown and repeated
/// fields at every level.
fn parse_aggregate(body: &[u8]) -> Result<AggregateRequest, String> {
    let mut fields = Fields::<Children>::strict(body, &["children"])?;
    let children = fields.0.remove("children");
    let Children(children) = children.ok_or_else(|| missing("children"))?;
    let children = children.try_map(|i, raw| {
        parse_child(raw.get().as_bytes()).map_err(|e| format!("child {i}: {e}"))
    })?;
    Ok(AggregateRequest { children })
}

fn parse_child(body: &[u8]) -> Result<AggregateChild, String> {
    const KINDS: &str = "expected either \"wrap\" or \"normalized\"";
    const WRAP: &[&str] = &[
        "profile",
        "hash",
        "vk_hex",
        "public",
        "proof_hex",
        "schedule",
    ];
    const NORMALIZED: &[&str] = &[
        "zkvm_id",
        "program",
        "program_vkey",
        "public_values_hash",
        "proof_hex",
    ];
    let kinds = Fields::<&RawValue>::strict(body, &["wrap", "normalized"])?;
    let Some((kind, value)) = kinds.0.first_key_value().filter(|_| kinds.0.len() == 1) else {
        return Err(KINDS.into());
    };
    let body = value.get().as_bytes();
    if kind == "wrap" {
        return wrap_request(&Fields::strict(body, WRAP)?).map(AggregateChild::Wrap);
    }
    let fields = Fields::strict(body, NORMALIZED)?;
    Ok(AggregateChild::Normalized(NormalizedProof {
        zkvm_id: zkvm_id(fields.raw("zkvm_id")?)?,
        program: fields.word("program")?,
        program_vkey: fields.word("program_vkey")?,
        public_values_hash: fields.word("public_values_hash")?,
        proof: fields.bytes("proof_hex")?,
    }))
}

/// The zkVM of a child. An aggregate has an ID too, but cannot be a child.
fn zkvm_id(raw: &str) -> Result<ZkVmId, String> {
    let id: u8 = serde_json::from_str(raw).map_err(|_| "\"zkvm_id\" is not a zkVM ID")?;
    match id {
        0 => Ok(ZkVmId::Zisk),
        1 => Ok(ZkVmId::Sp1),
        2 => Ok(ZkVmId::Airbender),
        3 => Ok(ZkVmId::LeanVm),
        4 => Err("\"zkvm_id\" 4 is an aggregate, which cannot be a child".into()),
        _ => Err(format!("\"zkvm_id\" {id} is unknown")),
    }
}

/// `None` lets the prover pick the smallest size that fits.
fn schedule(name: &str) -> Result<Option<WrapSchedule>, String> {
    if name == "auto" {
        return Ok(None);
    }
    let found = WrapSchedule::ALL.into_iter().find(|s| s.name() == name);
    found
        .map(Some)
        .ok_or_else(|| "\"schedule\" must be \"auto\", \"n25\" or \"n26\"".into())
}

fn stages(laps: &[(&'static str, f64)]) -> Map<String, Value> {
    let stages = laps.iter();
    stages.map(|&(name, ms)| (name.into(), json!(ms))).collect()
}
fn digests(list: &[[u8; 32]]) -> Vec<String> {
    list.iter().map(|d| hex(d)).collect()
}

fn render_aggregate(response: &AggregateResponse) -> Value {
    let leaf = |child: &AggregatedLeaf| {
        let mut leaf = json!({
            "zkvm_id": child.leaf.zkvm_id as u8,
            "chain_vkey": hex(&child.leaf.chain_vkey),
            "public_values_hash": hex(&child.leaf.public_values_hash),
            "program": hex(&child.program),
            "stage_ms": stages(&child.stage_ms),
        });
        if let Some(wrapped) = &child.wrapped {
            leaf["inner_vkey"] = hex(&wrapped.inner_vkey).into();
            leaf["chain"] = digests(&wrapped.chain).into();
            leaf["schedule"] = wrapped.schedule.name().into();
            leaf["cached_fixed"] = wrapped.cached_fixed.into();
        }
        leaf
    };
    json!({
        "zkvm_id": response.zkvm_id as u8,
        "program_vkey": hex(&response.program_vkey),
        "inner_vkey": hex(&response.inner_vkey),
        "chain": digests(&response.chain),
        "aggregate_public_hash": hex(&response.public_values_hash),
        "proof_hex": hex(&response.proof),
        "leaves": response.leaves.iter().map(leaf).collect::<Vec<_>>(),
        "stage_ms": stages(&response.stage_ms),
        "total_ms": response.total_ms,
    })
}

fn render(response: &WrapResponse) -> Value {
    json!({
        "zkvm_id": response.zkvm_id as u8,
        "program_vkey": hex(&response.program_vkey),
        "inner_vkey": hex(&response.inner_vkey),
        "chain": digests(&response.chain),
        "public_values_hash": hex(&response.public_values_hash),
        "proof_hex": hex(&response.proof),
        "schedule": response.schedule.name(),
        "stage_ms": stages(&response.stage_ms),
        "total_ms": response.total_ms,
        "cached_fixed": response.cached_fixed,
    })
}

pub(crate) fn hex(bytes: &[u8]) -> String {
    let mut out = String::with_capacity(2 + 2 * bytes.len());
    out.push_str("0x");
    for byte in bytes {
        let _ = write!(out, "{byte:02x}");
    }
    out
}

pub(crate) fn unhex(text: &str) -> Option<Vec<u8>> {
    let digit = |c: u8| char::from(c).to_digit(16);
    let (pairs, rest) = text.strip_prefix("0x")?.as_bytes().as_chunks::<2>();
    if !rest.is_empty() {
        return None;
    }
    let byte = |&[a, b]: &[u8; 2]| Some((digit(a)? << 4 | digit(b)?) as u8);
    pairs.iter().map(byte).collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::wrap::WrappedLeaf;
    use starkryoshka_rvm::aggregate::AggregateLeaf;
    use std::{
        io::{Read, Write},
        net::SocketAddr,
        sync::{Arc, Condvar, Mutex},
        time::Instant,
    };

    /// Bounds every wait, so that a failed assertion cannot hang the tests.
    const PATIENCE: Duration = Duration::from_secs(10);

    /// Acts on the first public word instead of proving. For an aggregate this
    /// is the first word other than zero of its children to wrap, and an error
    /// has the index of that child.
    #[derive(Default)]
    struct Stub {
        released: Mutex<bool>,
        changed: Condvar,
    }
    impl Stub {
        fn act(&self, word: u64) -> Result<(), WrapError> {
            match word {
                0 => {}
                1 => return Err(WrapError::Invalid("rejected".into())),
                2 => return Err(WrapError::Internal("device lost".into())),
                3 => panic!("prover bug"),
                _ => {
                    let released = self.released.lock().unwrap();
                    let wait = self.changed.wait_timeout_while(released, PATIENCE, |r| !*r);
                    assert!(!wait.unwrap().1.timed_out());
                }
            }
            Ok(())
        }
    }
    impl Backend for Arc<Stub> {
        fn aggregate(&self, request: &AggregateRequest) -> Result<AggregateResponse, WrapError> {
            for (i, child) in request.children.as_slice().iter().enumerate() {
                if let AggregateChild::Wrap(wrap) = child {
                    self.act(wrap.public[0]).map_err(|e| match e {
                        WrapError::Invalid(e) => WrapError::Invalid(format!("child {i}: {e}")),
                        internal => internal,
                    })?;
                }
            }
            let mut proof = Vec::new();
            let leaves = request.children.as_slice().iter().map(|child| {
                let (bytes, zkvm_id, chain_vkey, wrapped) = match child {
                    AggregateChild::Wrap(wrap) => {
                        let wrapped = WrappedLeaf {
                            inner_vkey: [6; 32],
                            chain: vec![[7; 32], [8; 32]],
                            schedule: wrap.schedule.unwrap_or_default(),
                            cached_fixed: false,
                        };
                        (&wrap.proof_bytes, ZkVmId::LeanVm, [9; 32], Some(wrapped))
                    }
                    AggregateChild::Normalized(n) => (&n.proof, n.zkvm_id, n.program_vkey, None),
                };
                proof.extend(bytes);
                let leaf = AggregateLeaf {
                    zkvm_id,
                    chain_vkey,
                    public_values_hash: [5; 32],
                };
                AggregatedLeaf {
                    leaf,
                    program: [8; 32],
                    wrapped,
                    stage_ms: vec![("client", 0.5)],
                }
            });
            let leaves = leaves.collect();
            Ok(AggregateResponse {
                zkvm_id: ZkVmId::Aggregate,
                program_vkey: [1; 32],
                inner_vkey: [2; 32],
                chain: vec![[3; 32], [4; 32]],
                public_values_hash: [10; 32],
                proof,
                leaves,
                stage_ms: vec![("children", 1.5), ("n17", 0.5)],
                total_ms: 2.5,
            })
        }
        fn wrap(&self, request: &WrapRequest) -> Result<WrapResponse, WrapError> {
            self.act(request.public[0])?;
            Ok(WrapResponse {
                zkvm_id: ZkVmId::LeanVm,
                program_vkey: [1; 32],
                inner_vkey: [2; 32],
                chain: vec![[3; 32], [4; 32]],
                public_values_hash: [5; 32],
                proof: request.proof_bytes.clone(),
                schedule: request.schedule.unwrap_or_default(),
                stage_ms: vec![("n25", 1.5)],
                total_ms: 2.5,
                cached_fixed: true,
            })
        }
        fn lanes(&self) -> usize {
            2
        }
        fn cached_vks(&self) -> usize {
            3
        }
        fn max_cached_vks(&self) -> usize {
            5
        }
    }

    fn start(max_body_bytes: usize, max_inflight: usize) -> (SocketAddr, Arc<Stub>) {
        let stub = Arc::new(Stub::default());
        let server = Server::new(stub.clone(), max_body_bytes, max_inflight);
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let address = listener.local_addr().unwrap();
        thread::spawn(move || server.run(&listener));
        (address, stub)
    }
    fn send(address: SocketAddr, raw: &[u8]) -> (u16, String, Value) {
        let mut stream = TcpStream::connect(address).unwrap();
        stream.set_read_timeout(Some(PATIENCE)).unwrap();
        stream.write_all(raw).unwrap();
        let mut reply = String::new();
        stream.read_to_string(&mut reply).unwrap();
        let (head, body) = reply.split_once("\r\n\r\n").unwrap();
        assert!(head.contains("\r\nConnection: close"));
        assert!(head.contains(&format!("\r\nContent-Length: {}", body.len())));
        let status = head[9..12].parse().unwrap();
        (status, head.into(), serde_json::from_str(body).unwrap())
    }
    fn get(address: SocketAddr, line: &str) -> (u16, String, Value) {
        send(
            address,
            format!("{line} HTTP/1.1\r\nHost: x\r\n\r\n").as_bytes(),
        )
    }
    fn post(address: SocketAddr, body: &str) -> (u16, String, Value) {
        post_to(address, "/wrap", body)
    }
    fn post_to(address: SocketAddr, path: &str, body: &str) -> (u16, String, Value) {
        let length = body.len();
        let raw = format!("POST {path} HTTP/1.1\r\nContent-Length: {length}\r\n\r\n{body}");
        send(address, raw.as_bytes())
    }
    /// A child to wrap, and one that is normalized already.
    fn raw_child(word: u64) -> Value {
        json!({"wrap": serde_json::from_str::<Value>(&body(word)).unwrap()})
    }
    fn normalized_child() -> Value {
        let digest = |byte: &str| format!("0x{}", byte.repeat(32));
        json!({"normalized": {"zkvm_id": 1, "program": digest("08"), "program_vkey": digest("0b"),
            "public_values_hash": digest("05"), "proof_hex": "0xef"}})
    }
    fn body(public: u64) -> String {
        json!({"profile": "rate16", "hash": "keccak256", "vk_hex": "0x00",
               "public": [public, u64::MAX], "proof_hex": "0xabCD"})
        .to_string()
    }

    #[test]
    fn routes_and_errors_over_a_socket() {
        let (address, _) = start(1000, 2);
        let (status, _, health) = get(address, "GET /health");
        let expected = json!({"status": "ok", "degraded": false, "cuda": cfg!(feature = "cuda"), "lanes": 2,
            "cached_vks": 3, "max_cached_vks": 5, "inflight": 0, "completed": 0});
        assert_eq!((status, health), (200, expected));

        let (status, _, reply) = post(address, &body(0));
        let digest = |byte: &str| format!("0x{}", byte.repeat(32));
        let expected = json!({"zkvm_id": 3, "program_vkey": digest("01"),
            "inner_vkey": digest("02"), "chain": [digest("03"), digest("04")],
            "public_values_hash": digest("05"), "proof_hex": "0xabcd",
            "schedule": "n25", "stage_ms": {"n25": 1.5}, "total_ms": 2.5, "cached_fixed": true});
        assert_eq!((status, reply), (200, expected));
        let mut large: Value = serde_json::from_str(&body(0)).unwrap();
        large["schedule"] = json!("n26");
        assert_eq!(post(address, &large.to_string()).2["schedule"], "n26");

        assert_eq!(get(address, "GET /").0, 404);
        assert_eq!(get(address, "POST /healthz").0, 404);
        for (line, allow) in [("GET /wrap", "POST"), ("DELETE /health", "GET")] {
            let (status, head, _) = get(address, line);
            assert_eq!(status, 405);
            assert!(head.contains(&format!("\r\nAllow: {allow}")));
        }
        assert_eq!(get(address, "nonsense").0, 400);
        assert_eq!(get(address, "POST /wrap").0, 400);
        assert_eq!(post(address, "{").0, 400);
        // The large body is refused without being parsed, and is not reset.
        assert_eq!(post(address, &" ".repeat(1 << 20)).0, 413);

        let error = |e: &str| json!({ "error": e });
        assert_eq!(post(address, &body(1)).2, error("rejected"));
        assert_eq!(post(address, &body(1)).0, 422);
        assert_eq!(post(address, &body(2)).0, 500);
        // More panics than workers leave every slot and worker usable.
        for _ in 0..2 * (2 + SPARE) {
            assert_eq!(post(address, &body(3)).0, 500);
        }
        assert_eq!(post(address, &body(0)).0, 200);
        // Monitoring still learns that the prover may be damaged.
        let (status, _, health) = get(address, "GET /health");
        let expected = json!({"status": "degraded", "degraded": true,
            "cuda": cfg!(feature = "cuda"), "lanes": 2, "cached_vks": 3,
            "max_cached_vks": 5, "inflight": 0, "completed": 3});
        assert_eq!((status, health), (503, expected));
    }

    #[test]
    fn aggregates_over_a_socket() {
        let (address, _) = start(2000, 2);
        let aggregate = |children: Value| {
            let body = json!({ "children": children }).to_string();
            post_to(address, "/aggregate", &body)
        };
        let digest = |byte: &str| format!("0x{}", byte.repeat(32));
        let wrapped = json!({"zkvm_id": 3, "chain_vkey": digest("09"),
            "public_values_hash": digest("05"), "program": digest("08"),
            "stage_ms": {"client": 0.5}, "inner_vkey": digest("06"),
            "chain": [digest("07"), digest("08")], "schedule": "n25", "cached_fixed": false});
        let normalized = json!({"zkvm_id": 1, "chain_vkey": digest("0b"),
            "public_values_hash": digest("05"), "program": digest("08"),
            "stage_ms": {"client": 0.5}});
        // Every mixture of the two kinds, in the submitted order.
        for (children, proof, leaves) in [
            (
                [raw_child(0), normalized_child()],
                "0xabcdef",
                [&wrapped, &normalized],
            ),
            (
                [normalized_child(), raw_child(0)],
                "0xefabcd",
                [&normalized, &wrapped],
            ),
            (
                [raw_child(0), raw_child(0)],
                "0xabcdabcd",
                [&wrapped, &wrapped],
            ),
            (
                [normalized_child(), normalized_child()],
                "0xefef",
                [&normalized, &normalized],
            ),
        ] {
            let (status, _, reply) = aggregate(json!(children));
            let expected = json!({"zkvm_id": 4, "program_vkey": digest("01"),
                "inner_vkey": digest("02"), "chain": [digest("03"), digest("04")],
                "aggregate_public_hash": digest("0a"), "proof_hex": proof, "leaves": leaves,
                "stage_ms": {"children": 1.5, "n17": 0.5}, "total_ms": 2.5});
            assert_eq!((status, reply), (200, expected));
        }

        let (status, head, _) = get(address, "GET /aggregate");
        assert_eq!(status, 405);
        assert!(head.contains("\r\nAllow: POST"));
        assert_eq!(get(address, "POST /aggregate/").0, 404);
        assert_eq!(get(address, "POST /aggregate").0, 400);
        // A malformed request never reaches the prover, a rejected child does.
        assert_eq!(aggregate(json!([raw_child(0)])).0, 400);
        assert_eq!(post_to(address, "/aggregate", &body(0)).0, 400);
        assert_eq!(post_to(address, "/aggregate", &" ".repeat(1 << 20)).0, 413);
        let failing = |word| aggregate(json!([normalized_child(), raw_child(word)]));
        assert_eq!(failing(1).0, 422);
        assert_eq!(failing(1).2, json!({"error": "child 1: rejected"}));
        assert_eq!(failing(2).0, 500);
        let (_, _, health) = get(address, "GET /health");
        assert_eq!(
            (&health["status"], &health["completed"]),
            (&json!("ok"), &json!(4))
        );
        for _ in 0..2 * (2 + SPARE) {
            assert_eq!(failing(3).0, 500);
        }
        assert_eq!(failing(0).0, 200);
        // `/wrap` is served and counted next to it.
        assert_eq!(post(address, &body(0)).0, 200);
        let (status, _, health) = get(address, "GET /health");
        assert_eq!(
            (status, &health["completed"], &health["inflight"]),
            (503, &json!(6), &json!(0))
        );
    }

    #[test]
    fn aggregates_of_four_over_a_socket() {
        let (address, _) = start(4000, 2);
        let post = |body: &str| post_to(address, "/aggregate", body);
        let aggregate = |children: &[Value]| post(&json!({ "children": children }).to_string());
        // Children that differ in every field that the reply repeats.
        let digest = |byte: &str| format!("0x{}", byte.repeat(32));
        let wrap = |proof: &str, schedule: &str| {
            let mut child = raw_child(0);
            child["wrap"]["proof_hex"] = json!(proof);
            child["wrap"]["schedule"] = json!(schedule);
            child
        };
        let normalized = |proof: &str, zkvm_id: u8, key: &str| {
            let mut child = normalized_child();
            child["normalized"]["proof_hex"] = json!(proof);
            child["normalized"]["zkvm_id"] = json!(zkvm_id);
            child["normalized"]["program_vkey"] = json!(digest(key));
            child
        };
        let children = [
            wrap("0xa0", "n25"),
            normalized("0xa1", 0, "21"),
            normalized("0xa2", 1, "22"),
            wrap("0xa3", "n26"),
        ];
        let wrapped = |schedule| {
            json!({"zkvm_id": 3, "chain_vkey": digest("09"),
                "public_values_hash": digest("05"), "program": digest("08"),
                "stage_ms": {"client": 0.5}, "inner_vkey": digest("06"),
                "chain": [digest("07"), digest("08")], "schedule": schedule, "cached_fixed": false})
        };
        let leaf = |zkvm_id, key| {
            json!({"zkvm_id": zkvm_id, "chain_vkey": digest(key),
                "public_values_hash": digest("05"), "program": digest("08"),
                "stage_ms": {"client": 0.5}})
        };
        let leaves = [wrapped("n25"), leaf(0, "21"), leaf(1, "22"), wrapped("n26")];
        let proofs = ["a0", "a1", "a2", "a3"];
        let orders = [
            [0, 1, 2, 3],
            [3, 2, 1, 0],
            [1, 0, 3, 2],
            [2, 3, 0, 1],
            [0, 0, 0, 0],
            [1, 1, 2, 2],
        ];
        for order in orders {
            let (status, _, reply) = aggregate(&order.map(|i| children[i].clone()));
            let expected = json!({"zkvm_id": 4, "program_vkey": digest("01"),
                "inner_vkey": digest("02"), "chain": [digest("03"), digest("04")],
                "aggregate_public_hash": digest("0a"),
                "proof_hex": format!("0x{}", order.map(|i| proofs[i]).concat()),
                "leaves": order.map(|i| &leaves[i]),
                "stage_ms": {"children": 1.5, "n17": 0.5}, "total_ms": 2.5});
            assert_eq!((status, reply), (200, expected), "{order:?}");
        }

        // Every other number is refused by the parser, which has to stop where
        // a fifth child starts. The body behind that point is not JSON.
        for (count, got) in [(0, "0"), (1, "1"), (3, "3"), (5, "more"), (6, "more")] {
            let error = json!({"error": format!("expected 2 or 4 children, got {got}")});
            let (status, _, reply) = aggregate(&vec![normalized("0x", 3, "21"); count]);
            assert_eq!((status, reply), (400, error), "{count}");
        }
        let list = children.each_ref().map(Value::to_string).join(",");
        for fifth in ["!", "{\"wrap\":", "\"", "[[[["] {
            let (status, _, reply) = post(&format!("{{\"children\":[{list},{fifth}"));
            let error = json!({"error": "expected 2 or 4 children, got more"});
            assert_eq!((status, reply), (400, error), "{fifth}");
        }

        // Unknown and repeated fields, and a rejection, name the child.
        for i in 0..4 {
            let with = |child: Value| {
                let mut children = children.clone();
                children[i] = child;
                aggregate(&children)
            };
            let error = |e: &str| json!({"error": format!("child {i}: {e}")});
            let mut unknown = normalized_child();
            unknown["normalized"]["work"] = json!(18);
            let (status, _, reply) = with(unknown);
            assert_eq!((status, reply), (400, error("unknown field \"work\"")));
            let (status, _, reply) = with(json!({"client": {}}));
            assert_eq!((status, reply), (400, error("unknown field \"client\"")));

            let inner = normalized_child()["normalized"].to_string();
            let twice = format!("{{\"normalized\":{{\"zkvm_id\":3,{}}}", &inner[1..]);
            let mut list = children.each_ref().map(Value::to_string);
            list[i] = twice;
            let (status, _, reply) = post(&format!("{{\"children\":[{}]}}", list.join(",")));
            assert_eq!((status, reply), (400, error("duplicate field \"zkvm_id\"")));

            let (status, _, reply) = with(raw_child(1));
            assert_eq!((status, reply), (422, error("rejected")));
        }
        assert_eq!(aggregate(&[0, 0, 0, 2].map(raw_child)).0, 500);
        let (status, _, health) = get(address, "GET /health");
        assert_eq!((status, &health["completed"]), (200, &json!(orders.len())));
    }

    #[test]
    fn aggregate_fields_are_strict() {
        let parse = |body: &Value| parse_aggregate(body.to_string().as_bytes());
        let error = |body: &Value| parse(body).map(drop).unwrap_err();
        let pair = |child: Value| json!({"children": [raw_child(7), child]});

        let request = parse(&pair(normalized_child())).unwrap();
        let AggregateChildren::Two(
            [
                AggregateChild::Wrap(wrap),
                AggregateChild::Normalized(child),
            ],
        ) = &request.children
        else {
            panic!("kinds")
        };
        assert_eq!(
            (&wrap.public[..], &wrap.proof_bytes[..]),
            (&[7, u64::MAX][..], &[0xab, 0xcd][..])
        );
        assert_eq!(
            (child.zkvm_id, &child.proof[..]),
            (ZkVmId::Sp1, &[0xef][..])
        );
        assert_eq!((child.program, child.program_vkey), ([8; 32], [11; 32]));
        assert_eq!(child.public_values_hash, [5; 32]);

        for (count, got) in [(0, "0"), (1, "1"), (3, "3"), (5, "more"), (8, "more")] {
            let children = json!({"children": vec![normalized_child(); count]});
            let expected = format!("expected 2 or 4 children, got {got}");
            assert_eq!(error(&children), expected);
        }
        for count in [2, 4] {
            let children = json!({"children": vec![normalized_child(); count]});
            let request = parse(&children).unwrap();
            assert_eq!(request.children.as_slice().len(), count);
        }
        for bad in [
            json!({}),
            json!([raw_child(7), raw_child(7)]),
            json!({"child": []}),
        ] {
            assert!(parse(&bad).is_err());
        }
        assert_eq!(
            error(&json!({"children": {}})),
            "invalid type: map, expected a list of 2 or 4 children"
        );
        let mut extra = pair(raw_child(7));
        extra["arity"] = json!(2);
        assert_eq!(error(&extra), "unknown field \"arity\"");

        // The tag selects one kind. Nothing is guessed from the fields.
        let mut both = raw_child(7);
        both["normalized"] = normalized_child()["normalized"].clone();
        for bad in [both, json!({})] {
            let expected = "child 1: expected either \"wrap\" or \"normalized\"";
            assert_eq!(error(&pair(bad)), expected);
        }
        for bad in [raw_child(7)["wrap"].clone(), json!({"raw": {}})] {
            assert!(error(&pair(bad)).starts_with("child 1: unknown field"));
        }
        for bad in [json!(null), json!([]), json!("wrap"), json!({"wrap": []})] {
            let error = error(&pair(bad));
            assert!(error.starts_with("child 1: invalid type: "), "{error}");
            assert!(error.ends_with(", expected an object"), "{error}");
        }

        // The body of a child to wrap has the rules of `/wrap`, and no others.
        let mut bad = raw_child(7);
        bad["wrap"]["profile"] = json!("rate8");
        assert!(error(&pair(bad)).starts_with("child 1: \"profile\" must be"));
        let mut large = raw_child(7);
        large["wrap"]["schedule"] = json!("n26");
        let request = parse(&json!({"children": [large, normalized_child()]})).unwrap();
        let AggregateChild::Wrap(wrap) = &request.children.as_slice()[0] else {
            panic!("kind")
        };
        assert_eq!(wrap.schedule, Some(WrapSchedule::N26));
        for (kind, child) in [("wrap", raw_child(7)), ("normalized", normalized_child())] {
            let mut bad = child;
            bad[kind]["lane"] = json!(0);
            assert_eq!(error(&pair(bad)), "child 1: unknown field \"lane\"");
        }

        let digest = |n: usize| json!(format!("0x{}", "00".repeat(n)));
        for (field, values) in [
            (
                "zkvm_id",
                vec![
                    json!(4),
                    json!(5),
                    json!(256),
                    json!(-1),
                    json!("3"),
                    json!(3.5),
                ],
            ),
            ("program", vec![digest(31), digest(33), json!(""), json!(1)]),
            ("program_vkey", vec![digest(0), json!("00"), Value::Null]),
            ("public_values_hash", vec![digest(64), json!([])]),
            ("proof_hex", vec![json!("0x0"), json!("ab"), json!({})]),
        ] {
            for value in values {
                let mut bad = normalized_child();
                bad["normalized"][field] = value;
                let error = error(&pair(bad));
                assert!(
                    error.starts_with(&format!("child 1: \"{field}\"")),
                    "{error}"
                );
            }
            let mut missing = normalized_child();
            missing["normalized"].as_object_mut().unwrap().remove(field);
            let expected = format!("child 1: missing \"{field}\"");
            assert_eq!(error(&pair(missing)), expected);
        }
        let mut nested = normalized_child();
        nested["normalized"]["zkvm_id"] = json!(ZkVmId::Aggregate as u8);
        let error = error(&json!({"children": [nested, raw_child(7)]}));
        assert!(
            error.contains("child 0") && error.contains("cannot be a child"),
            "{error}"
        );
        for id in [ZkVmId::Zisk, ZkVmId::Sp1, ZkVmId::Airbender, ZkVmId::LeanVm] {
            assert_eq!(zkvm_id(&(id as u8).to_string()), Ok(id));
        }
    }

    /// Lets blocked wraps finish, also when an assertion fails.
    struct Release<'a>(&'a Stub);
    impl Drop for Release<'_> {
        fn drop(&mut self) {
            *self.0.released.lock().unwrap() = true;
            self.0.changed.notify_all();
        }
    }

    #[test]
    fn a_full_server_rejects_wraps_but_stays_healthy() {
        let (address, stub) = start(1000, 2);
        thread::scope(|scope| {
            let release = Release(&stub);
            // A wrap and an aggregate share the two slots.
            let children = json!({"children": [raw_child(9), normalized_child()]}).to_string();
            let busy = [
                scope.spawn(|| post(address, &body(9)).0),
                scope.spawn(move || post_to(address, "/aggregate", &children).0),
            ];
            let start = Instant::now();
            while get(address, "GET /health").2["inflight"] != 2 {
                assert!(start.elapsed() < PATIENCE, "wraps were not admitted");
                thread::sleep(Duration::from_millis(1));
            }
            assert_eq!(post(address, &body(0)).0, 503);
            // Refused from the head alone, without asking for the body.
            for path in ["/wrap", "/aggregate"] {
                let head = format!(
                    "POST {path} HTTP/1.1\r\nContent-Length: 9\r\nExpect: 100-continue\r\n\r\n"
                );
                let (status, head, _) = send(address, head.as_bytes());
                assert_eq!(status, 503);
                assert!(head.contains("\r\nRetry-After: 1"));
            }
            assert_eq!(get(address, "GET /health").0, 200);
            drop(release);
            for request in busy {
                assert_eq!(request.join().unwrap(), 200);
            }
        });
        assert_eq!(post(address, &body(0)).0, 200);
    }

    /// Raw text, since a JSON tree cannot hold a repeated name.
    #[test]
    fn aggregates_refuse_repeated_fields() {
        let error = |body: &str| parse_aggregate(body.as_bytes()).map(drop).unwrap_err();
        let wrap = raw_child(7).to_string();
        let normalized = normalized_child().to_string();
        let pair = |child: &str| format!("{{\"children\":[{normalized},{child}]}}");
        assert!(parse_aggregate(pair(&wrap).as_bytes()).is_ok());

        let twice = format!("{{\"children\":[{wrap},{wrap}],\"children\":[{wrap},{wrap}]}}");
        assert_eq!(error(&twice), "duplicate field \"children\"");
        // The same name after its escape is resolved, with a value that is
        // never read.
        let escaped = format!("{{\"children\":[{wrap},{wrap}],\"\\u0063hildren\":!");
        assert_eq!(error(&escaped), "duplicate field \"children\"");

        // A child with its kind given twice, equal or not.
        for (kind, child) in [("wrap", raw_child(7)), ("normalized", normalized_child())] {
            let value = child[kind].to_string();
            for second in [&value[..], "0"] {
                let bad = format!("{{\"{kind}\":{value},\"{kind}\":{second}}}");
                let expected = format!("child 1: duplicate field \"{kind}\"");
                assert_eq!(error(&pair(&bad)), expected);
            }
        }

        // Every field of both kinds, the optional one too.
        let mut sized = raw_child(7);
        sized["wrap"]["schedule"] = json!("n25");
        for (kind, child) in [("wrap", sized), ("normalized", normalized_child())] {
            let fields = child[kind].as_object().unwrap();
            assert_eq!(fields.len(), if kind == "wrap" { 6 } else { 5 });
            let inner = child[kind].to_string();
            let inner = &inner[..inner.len() - 1];
            for (name, value) in fields {
                let bad = format!("{{\"{kind}\":{inner},\"{name}\":{value}}}}}");
                let expected = format!("child 1: duplicate field \"{name}\"");
                assert_eq!(error(&pair(&bad)), expected);
            }
        }

        // `/wrap` keeps taking repeated and unknown names. The last one counts.
        let body = body(7);
        let lax = format!("{},\"public\":[9],\"lane\":0}}", &body[..body.len() - 1]);
        assert_eq!(parse(lax.as_bytes()).unwrap().public, [9]);
        let child = format!("{{\"wrap\":{lax}}}");
        assert_eq!(error(&pair(&child)), "child 1: duplicate field \"public\"");
    }

    /// What follows the start of a fifth child is not even JSON, so only a
    /// parser that stops there reports the count.
    #[test]
    fn a_fifth_child_stops_the_parser() {
        let error = |body: &str| parse_aggregate(body.as_bytes()).map(drop).unwrap_err();
        let more = "expected 2 or 4 children, got more";
        for fifth in ["0", "!", "{\"wrap\":", "\"", "[[[["] {
            assert_eq!(error(&format!("{{\"children\":[0,0,0,0,{fifth}")), more);
        }
        let long = format!("{{\"children\":[{}!", "0,".repeat(1 << 20));
        assert_eq!(error(&long), more);
        // A list of any smaller number has to be complete. So has the document.
        for list in ["0,0", "0,0,0", "0,0,0,0"] {
            for end in ["", ",", ",!", ",]}"] {
                let error = error(&format!("{{\"children\":[{list}{end}"));
                let stopped = list.len() == 7 && end == ",!";
                assert_eq!(error == more, stopped, "{list}{end}: {error}");
                assert!(stopped || error.starts_with("invalid JSON: "), "{error}");
            }
        }
        for list in ["0,0", "0,0,0,0"] {
            for end in ["]", "]}!", "]}{}"] {
                let error = error(&format!("{{\"children\":[{list}{end}"));
                assert!(error.starts_with("invalid JSON: "), "{list}{end}: {error}");
            }
            let complete = format!("{{\"children\":[{list}]}} ");
            assert!(error(&complete).starts_with("child 0: invalid type"));
        }
    }

    /// A backend from before `/aggregate` still compiles, and refuses it.
    #[test]
    fn a_backend_may_only_wrap() {
        struct WrapOnly;
        impl Backend for WrapOnly {
            fn wrap(&self, _: &WrapRequest) -> Result<WrapResponse, WrapError> {
                Err(WrapError::Internal("unused".into()))
            }
            fn lanes(&self) -> usize {
                1
            }
            fn cached_vks(&self) -> usize {
                0
            }
            fn max_cached_vks(&self) -> usize {
                1
            }
        }
        let body = json!({"children": [normalized_child(), normalized_child()]}).to_string();
        let request = parse_aggregate(body.as_bytes()).unwrap();
        assert_eq!(
            WrapOnly.aggregate(&request).unwrap_err(),
            WrapError::Invalid("this server does not support aggregates".into())
        );
    }

    #[test]
    fn request_fields_are_strict() {
        let request = parse(body(7).as_bytes()).unwrap();
        assert_eq!(request.public, [7, u64::MAX]);
        assert_eq!(request.proof_bytes, [0xab, 0xcd]);
        assert_eq!(request.profile, WrapProfile::Rate16);
        assert_eq!(request.hash, WrapHash::Keccak256);
        let valid: Value = serde_json::from_str(&body(7)).unwrap();
        for (field, values) in [
            ("profile", vec![json!("Rate16"), json!(16), Value::Null]),
            ("hash", vec![json!("sha256"), json!([])]),
            (
                "vk_hex",
                vec![json!("00"), json!("0x0"), json!("0x0g"), json!("0x+1")],
            ),
            ("proof_hex", vec![json!("0xé"), json!({}), json!(" 0x00")]),
            (
                "public",
                vec![json!([-1]), json!([1.5]), json!(["1"]), json!(1)],
            ),
        ] {
            for value in values {
                let mut bad = valid.clone();
                bad[field] = value;
                let error = parse(bad.to_string().as_bytes()).unwrap_err();
                assert!(error.contains(field), "{error}");
            }
            let mut missing = valid.clone();
            missing.as_object_mut().unwrap().remove(field);
            let error = parse(missing.to_string().as_bytes()).unwrap_err();
            assert_eq!(error, format!("missing \"{field}\""));
        }
        for (name, expected) in [
            ("auto", None),
            ("n25", Some(WrapSchedule::N25)),
            ("n26", Some(WrapSchedule::N26)),
        ] {
            let mut request = valid.clone();
            request["schedule"] = json!(name);
            let request = parse(request.to_string().as_bytes()).unwrap();
            assert_eq!(request.schedule, expected);
        }
        assert_eq!(parse(body(7).as_bytes()).unwrap().schedule, None);
        for name in [json!("N26"), json!("n24"), json!(26), Value::Null] {
            let mut bad = valid.clone();
            bad["schedule"] = name;
            let error = parse(bad.to_string().as_bytes()).unwrap_err();
            assert!(error.contains("\"schedule\""), "{error}");
        }
        for bad in ["", "[]", "{\"public\": [18446744073709551616]}", "\u{0}"] {
            assert!(parse(bad.as_bytes()).is_err());
        }
    }
}
