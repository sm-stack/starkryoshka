//! JSON over HTTP for a [`WrapService`]. There is no authentication or TLS:
//! listen on loopback or behind a proxy that provides both.
use crate::{
    threads::together,
    wrap::{
        WrapError, WrapHash, WrapProfile, WrapRequest, WrapResponse, WrapSchedule, WrapService,
    },
};
use serde_json::{Map, Value, json, value::RawValue};
use std::{
    collections::BTreeMap,
    fmt::Write,
    io,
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
    fn wrap(&self, request: &WrapRequest) -> Result<WrapResponse, WrapError>;
    fn lanes(&self) -> usize;
    fn cached_vks(&self) -> usize;
    fn max_cached_vks(&self) -> usize;
}
impl Backend for WrapService {
    fn wrap(&self, request: &WrapRequest) -> Result<WrapResponse, WrapError> {
        self.wrap(request)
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

/// One admitted wrap, running or waiting for a lane.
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
            "/wrap" => "POST",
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
        // Refuse before asking for the body. `wrap` admits atomically.
        if self.inflight.load(Relaxed) >= self.max_inflight {
            return Err(busy());
        }
        socket.restart(TIMEOUT);
        let body = head.body(socket, start, self.max_body_bytes)?;
        let request = parse(&body).map_err(|e| failure(400, e))?;
        drop(body);
        self.wrap(&request)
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

    fn wrap(&self, request: &WrapRequest) -> Result<Value, Failure> {
        let admit = |n| (n < self.max_inflight).then_some(n + 1);
        if self.inflight.try_update(Relaxed, Relaxed, admit).is_err() {
            return Err(busy());
        }
        let _admission = Admission(&self.inflight);
        // The verifier records into thread-local state, which a panic would
        // leave behind for the next request on the same thread.
        let result = thread::scope(|scope| {
            let worker = thread::Builder::new().name("wrap".into());
            let worker = worker.spawn_scoped(scope, || self.backend.wrap(request));
            worker.map(thread::ScopedJoinHandle::join)
        });
        match result {
            Ok(Ok(Ok(response))) => {
                self.completed.fetch_add(1, Relaxed);
                eprintln!(
                    "wrapped 0x{:.8} in {:.0} ms, cached {}",
                    &hex(&response.program_vkey)[2..],
                    response.total_ms,
                    response.cached_fixed
                );
                Ok(render(&response))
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

fn parse(body: &[u8]) -> Result<WrapRequest, String> {
    // Raw fields keep a large `public` list out of a generic JSON tree.
    let fields: BTreeMap<String, &RawValue> =
        serde_json::from_slice(body).map_err(|e| format!("invalid JSON: {e}"))?;
    let raw = |name: &str| match fields.get(name) {
        Some(value) => Ok(value.get()),
        None => Err(format!("missing \"{name}\"")),
    };
    let text = |name: &str| {
        serde_json::from_str::<&str>(raw(name)?).map_err(|_| format!("\"{name}\" is not a string"))
    };
    let bytes = |name: &str| {
        unhex(text(name)?).ok_or_else(|| format!("\"{name}\" is not 0x-prefixed hexadecimal"))
    };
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
        schedule: match fields.contains_key("schedule").then(|| text("schedule")) {
            None => None,
            Some(name) => schedule(name?)?,
        },
    })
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

fn render(response: &WrapResponse) -> Value {
    let stages = response.stage_ms.iter();
    let stages: Map<_, _> = stages.map(|&(name, ms)| (name.into(), json!(ms))).collect();
    json!({
        "zkvm_id": response.zkvm_id as u8,
        "program_vkey": hex(&response.program_vkey),
        "inner_vkey": hex(&response.inner_vkey),
        "chain": response.chain.iter().map(|d| hex(d)).collect::<Vec<_>>(),
        "public_values_hash": hex(&response.public_values_hash),
        "proof_hex": hex(&response.proof),
        "schedule": response.schedule.name(),
        "stage_ms": stages,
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

fn unhex(text: &str) -> Option<Vec<u8>> {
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
    use starkryoshka_adapter_common::ZkVmId;
    use std::{
        io::{Read, Write},
        net::SocketAddr,
        sync::{Arc, Condvar, Mutex},
        time::Instant,
    };

    /// Bounds every wait, so that a failed assertion cannot hang the tests.
    const PATIENCE: Duration = Duration::from_secs(10);

    /// Acts on the first public word instead of proving.
    #[derive(Default)]
    struct Stub {
        released: Mutex<bool>,
        changed: Condvar,
    }
    impl Backend for Arc<Stub> {
        fn wrap(&self, request: &WrapRequest) -> Result<WrapResponse, WrapError> {
            match request.public[0] {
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
        let length = body.len();
        let raw = format!("POST /wrap HTTP/1.1\r\nContent-Length: {length}\r\n\r\n{body}");
        send(address, raw.as_bytes())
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
            let busy: Vec<_> = (0..2)
                .map(|_| scope.spawn(|| post(address, &body(9)).0))
                .collect();
            let start = Instant::now();
            while get(address, "GET /health").2["inflight"] != 2 {
                assert!(start.elapsed() < PATIENCE, "wraps were not admitted");
                thread::sleep(Duration::from_millis(1));
            }
            assert_eq!(post(address, &body(0)).0, 503);
            // Refused from the head alone, without asking for the body.
            let head = b"POST /wrap HTTP/1.1\r\nContent-Length: 9\r\nExpect: 100-continue\r\n\r\n";
            let (status, head, _) = send(address, head);
            assert_eq!(status, 503);
            assert!(head.contains("\r\nRetry-After: 1"));
            assert_eq!(get(address, "GET /health").0, 200);
            drop(release);
            for request in busy {
                assert_eq!(request.join().unwrap(), 200);
            }
        });
        assert_eq!(post(address, &body(0)).0, 200);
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
