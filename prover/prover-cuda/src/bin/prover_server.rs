//! Persistent wrap server. See the README for the endpoints.
use starkryoshka_prover_cuda::{
    server::{MAX_INFLIGHT, Server},
    wrap::{DEFAULT_CACHED_VKS, MAX_LANES, WrapService},
};
use std::{net::TcpListener, process::ExitCode};

const USAGE: &str = "usage: prover-server [--bind 127.0.0.1:8080] [--lanes 1..8] \
[--max-cached-vks N] [--max-body-bytes 16777216] [--max-inflight 1..256]";

#[derive(Debug, PartialEq, Eq)]
struct Options {
    bind: String,
    lanes: usize,
    max_cached_vks: usize,
    max_body_bytes: usize,
    max_inflight: usize,
}
impl Options {
    fn parse(args: &[String]) -> Option<Self> {
        let mut options = Self {
            bind: "127.0.0.1:8080".into(),
            lanes: if cfg!(feature = "cuda") { 2 } else { 1 },
            max_cached_vks: DEFAULT_CACHED_VKS,
            max_body_bytes: 16 << 20,
            max_inflight: 0,
        };
        let (pairs, rest) = args.as_chunks::<2>();
        if !rest.is_empty() {
            return None;
        }
        for [flag, value] in pairs {
            let within = |max| value.parse().ok().filter(|n| (1..=max).contains(n));
            match flag.as_str() {
                "--bind" => options.bind.clone_from(value),
                "--lanes" => options.lanes = within(MAX_LANES)?,
                "--max-cached-vks" => options.max_cached_vks = within(usize::MAX)?,
                "--max-body-bytes" => options.max_body_bytes = within(usize::MAX)?,
                "--max-inflight" => options.max_inflight = within(MAX_INFLIGHT)?,
                _ => return None,
            }
        }
        if options.max_inflight == 0 {
            options.max_inflight = 2 * options.lanes;
        }
        Some(options)
    }
}

fn run(options: &Options) -> Result<(), Box<dyn std::error::Error>> {
    // Fail on a busy address before the slower device setup.
    let listener = TcpListener::bind(&options.bind)?;
    let service = WrapService::new(options.lanes, options.max_cached_vks)?;
    let capacity = service.max_cached_vks();
    if capacity < options.max_cached_vks {
        eprintln!("device memory holds {capacity} cached keys");
    }
    eprintln!(
        "prover-server listening on {} ({}, {} lanes, {} inflight)",
        listener.local_addr()?,
        if cfg!(feature = "cuda") {
            "CUDA"
        } else {
            "CPU"
        },
        options.lanes,
        options.max_inflight
    );
    let server = Server::new(service, options.max_body_bytes, options.max_inflight);
    Ok(server.run(&listener)?)
}

fn main() -> ExitCode {
    let args: Vec<_> = std::env::args().skip(1).collect();
    let Some(options) = Options::parse(&args) else {
        eprintln!("{USAGE}");
        return ExitCode::FAILURE;
    };
    // A pool worker that waits inside one proof can start a stage of another
    // on the same stack, once per concurrent wrap.
    // SAFETY: No other thread exists yet.
    unsafe { std::env::set_var("RUST_MIN_STACK", "67108864") };
    match run(&options) {
        Ok(()) => ExitCode::SUCCESS,
        Err(e) => {
            eprintln!("prover-server: {e}");
            ExitCode::FAILURE
        }
    }
}

#[test]
fn options_have_defaults_and_bounds() {
    let parse = |s: &str| {
        let args: Vec<_> = s.split_whitespace().map(String::from).collect();
        Options::parse(&args)
    };
    let defaults = parse("").unwrap();
    assert_eq!(defaults.bind, "127.0.0.1:8080");
    assert_eq!(defaults.lanes, if cfg!(feature = "cuda") { 2 } else { 1 });
    assert_eq!(defaults.max_inflight, 2 * defaults.lanes);
    assert_eq!(
        defaults.max_cached_vks,
        if cfg!(feature = "cuda") { 32 } else { 4 }
    );
    assert_eq!(defaults.max_body_bytes, 16 << 20);
    let all =
        parse("--bind [::1]:0 --max-inflight 3 --lanes 8 --max-cached-vks 4 --max-body-bytes 1000");
    let expected = Options {
        bind: "[::1]:0".into(),
        lanes: 8,
        max_cached_vks: 4,
        max_body_bytes: 1000,
        max_inflight: 3,
    };
    assert_eq!(all, Some(expected));
    assert_eq!(parse("--lanes 4").unwrap().max_inflight, 8);
    for bad in [
        "--lanes",
        "--lanes 0",
        "--lanes 9",
        "--lanes two",
        "--max-cached-vks 0",
        "--max-body-bytes 0",
        "--max-body-bytes -1",
        "--max-inflight 0",
        "--max-inflight 257",
        "--help x",
        "8080",
    ] {
        assert_eq!(parse(bad), None, "{bad}");
    }
}
