//! Replay a VM-less proof against a pinned public statement.
use starkryoshka_adapter_common::{PublicInputs, ZkVmId};
use starkryoshka_l1_verifier::{MAX_BYTES, vmless::verify};
use starkryoshka_rvm::registry::GKR_KECCAK;
use std::{env, fs::File, io::Read};

type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
const ROUTES: [&str; 7] = [
    "production",
    "counter",
    "leanvm",
    "zisk",
    "sp1",
    "leanpcs",
    GKR_KECCAK,
];
const USAGE: &str = "usage: starkryoshka verify all | verify <production|counter|leanvm|zisk|sp1|leanpcs|gkr-keccak> [proof.bin]";

fn registered(zkvm_id: ZkVmId, json: &str) -> Result<PublicInputs> {
    let route: serde_json::Value = serde_json::from_str(json)?;
    let field = |name: &str| -> Result<[u8; 32]> {
        let data = route[name]
            .as_str()
            .and_then(|s| s.strip_prefix("0x"))
            .ok_or("expected hex")?;
        let mut raw = [0; 32];
        hex::decode_to_slice(data, &mut raw)?;
        Ok(raw)
    };
    Ok(PublicInputs {
        zkvm_id,
        program_vkey: field("v")?,
        public_values_hash: field("pvh")?,
    })
}

fn fixture(name: &str) -> Result<(PublicInputs, &'static [u8])> {
    macro_rules! core_route {
        ($name:literal) => {{
            let raw: &[u8; 65] =
                include_bytes!(concat!("../../l1-verifier/fixtures/", $name, ".statement"));
            if raw[0] != ZkVmId::LeanVm as u8 {
                return Err("wrong statement ID".into());
            }
            let public = PublicInputs {
                zkvm_id: ZkVmId::LeanVm,
                program_vkey: raw[1..33].try_into()?,
                public_values_hash: raw[33..].try_into()?,
            };
            (
                public,
                include_bytes!(concat!("../../l1-verifier/fixtures/vmless/", $name, ".bin")),
            )
        }};
    }
    Ok(match name {
        "production" => core_route!("production"),
        "counter" => core_route!("counter"),
        "leanvm" => core_route!("leanvm"),
        "leanpcs" => core_route!("leanpcs"),
        GKR_KECCAK => core_route!("gkr_keccak"),
        "zisk" => (
            registered(
                ZkVmId::Zisk,
                include_str!("../../../adapters/zisk-verifier/fixtures/zisk.json"),
            )?,
            include_bytes!("../../../adapters/zisk-verifier/fixtures/zisk.bin"),
        ),
        "sp1" => (
            registered(
                ZkVmId::Sp1,
                include_str!("../../../adapters/sp1-verifier/fixtures/sp1.json"),
            )?,
            include_bytes!("../../../adapters/sp1-verifier/fixtures/sp1.bin"),
        ),
        _ => return Err(USAGE.into()),
    })
}

fn replay(route: &str, proof: Option<&[u8]>) -> Result<()> {
    let (statement, pinned) = fixture(route)?;
    let bytes = proof.unwrap_or(pinned);
    verify(statement, bytes)?;
    println!("{route} verified ({} bytes)", bytes.len());
    Ok(())
}

fn run(args: &[String]) -> Result<()> {
    match args {
        [flag] if flag == "--help" || flag == "-h" => println!("{USAGE}"),
        [cmd, name] if cmd == "verify" && name == "all" => {
            for route in ROUTES {
                replay(route, None)?;
            }
        }
        [cmd, name] if cmd == "verify" => replay(name, None)?,
        [cmd, name, path] if cmd == "verify" && ROUTES.contains(&name.as_str()) => {
            let mut bytes = Vec::new();
            File::open(path)?
                .take(MAX_BYTES as u64)
                .read_to_end(&mut bytes)?;
            replay(name, Some(&bytes))?;
        }
        _ => return Err(USAGE.into()),
    }
    Ok(())
}

fn main() -> std::process::ExitCode {
    if let Err(error) = run(&env::args().skip(1).collect::<Vec<_>>()) {
        eprintln!("{error}");
        return std::process::ExitCode::FAILURE;
    }
    std::process::ExitCode::SUCCESS
}

#[test]
fn replay_pinned_statements() -> Result<()> {
    run(&["verify".into(), "all".into()])?;
    for source in ROUTES {
        let (_, proof) = fixture(source)?;
        for target in ROUTES {
            assert_eq!(
                replay(target, Some(proof)).is_ok(),
                source == target,
                "proof from {source} on {target}"
            );
        }
        let reject = |bytes: &[u8]| assert!(replay(source, Some(bytes)).is_err(), "{source}");
        reject(&[]);
        reject(&proof[..proof.len() - 1]);
        let mut changed = proof.to_vec();
        // Commitment, public messages, opening and final authentication data.
        for i in [
            0,
            32,
            32 + 3840,
            32 + 5008,
            proof.len() - 336,
            proof.len() - 1,
        ] {
            changed[i] ^= 1;
            reject(&changed);
            changed[i] ^= 1;
        }
        changed.extend([0; 32]);
        reject(&changed);
    }
    assert!(run(&["verify".into(), "all".into(), "proof".into()]).is_err());
    Ok(())
}
