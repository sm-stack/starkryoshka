"""VM-less fixture preparation, isolated Tarn build and Foundry Osaka measurement.

Run each command under global_h.sh with Python 3.11+. Replay needs no Tarn
checkout. Builds and translation validation use .context/tmp/tarn.
The checked-in manifest is read-only, even when generating a new snapshot.
"""

import hashlib
import json
import os
import re
import shutil
import socket
import subprocess
import sys
import time
import tomllib
from contextlib import contextmanager
from pathlib import Path
from tempfile import TemporaryDirectory
from zipfile import ZipFile

import urllib.request

ROOT = Path(__file__).resolve().parents[1]
AXIOMS = "[propext, Classical.choice, Quot.sound]"
TARN_REV = "7dfdba89cf34b5ce9296c695442741264a1a5208"
TARN_URL = "https://github.com/sm-stack/tarn"
PROXY = bytes.fromhex("4e59b44847b379578588920ca78fbf26c0b4956c")

PKG = ROOT / "tarn/l1-verifier"
SOURCE = PKG / "contracts/registry"
BASE = ROOT / "core/l1-verifier/fixtures"
PROOFS = BASE / "vmless"
# These names are part of the signed-off manifest, archive and Foundry permissions.
FROZEN_BASE = Path("crates/stage-b-core-pcs/fixtures")
FROZEN_PKG = Path("tarn/stage-b-vmless")
TMP = ROOT / ".context/tmp"
TARN = TMP / "tarn"
OPENING = PKG / "opening"
PARTS = [(PKG, "StageBVmless"), (OPENING, "VmlessOpening")]
NAMES = ("production", "counter", "leanvm")
MANIFEST = PKG / "MANIFEST.json"
SOUNDNESS = PKG / "soundness"
THEOREMS = (
    "factored_leaf", "degrees", "closing_sound", "core_n19", "outer_n17", "sharp",
    "i4", "composed", "exact_core", "exact_outer", "piop_bound", "leaf_index",
)


def word(value):
    return value.to_bytes(32, "big")


class Anvil:
    def __init__(self, port):
        self.url = f"http://127.0.0.1:{port}"
        for _ in range(100):
            try:
                self.sender = self.rpc("eth_accounts")[0]
                return
            except OSError:
                time.sleep(0.05)
        raise RuntimeError("Anvil failed to start")

    def rpc(self, method, *params):
        body = json.dumps(dict(jsonrpc="2.0", id=1, method=method, params=params))
        req = urllib.request.Request(self.url, data=body.encode(), headers={"Content-Type": "application/json"})
        with urllib.request.urlopen(req, timeout=30) as response:
            message = json.load(response)
        if "error" in message:
            raise RuntimeError(message["error"])
        return message["result"]


def strip_comments(text):
    text = re.sub(r"/-.*?-/", "", text, flags=re.S)
    return re.sub(r"--.*", "", text)


def keccak(data):
    out = subprocess.check_output(["cast", "keccak", "0x" + data.hex()], text=True).strip()
    return bytes.fromhex(out[2:])


def bundle(source):
    """Creation code and pinned code hash of every contract in a Tarn deployment library, Main last."""
    pairs = re.findall(r'install\(\s*hex"([0-9a-f]+)",\s*hex"([0-9a-f]{64})"\s*\)', source)
    if not pairs or len(pairs) != source.count("install(") - 1:
        sys.exit("unexpected Tarn deployment library")
    return [(bytes.fromhex(init), bytes.fromhex(code)) for init, code in pairs]


def runtime(init, code):
    """The runtime that creation code returns, checked against its hash and the size limits."""
    # PUSH2 length, DUP1, PUSH2 or PUSH1 offset, PUSH0, CODECOPY, PUSH0, RETURN.
    match = re.search(rb"\x61(..)\x80(?:\x60(.)|\x61(..))\x5f\x39\x5f\xf3", init, re.S)
    if not match:
        sys.exit("creation code has no runtime copy")
    size, offset = int.from_bytes(match[1], "big"), int.from_bytes(match[2] or match[3], "big")
    body = init[offset:]
    if offset != match.end() or len(body) != size or keccak(body) != code:
        sys.exit("creation code differs from the pinned runtime")
    if not 0 < size <= 24576 or len(init) > 49152:
        sys.exit(f"contract over EIP-170/EIP-3860: runtime {size}, creation {len(init)}")
    return body


def lean():
    """Kernel-check the VM-less schedules and pin every printed dependency list."""
    forbidden = re.compile(r"\b(sorry|admit|axiom|native_decide)\b")
    sources = list(SOUNDNESS.glob("*.lean"))
    for folder in ("Beep", "BeepRvm", "BeepVmless", "Recmo"):
        sources.extend((SOUNDNESS / folder).rglob("*.lean"))
    for path in sorted(sources):
        match = forbidden.search(strip_comments(path.read_text()))
        if match:
            sys.exit(f"{path.relative_to(ROOT)}: forbidden {match[0]}")
    # Lake itself holds the package graph in memory. Release it before
    # checking the large certificates and all of their dependants.
    targets = ["Beep.Domain", "BeepVmless.Terminal", "BeepVmless.Leaves",
               "BeepVmless.Params", "BeepVmless.Pins"]
    build = subprocess.run(["lake", "build", *targets], cwd=SOUNDNESS,
                           capture_output=True, text=True)
    log = build.stdout + build.stderr
    if build.returncode or "declaration uses 'sorry'" in log:
        sys.exit(log[-20000:])
    search = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"],
                                     cwd=SOUNDNESS, text=True).strip()
    for module in ("Beep/Certs/Round0", "Beep/Certs/Round1", "BeepVmless/Domains",
                   "BeepVmless/Schedules", "BeepVmless/Budget", "BeepVmlessSoundness"):
        print(f"Checking {module}", flush=True)
        output = SOUNDNESS / f".lake/build/lib/lean/{module}.olean"
        output.parent.mkdir(parents=True, exist_ok=True)
        run = subprocess.run(["lean", "-j1", "-o", output, f"{module}.lean"], cwd=SOUNDNESS,
                             env=dict(os.environ, LEAN_PATH=search), capture_output=True, text=True)
        out = run.stdout + run.stderr
        if run.returncode:
            sys.stdout.write(out[-20000:])
            sys.exit(f"Lean failed for {module}")
        if "declaration uses 'sorry'" in out:
            sys.exit("a declaration uses sorry")
    for name in THEOREMS:
        expected = "does not depend on any axioms" if name == "degrees" else f"depends on axioms: {AXIOMS}"
        found = re.findall(rf"'BeepVmless\.{name}' (.*)$", out, re.M)
        if found != [expected]:
            sys.exit(f"BeepVmless.{name}: got {found or 'no output'}, want {expected}")
    print(f"VM-less soundness: {len(THEOREMS)}/12 theorems, degrees axiom-free, remaining axioms {AXIOMS}")


def build_inputs():
    sources = [PKG / "contracts/Dispatch.sol", PKG / "foundry.toml"]
    for package, _ in PARTS:
        config = package / "Tarn.toml"
        if tomllib.loads(config.read_text())["tarn_rev"] != TARN_REV:
            raise ValueError(f"wrong Tarn revision in {config}")
        sources.append(config)
        sources.extend((package / "src").glob("*.lean"))
    profile = tomllib.loads((PKG / "foundry.toml").read_text())["profile"]["default"]
    return {
        "TARN_REV": TARN_REV,
        "foundry": {k: profile[k] for k in ("solc", "optimizer", "optimizer_runs", "via_ir", "evm_version")},
        # Hash the contents of shared modules through both package paths.
        "sources_sha256": {
            path.relative_to(PKG).as_posix(): hashlib.sha256(path.read_bytes()).hexdigest()
            for path in sorted(sources)
        },
    }


def check_pins(expected, actual, label):
    different = expected.keys() ^ actual.keys()
    different.update(k for k in expected.keys() & actual.keys() if expected[k] != actual[k])
    if different:
        raise ValueError(f"{MANIFEST.name} mismatch ({label}): {', '.join(sorted(different))}")


def qualification_hashes():
    paths = [SOUNDNESS / "BeepVmless" / name for name in ("Pins.lean", "Budget.lean", "Schedules.lean")]
    paths.append(SOUNDNESS / "BeepVmlessSoundness.lean")
    paths += [PROOFS / f"{name}.bin" for name in NAMES]
    paths += [BASE / f"{name}.statement" for name in NAMES]
    paths += [BASE / "leanvm.json", BASE / "registry.json"]
    paths += [BASE / f"leanvm.{ext}" for ext in ("key", "n25", "n22", "n20")]
    for name, extra in (("zisk", "bridge.n22"), ("sp1", "n26")):
        paths += [ROOT / f"adapters/{name}-verifier/fixtures/{name}.{ext}"
                  for ext in (extra, "n22", "n20", "n19", "bin", "json")]
    paths += [ROOT / "core/rvm/fixtures" / name for name in (
        "adapter_n22.bin", "shrink_n20.bin", "shrink_n20.program",
        "shrink_n20.statement", "core_n19.bin", "core_n19.statement",
    )]
    paths += [ROOT / f"adapters/leanvm-verifier/fixtures/{name}.opening"
              for name in ("leanvm", "leanvm_second")]
    # The frozen manifest identifies fixtures by their original paths.
    def manifest_name(path):
        if path.is_relative_to(BASE):
            return (FROZEN_BASE / path.relative_to(BASE)).as_posix()
        if path.is_relative_to(SOUNDNESS):
            return (FROZEN_PKG / "soundness" / path.relative_to(SOUNDNESS)).as_posix()
        rel = path.relative_to(ROOT)
        if rel.parts[0] in ("core", "adapters"):
            return (Path("crates") / rel.relative_to(rel.parts[0])).as_posix()
        return rel.as_posix()

    return {manifest_name(path): hashlib.sha256(path.read_bytes()).hexdigest()
            for path in sorted(paths)}


def checked_inputs():
    expected = json.loads(MANIFEST.read_text())
    # Measured data is separate from the compiler inputs. The Osaka runner
    # pins the whole file. Check the exact witnesses and budget inputs here.
    qualification = expected.pop("qualification")
    check_pins(qualification["sha256"], qualification_hashes(), "qualification SHA-256")
    pins = expected.pop("runtimes")
    compiler = expected.pop("solc")
    inputs = build_inputs()
    check_pins(expected.pop("sources_sha256"), inputs.pop("sources_sha256"), "source SHA-256")
    check_pins(expected, inputs, "build settings")
    return pins, compiler


def restore(archive):
    """Stage only the two prebuilt Tarn outputs. Keep all repository inputs local."""
    with ZipFile(archive) as z:
        for package, name in PARTS:
            out = package / ".tarn/out"
            out.mkdir(parents=True, exist_ok=True)
            files = {f"runtime/{name}/bundle.json"}
            for stem in (name, "sat_0"):
                files.update(f"runtime/{name}/{stem}{suffix}" for suffix in (".hex", ".creation.hex"))
            for filename in (f"{name}Deploy.sol", f"I{name}.sol"):
                files.add(f"{FROZEN_PKG}/contracts/src/generated/{filename}")
            for member in sorted(files):
                path = out / Path(member).name
                data = z.read(member)
                if path.exists() and path.read_bytes() != data:
                    raise ValueError(f"refusing to overwrite a different build at {path}")
                if not path.exists():
                    path.write_bytes(data)


def fixtures():
    out = PKG / ".tarn/fixtures"
    out.mkdir(parents=True, exist_ok=True)
    for name in NAMES:
        path = PROOFS / f"{name}.bin"
        proof = path.read_bytes()
        statement = (BASE / f"{name}.statement").read_bytes()
        if len(statement) != 65 or len(proof) >= 40000:
            raise ValueError("invalid fixture length")
        data = bytes(31) + statement + proof
        head = bytes.fromhex("8e760afe") + word(32) + word(len(data))
        (out / path.name).write_bytes(head + data + bytes(-len(data) % 32))


def tarn(command, package):
    """Reuse the pinned checkout to populate the sibling package's Lake dependency."""
    revision = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=TARN, text=True).strip()
    if revision != TARN_REV:
        raise ValueError("wrong Tarn revision")
    library = package / ".tarn/.lake/packages/tarn"
    if package == OPENING and not library.exists():
        library.parent.mkdir(parents=True, exist_ok=True)
        library.symlink_to(PKG / ".tarn/.lake/packages/tarn", target_is_directory=True)
    if not library.exists():
        library.parent.mkdir(parents=True, exist_ok=True)
        subprocess.run(["git", "clone", "--quiet", "--no-checkout", TARN, library], check=True)
        subprocess.run(["git", "checkout", "--quiet", "--detach", TARN_REV], cwd=library, check=True)
        subprocess.run(["git", "remote", "set-url", "origin", TARN_URL], cwd=library, check=True)
    if subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=library, text=True).strip() != TARN_REV:
        raise ValueError("wrong Tarn library revision")
    fast = command == "fast"
    if fast:
        command = "build"
    args = [TARN / "target/release/tarn", command]
    if command != "check":
        args += ["-j", "1"]
    if fast:
        args.append("--fast")
    if command in {"build", "verify"}:
        args += ["--opt-jobs", "1"]
    subprocess.run(args, cwd=package, check=True)


def address_of(init):
    return keccak(b"\xff" + PROXY + bytes(32) + keccak(init))[12:]


def contracts_for(package, name):
    out = package / ".tarn/out"
    if (out / "bundle.json").exists():
        return bundle((out / f"{name}Deploy.sol").read_text())
    init = bytes.fromhex((out / f"{name}.creation.hex").read_text())
    code = bytes.fromhex((out / f"{name}.hex").read_text())
    return [(init, keccak(code))]


def runtime_pin(body):
    return dict(size=len(body), keccak256=keccak(body).hex(), sha256=hashlib.sha256(body).hexdigest())


def runtime_manifest():
    """Match the binaries used by Tarn verification to the CREATE2 deployment."""
    pins = {}
    for package, name in PARTS:
        out = package / ".tarn/out"
        contracts = contracts_for(package, name)
        # The deployment library installs satellites in order, then Main.
        names = [f"sat_{i}" for i in range(len(contracts) - 1)] + [name]
        for filename, (creation, code) in zip(names, contracts, strict=True):
            init = bytes.fromhex((out / f"{filename}.creation.hex").read_text())
            body = bytes.fromhex((out / f"{filename}.hex").read_text())
            if init != creation or runtime(init, code) != body or len(body) >= 24576:
                raise ValueError(f"{name}/{filename} runtime mismatch or too large")
            pins[f"{name}/{filename}"] = dict(runtime_pin(body), address=address_of(init).hex())
    return pins


def opening_fixtures():
    """Generate benchmark inputs from actual deployed reduction return data."""
    dest = OPENING / ".tarn/fixtures"
    dest.mkdir(parents=True, exist_ok=True)
    with osaka() as node:
        target = install(node, contracts_for(*PARTS[0]))
        for name in NAMES:
            original = (PKG / ".tarn/fixtures" / f"{name}.bin").read_bytes()
            request = {"to": target, "data": "0x" + original.hex(), "gas": hex(2**24)}
            result = bytes.fromhex(node.rpc("eth_call", request, "latest")[2:])
            if len(result) != 74 * 32:
                raise RuntimeError("incorrect reduction width")
            (dest / f"{name}.bin").write_bytes(original + result)


def artifact(name):
    path = PKG / f"contracts/out/{name}.sol/{name}.json"
    return json.loads(path.read_text())


def compiler_settings():
    # Forge executes on Osaka but solc 0.8.28 targets Prague for Dispatch.
    metadata = artifact("Dispatch")["metadata"]
    return {"version": metadata["compiler"]["version"], **metadata["settings"]}


def setup_registry():
    """Copy the actual registry with local code pins, compiled afresh by Forge."""
    dest = PKG / "contracts/src"
    (dest / "generated").mkdir(parents=True, exist_ok=True)
    for name in ("ProgramChainRegistry", "IProgramChainRegistry", "Poseidon2Goldilocks", "Poseidon2Keys"):
        shutil.copyfile(SOURCE / f"{name}.sol", dest / f"{name}.sol")
    contracts = []
    checks = ["core.codehash == STAGE_B_RVM_CORE_HASH"]
    targets = ["// SPDX-License-Identifier: UNLICENSED", "pragma solidity 0.8.28;"]
    for role, (package, name) in zip(("REDUCTION", "OPENING"), PARTS, strict=True):
        for filename in (f"{name}Deploy.sol", f"I{name}.sol"):
            shutil.copyfile(package / ".tarn/out" / filename, dest / "generated" / filename)
        if not (package / ".tarn/out/bundle.json").exists():
            # Tarn generates CREATE for an unsplit module. Use the same
            # deterministic proxy as the reduction and the Anvil replay.
            [(init, code)] = contracts_for(package, name)
            (dest / "generated" / f"{name}Deploy.sol").write_text(f"""// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.28;
library {name}Deploy {{
    function deploy() internal returns (address) {{
        address at = address(uint160(0x00{address_of(init).hex()}));
        if (at.code.length == 0) {{
            address proxy = address(uint160(0x00{PROXY.hex()}));
            (bool ok,) = proxy.call(abi.encodePacked(bytes32(0), hex"{init.hex()}"));
            require(ok);
        }}
        require(at.codehash == 0x{code.hex()});
        return at;
    }}
}}
""")
        for init, code in contracts_for(package, name):
            body = runtime(init, code)
            if not 0 < len(body) < 24576:
                raise ValueError("invalid verifier runtime size")
            print(f"{role} runtime {len(contracts)}: {len(body)} bytes")
            address = f"address(uint160(0x00{address_of(init).hex()}))"
            checks.append(f"{address}.codehash == 0x{code.hex()}")
            contracts.append((init, code))
        targets.append(f"address constant {role} = {address};")
    (dest / "generated/Targets.sol").write_text("\n".join(targets) + "\n")
    subprocess.run(["forge", "build", "-j", "1", "contracts/Dispatch.sol"], cwd=PKG, check=True)
    dispatch = bytes.fromhex(artifact("Dispatch")["deployedBytecode"]["object"][2:])
    if not 0 < len(dispatch) < 24576:
        raise ValueError("invalid dispatch size")
    print(f"Dispatch runtime: {len(dispatch)} bytes")
    (dest / "generated/StageBRvmCoreHash.sol").write_text(f"""// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.28;
bytes32 constant STAGE_B_RVM_CORE_HASH = 0x{keccak(dispatch).hex()};
function stageBRvmCoreReady(address core) view returns (bool) {{
    return {" && ".join(checks)};
}}
""")
    return contracts, dispatch


def checked_deployment():
    """Check the freeze before Forge tests, Anvil replay or Tarn verification."""
    pins, compiler = checked_inputs()
    dispatch_pin = pins.pop("Dispatch")
    check_pins(pins, runtime_manifest(), "Tarn runtime")
    contracts, dispatch = setup_registry()
    check_pins(compiler, compiler_settings(), "Dispatch compiler settings")
    check_pins(dispatch_pin, runtime_pin(dispatch), "Dispatch runtime")
    print(f"{MANIFEST.name}: source hashes, settings and {len(pins) + 1} runtime pins match", flush=True)
    return contracts


def tx(node, data, to=None, expected=None, trace_out=None):
    request = {"from": node.sender, "gas": hex(2**24), "data": "0x" + data.hex()}
    if to:
        request["to"] = to
    if expected is not None and node.rpc("eth_call", request, "latest") != "0x" + expected.hex():
        raise RuntimeError("wrong return value")
    txid = node.rpc("eth_sendTransaction", request)
    for _ in range(200):
        receipt = node.rpc("eth_getTransactionReceipt", txid)
        if receipt:
            if int(receipt["status"], 16) != 1:
                raise RuntimeError("reverted transaction")
            if trace_out is not None:
                trace = node.rpc("debug_traceTransaction", txid, {"tracer": "callTracer"})
                trace_out.extend(call_summary(trace))
            return receipt["contractAddress"], int(receipt["gasUsed"], 16)
        time.sleep(0.05)
    raise RuntimeError("missing receipt")


def call_summary(trace):
    """Report inclusive intervals of the measured call without storing the proof."""
    labels = {}
    for package, part in PARTS:
        out = package / ".tarn/out"
        manifest = out / "bundle.json"
        satellites = json.loads(manifest.read_text())["satellites"] if manifest.exists() else []
        main = address_of(contracts_for(package, part)[-1][0])
        labels["0x" + main.hex()] = (part, None)
        for i, sat in enumerate(satellites):
            # Every Tarn array stub sends its frame ID in the first word.
            plan = out / f"sat_{i}.plan"
            if plan.exists():
                ids = [int(line.split()[1]) for line in plan.read_text().splitlines() if line.startswith("FN ")]
                names = dict(zip(ids, sat["functions"], strict=True))
            else:
                # Release archives omit compiler plans. Keep the actual frame IDs.
                names = {r["id"]: f"frame {r['id']}" for r in sat["routes"]}
            address = "0x" + sat["address"].removeprefix("0x").lower()
            labels[address] = (f"{part} sat {i}", {r["id"]: names[r["id"]] for r in sat["routes"]})

    def visit(call, depth):
        if call.get("error"):
            raise RuntimeError(f"failed subcall at depth {depth}")
        if depth < 2:
            label = ("registry", "dispatcher")[depth]
        else:
            label, frames = labels[call["to"].lower()]
            if frames is not None:
                label += " / " + frames[int(call["input"][2:66], 16)]
        children = call.get("calls", ())
        gas = int(call["gasUsed"], 16)
        local = gas - sum(int(child["gasUsed"], 16) for child in children)
        yield dict(depth=depth, contract=label, gas=gas, exclusive=local)
        for child in children:
            yield from visit(child, depth + 1)

    yield from visit(trace, 0)


def install(node, contracts):
    for init, code in contracts:
        tx(node, bytes(32) + init, "0x" + PROXY.hex())
        address = address_of(init)
        actual = node.rpc("eth_getCode", "0x" + address.hex(), "latest")
        if actual != "0x" + runtime(init, code).hex():
            raise RuntimeError("runtime mismatch")
    return "0x" + address.hex()


def measure(node, contracts, result):
    """One deployment with a separate cold transaction for each proof."""
    install(node, contracts)
    dispatch = artifact("Dispatch")
    core, _ = tx(node, bytes.fromhex(dispatch["bytecode"]["object"][2:]))
    code = bytes.fromhex(node.rpc("eth_getCode", core, "latest")[2:])
    if code != bytes.fromhex(dispatch["deployedBytecode"]["object"][2:]):
        raise RuntimeError("dispatcher runtime mismatch")
    init = bytes.fromhex(artifact("ProgramChainRegistry")["bytecode"]["object"][2:])
    registry, _ = tx(node, init + word(int(node.sender, 16)) + word(int(core, 16)) + keccak(code))
    runtime_bytes = (len(node.rpc("eth_getCode", registry, "latest")) - 2) // 2
    if not 0 < runtime_bytes < 24576:
        raise RuntimeError("invalid registry runtime size")
    print(f"registry runtime: {runtime_bytes} bytes")
    generic = json.loads((BASE / "registry.json").read_text())
    leanvm = json.loads((BASE / "leanvm.json").read_text())
    routes = [
        ([generic["adapter"], generic["shrink"]], generic["vk"]),
        ([generic["counterAdapter"], generic["counterShrink"]], generic["counterVk"]),
        (leanvm["programs"], leanvm["vk"]),
    ]
    add = keccak(b"addChain(uint8,bytes32[])")[:4]
    register = keccak(b"register(uint8,uint32,bytes32)")[:4]
    verify = keccak(b"verifyFor(uint8,uint32,bytes32,bytes32,bytes)")[:4]
    measurements = {}
    for i, (name, (programs, vk)) in enumerate(zip(NAMES, routes, strict=True)):
        raw = (BASE / f"{name}.statement").read_bytes()
        proof = (PROOFS / f"{name}.bin").read_bytes()
        chain = b"".join(bytes.fromhex(p[2:]) for p in programs)
        tx(node, add + word(3) + word(64) + word(len(programs)) + chain, registry, word(i))
        header = word(3) + word(i) + bytes.fromhex(vk[2:])
        tx(node, register + header, registry, raw[1:33])
        call = verify + header + raw[33:] + word(160) + word(len(proof)) + proof + bytes(-len(proof) % 32)
        calls = []
        _, gas = tx(node, call, registry, word(1), calls)
        tokens = 4 * len(call) - 3 * call.count(0)
        intrinsic = 21000 + 4 * tokens
        floor = 21000 + 10 * tokens
        measurements[name] = dict(depth=len(programs), proof=len(proof), calldata=len(call),
                                  intrinsic=intrinsic, floor=floor, receipt=gas)
        if gas > floor:
            measurements[name]["execution"] = gas - intrinsic
        # Anvil includes intrinsic gas in the root callTracer frame.
        if calls[0]["gas"] != gas or gas <= floor:
            raise RuntimeError("receipt and call trace disagree or floor is binding")
        calls[0]["exclusive"] -= intrinsic
        if sum(row["exclusive"] for row in calls) != gas - intrinsic:
            raise RuntimeError("execution breakdown does not reconcile")
        print(name, measurements[name], flush=True)
        for row in calls:
            print(f"  {row['contract']:<48} {row['exclusive']:>9,}")
        measurements[name]["calls"] = calls
    (TMP / result).write_text(json.dumps(measurements, indent=2) + "\n")


def stage_test_fixtures(root):
    """Recreate the frozen Foundry suite's relative paths only in scratch."""
    for source, files in (
        (BASE, ["registry.json", "leanvm.json", *(f"{name}.statement" for name in NAMES)]),
        (PROOFS, [f"{name}.bin" for name in NAMES]),
    ):
        target = root / FROZEN_BASE / source.relative_to(BASE)
        target.mkdir(parents=True, exist_ok=True)
        for name in files:
            shutil.copyfile(source / name, target / name)


def foundry(fast=False):
    if fast:
        print("Unpinned fast build, excluded from freeze verification", flush=True)
        runtime_manifest()
        contracts, _ = setup_registry()
    else:
        contracts = checked_deployment()
    with TemporaryDirectory(dir=TMP) as work:
        root = Path(work)
        pkg = root / PKG.relative_to(ROOT)
        for folder in ("contracts/src", "contracts/test"):
            shutil.copytree(PKG / folder, pkg / folder)
        for rel in ("contracts/Dispatch.sol", "foundry.toml"):
            shutil.copyfile(PKG / rel, pkg / rel)
        stage_test_fixtures(root)
        subprocess.run(["forge", "test", "-j", "1", "-vv"], cwd=pkg, check=True)
    with osaka() as node:
        measure(node, contracts, "vmless-fast-gas.json" if fast else "vmless-gas.json")


@contextmanager
def osaka():
    with socket.socket() as sock:
        sock.bind(("127.0.0.1", 0))
        port = sock.getsockname()[1]
    with subprocess.Popen(["anvil", "--silent", "--host", "127.0.0.1", "--port", str(port),
                           "--hardfork", "osaka", "--enable-tx-gas-limit", "--threads", "1"]) as node:
        try:
            yield Anvil(port)
        finally:
            node.terminate()


if __name__ == "__main__":
    TMP.mkdir(parents=True, exist_ok=True)
    action = sys.argv[1] if len(sys.argv) > 1 else None
    if action == "restore" and len(sys.argv) != 3:
        raise SystemExit("usage: vmless.py restore <stage-b-vmless-osaka.zip>")
    if action in {"foundry", "foundry-fast"}:
        foundry(fast=action == "foundry-fast")
    elif action == "restore":
        checked_inputs()
        restore(Path(sys.argv[2]))
        checked_deployment()
    elif action == "lean":
        lean()
    elif action == "sources":
        checked_inputs()
        print(f"{MANIFEST.name}: source hashes and settings match")
    elif action == "manifest":
        checked_deployment()
    elif action == "snapshot":
        inputs = build_inputs()
        pins = runtime_manifest()
        _, dispatch = setup_registry()
        pins["Dispatch"] = runtime_pin(dispatch)
        path = TMP / "vmless-manifest.json"
        # A new release must supply fresh measurements after replay.
        snapshot = dict(inputs, solc=compiler_settings(), runtimes=pins,
                        qualification={"sha256": qualification_hashes()})
        path.write_text(json.dumps(snapshot, indent=2, sort_keys=True) + "\n")
        print(f"Review candidate {path} against {MANIFEST}")
    elif action == "verify":
        checked_deployment()
        for package, _ in PARTS:
            tarn("verify", package)
        checked_deployment()
    elif action in {"check", "fast", "build"}:
        fixtures()
        tarn(action, PKG)
        if action in {"fast", "build"}:
            opening_fixtures()
        tarn(action, OPENING)
    else:
        raise SystemExit("expected lean, sources, restore ZIP, snapshot, manifest, check, fast, build, "
                         "foundry-fast, foundry or verify")
