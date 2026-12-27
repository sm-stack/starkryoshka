"""VM-less fixture preparation, isolated Tarn build and Foundry Osaka measurement.

Run each command under global_h.sh. This script never updates frozen bundles.
Use the checkout in .context/tmp/tarn for both the CLI and the Lake library.
"""

import hashlib
import json
import shutil
import socket
import subprocess
import sys
import time
from contextlib import contextmanager
from pathlib import Path

from stage_b_rvm import PROXY, ROOT, TARN_REV, TARN_URL, bundle, keccak, runtime
from tarn_osaka import Anvil, word

PKG = ROOT / "tarn/stage-b-vmless"
SOURCE = ROOT / "tarn/stage-b-rvm/contracts"
PROOFS = ROOT / "crates/stage-b-core-pcs/fixtures/vmless"
BASE = ROOT / "crates/stage-b-rvm/fixtures"
TMP = ROOT / ".context/tmp"
TARN = TMP / "tarn"
OPENING = PKG / "opening"
PARTS = [(PKG, "StageBVmless"), (OPENING, "VmlessOpening")]
NAMES = ("production", "counter", "case_a")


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
    args = [TARN / "target/release/tarn", command, "-j", "1"]
    if fast:
        args.append("--fast")
    if command == "build":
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


def runtime_manifest():
    """Match the binaries used by Tarn verification to the CREATE2 deployment."""
    pins = {}
    for package, name in PARTS:
        out = package / ".tarn/out"
        contracts = contracts_for(package, name)
        targets = {init: code for init, code in contracts}
        for filename in [name, *(f"sat_{i}" for i in range(len(contracts) - 1))]:
            init = bytes.fromhex((out / f"{filename}.creation.hex").read_text())
            body = bytes.fromhex((out / f"{filename}.hex").read_text())
            code = targets.pop(init)
            if runtime(init, code) != body or len(body) >= 24576:
                raise ValueError(f"{name}/{filename} runtime mismatch or too large")
            pins[f"{name}/{filename}"] = dict(
                size=len(body), address=address_of(init).hex(), keccak256=code.hex(),
                sha256=hashlib.sha256(body).hexdigest(),
            )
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


def setup_registry():
    """Copy the actual registry with local code pins, compiled afresh by Forge."""
    dest = PKG / "contracts/src"
    (dest / "generated").mkdir(parents=True, exist_ok=True)
    for name in ("ProgramChainRegistry", "IProgramChainRegistry", "Poseidon2Goldilocks", "Poseidon2Keys"):
        shutil.copyfile(SOURCE / f"src/{name}.sol", dest / f"{name}.sol")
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
            plan = (out / f"sat_{i}.plan").read_text().splitlines()
            ids = [int(line.split()[1]) for line in plan if line.startswith("FN ")]
            names = dict(zip(ids, sat["functions"], strict=True))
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
    generic = json.loads((SOURCE / "test/fixtures/registry.json").read_text())
    case = json.loads((BASE / "case_a.json").read_text())
    routes = [
        ([generic["adapter"], generic["shrink"]], generic["vk"]),
        ([generic["counterAdapter"], generic["counterShrink"]], generic["counterVk"]),
        (case["programs"], case["vk"]),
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


def foundry(result):
    pins = runtime_manifest()
    contracts = setup_registry()
    subprocess.run(["forge", "test", "-j", "1", "-vv"], cwd=PKG, check=True)
    with osaka() as node:
        measure(node, contracts, result)
    (TMP / result.replace("-gas", "-pins")).write_text(json.dumps(pins, indent=2) + "\n")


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


def profile():
    """Supplement callTracer with local frame costs for the selected builds."""
    exe = TMP / "vmless-profile"
    deps = TARN / "target/release/deps"
    runner = max(deps.glob("libevmrun-*.rlib"), key=lambda path: path.stat().st_mtime)
    subprocess.run([
        "rustc", "--edition=2024", "-C", "codegen-units=1", "-L", f"dependency={deps}",
        "--extern", f"evmrun={runner}", ROOT / "scripts/vmless_profile.rs", "-o", exe,
    ], check=True)
    receipts = json.loads((TMP / "vmless-gas.json").read_text())
    frames = {}
    for package, part in PARTS:
        count = len(contracts_for(package, part)) - 1
        result = subprocess.check_output(
            [exe, package / ".tarn", part, str(count), *NAMES], text=True
        )
        costs = {name: {} for name in NAMES}
        for line in result.splitlines():
            name, frame, gas = line.split()
            costs[name][frame] = int(gas)
        for name, rows in costs.items():
            [actual] = [c["gas"] for c in receipts[name]["calls"] if c["contract"] == part]
            if sum(rows.values()) != actual:
                raise RuntimeError(f"{name}: {part} profile does not reconcile with Anvil")
        frames[part] = costs
        print(part, *NAMES)
        for frame in sorted(costs["production"]):
            print(f"{frame:40}", *(costs[n].get(frame, 0) for n in NAMES))
    (TMP / "vmless-frames.json").write_text(json.dumps(frames, indent=2) + "\n")


if __name__ == "__main__":
    action = sys.argv[1]
    if action in {"foundry", "foundry-fast"}:
        foundry("vmless-gas.json" if action == "foundry" else "vmless-fast-gas.json")
    elif action == "profile":
        profile()
    elif action == "verify":
        pins = json.loads((TMP / "vmless-pins.json").read_text())
        if pins != runtime_manifest():
            raise RuntimeError("current runtimes differ from Foundry deployment")
        for package, _ in PARTS:
            tarn("verify", package)
        if pins != runtime_manifest():
            raise RuntimeError("runtime changed during translation validation")
    elif action in {"check", "fast", "build"}:
        fixtures()
        tarn(action, PKG)
        if action in {"fast", "build"}:
            opening_fixtures()
        tarn(action, OPENING)
    else:
        raise SystemExit("expected check, fast, build, profile, foundry-fast, foundry or verify")
