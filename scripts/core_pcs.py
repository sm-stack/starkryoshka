"""B1 fixture preparation, isolated Tarn build and Foundry Osaka measurement.

Run each command under global_h.sh. This script never updates frozen bundles.
Use the checkout in .context/tmp/tarn for both the CLI and the Lake library.
"""

import json
import shutil
import socket
import subprocess
import sys
import time
from pathlib import Path

from stage_b_rvm import PROXY, ROOT, TARN_REV, TARN_URL, bundle, keccak, runtime
from tarn_osaka import Anvil, word

PKG = ROOT / "tarn/stage-b-core-pcs"
SOURCE = ROOT / "tarn/stage-b-rvm/contracts"
PROOFS = ROOT / "crates/stage-b-core-pcs/fixtures"
BASE = ROOT / "crates/stage-b-rvm/fixtures"
TMP = ROOT / ".context/tmp"
TARN = TMP / "tarn"
OUT = PKG / ".tarn/out"
NAMES = ("production", "counter", "case_a")


def fixtures():
    out = PKG / ".tarn/fixtures"
    out.mkdir(parents=True, exist_ok=True)
    for name in NAMES:
        path = PROOFS / f"{name}.bin"
        if not path.exists() and name != "production":
            continue
        proof = path.read_bytes()
        statement = (BASE / f"{name}.statement").read_bytes()
        if len(statement) != 65 or len(proof) >= 40000:
            raise ValueError("invalid fixture length")
        data = bytes(31) + statement + proof
        head = bytes.fromhex("8e760afe") + word(32) + word(len(data))
        (out / path.name).write_bytes(head + data + bytes(-len(data) % 32))


def tarn(command):
    """Reuse the pinned checkout to populate the sibling package's Lake dependency."""
    revision = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=TARN, text=True).strip()
    if revision != TARN_REV:
        raise ValueError("wrong Tarn revision")
    library = PKG / ".tarn/.lake/packages/tarn"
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
        fixtures()
        args += ["--opt-jobs", "1"]
    subprocess.run(args, cwd=PKG, check=True)


def setup_registry():
    """Copy the actual registry with local code pins, compiled afresh by Forge."""
    dest = PKG / "contracts/src"
    (dest / "generated").mkdir(parents=True, exist_ok=True)
    for name in ("ProgramChainRegistry", "IProgramChainRegistry", "Poseidon2Goldilocks", "Poseidon2Keys"):
        shutil.copyfile(SOURCE / f"src/{name}.sol", dest / f"{name}.sol")
    filename = "StageBCorePcsDeploy.sol"
    shutil.copyfile(OUT / filename, dest / "generated" / filename)
    shutil.copyfile(OUT / "IStageBCorePcs.sol", dest / "generated/IStageBCorePcs.sol")
    contracts = bundle((OUT / filename).read_text())
    checks = ["core.codehash == STAGE_B_RVM_CORE_HASH"]
    for i, (init, code) in enumerate(contracts):
        body = runtime(init, code)
        print(f"runtime {i}: {len(body)} bytes")
        if i < len(contracts) - 1:
            address = keccak(b"\xff" + PROXY + bytes(32) + keccak(init))[12:]
            checks.append(f"address(uint160(0x00{address.hex()})).codehash == 0x{code.hex()}")
    (dest / "generated/StageBRvmCoreHash.sol").write_text(f"""// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.28;
bytes32 constant STAGE_B_RVM_CORE_HASH = 0x{contracts[-1][1].hex()};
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
    bundle_data = json.loads((OUT / "bundle.json").read_text())
    labels = {
        "0x" + sat["address"].removeprefix("0x").lower(): f"satellite {i}"
        for i, sat in enumerate(bundle_data["satellites"])
    }

    def visit(call, depth):
        address = call["to"].lower()
        label = ("registry", "main")[depth] if depth < 2 else labels.get(address, address)
        yield dict(depth=depth, contract=label, gas=int(call["gasUsed"], 16))
        for child in call.get("calls", ()):
            yield from visit(child, depth + 1)

    yield from visit(trace, 0)


def measure(node, contracts):
    """Deploy one bundle and registry. No setup call shares the measured tx."""
    for init, code in contracts:
        tx(node, bytes(32) + init, "0x" + PROXY.hex())
        address = keccak(b"\xff" + PROXY + bytes(32) + keccak(init))[12:]
        actual = node.rpc("eth_getCode", "0x" + address.hex(), "latest")
        if actual != "0x" + runtime(init, code).hex():
            raise RuntimeError("runtime mismatch")
    artifact = PKG / "contracts/out/ProgramChainRegistry.sol/ProgramChainRegistry.json"
    init = bytes.fromhex(json.loads(artifact.read_text())["bytecode"]["object"][2:])
    registry, _ = tx(node, init + word(int(node.sender, 16)) + address.rjust(32, b"\0") + code)
    runtime_bytes = (len(node.rpc("eth_getCode", registry, "latest")) - 2) // 2
    if not 0 < runtime_bytes <= 24576:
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
        print(name, measurements[name], flush=True)
        measurements[name]["calls"] = calls
    (TMP / "b1-gas.json").write_text(json.dumps(measurements, indent=2) + "\n")


def foundry():
    contracts = setup_registry()
    subprocess.run(["forge", "test", "-j", "1", "-vv"], cwd=PKG, check=True)
    with socket.socket() as sock:
        sock.bind(("127.0.0.1", 0))
        port = sock.getsockname()[1]
    with subprocess.Popen(["anvil", "--silent", "--host", "127.0.0.1", "--port", str(port),
                           "--hardfork", "osaka", "--enable-tx-gas-limit", "--threads", "1"]) as node:
        try:
            measure(Anvil(port), contracts)
        finally:
            node.terminate()


if __name__ == "__main__":
    action = sys.argv[1]
    if action == "foundry":
        foundry()
    elif action in {"check", "fast", "build", "profile", "verify"}:
        tarn(action)
    else:
        raise SystemExit("expected check, fast, build, profile, foundry or verify")
