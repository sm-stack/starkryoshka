"""Exercise registered zkVM chains on one cold Osaka deployment in a scratch directory."""

from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

import vmless as vm
from vmless import keccak, tx, word


def stage(root):
    """Keep Forge's generated sources, cache and out entirely outside the frozen packages."""
    if sha256(vm.MANIFEST.read_bytes()).hexdigest() != (
        "4914fb2587fa928c0be8d35c2de753f9d3ba3d62d33cbf922fd79002609f3b69"
    ):
        raise ValueError("unexpected Stage B manifest")
    vm.checked_inputs()
    pkg = root / "tarn/stage-b-vmless"
    for package, _ in vm.PARTS:
        target = root / package.relative_to(vm.ROOT)
        shutil.copytree(package / "src", target / "src")
        shutil.copyfile(package / "Tarn.toml", target / "Tarn.toml")
        if (package / ".tarn/out").exists():
            shutil.copytree(package / ".tarn/out", target / ".tarn/out")
    shutil.copytree(vm.PKG / "contracts/test", pkg / "contracts/test")
    for rel in ("contracts/Dispatch.sol", "foundry.toml"):
        shutil.copyfile(vm.PKG / rel, pkg / rel)
    for source, files in (
        (vm.BASE, ["registry.json", "leanvm.json", *(f"{name}.statement" for name in vm.NAMES)]),
        (vm.PROOFS, [f"{name}.bin" for name in vm.NAMES]),
    ):
        target = root / source.relative_to(vm.ROOT)
        target.mkdir(parents=True, exist_ok=True)
        for name in files:
            shutil.copyfile(source / name, target / name)
    vm.PKG = pkg
    vm.OPENING = pkg / "opening"
    vm.PARTS = [(pkg, "StageBVmless"), (vm.OPENING, "VmlessOpening")]
    if not all((p / ".tarn/out/bundle.json").exists() for p, _ in vm.PARTS):
        vm.restore(Path(os.environ.get("TARN_OSAKA_ARCHIVE", vm.TMP / "stage-b-vmless-osaka.zip")))
    contracts = vm.checked_deployment()
    subprocess.run(["forge", "test", "-j", "1", "-vv"], cwd=pkg, check=True)
    return contracts


ADD = keccak(b"addChain(uint8,bytes32[])")[:4]
REGISTER = keccak(b"register(uint8,uint32,bytes32)")[:4]
VERIFY = keccak(b"verifyFor(uint8,uint32,bytes32,bytes32,bytes)")[:4]
INVALID = "0x" + keccak(b"InvalidProof()")[:4].hex()


def flip(data, i=-1):
    changed = bytearray(data)
    changed[i] ^= 1
    return bytes(changed)


def call(header, digest, proof):
    return VERIFY + header + digest + word(160) + word(len(proof)) + proof + bytes(-len(proof) % 32)


def reject(node, registry, data):
    request = {"from": node.sender, "to": registry, "gas": hex(2**24), "data": "0x" + data.hex()}
    try:
        node.rpc("eth_call", request, "latest")
    except RuntimeError as error:
        if error.args[0].get("data") == INVALID:
            return
        raise
    raise RuntimeError("invalid proof accepted")


def install(node, contracts):
    vm.install(node, contracts)
    dispatch = vm.artifact("Dispatch")
    core, _ = tx(node, bytes.fromhex(dispatch["bytecode"]["object"][2:]))
    code = bytes.fromhex(node.rpc("eth_getCode", core, "latest")[2:])
    if code != bytes.fromhex(dispatch["deployedBytecode"]["object"][2:]):
        raise ValueError("dispatcher runtime mismatch")
    init = bytes.fromhex(vm.artifact("ProgramChainRegistry")["bytecode"]["object"][2:])
    registry, _ = tx(node, init + word(int(node.sender, 16)) + word(int(core, 16)) + keccak(code))
    return registry


def route(vm_id, path, proof):
    info = json.loads(path.read_text())
    programs = b"".join(bytes.fromhex(p[2:]) for p in info["programs"])
    key, digest, v = (bytes.fromhex(info[k][2:]) for k in ("vk", "pvh", "v"))
    if len(programs) != 96 or not 0 < len(proof) <= 39_424:
        raise ValueError("invalid chain or wire size")
    return vm_id, programs, key, digest, v, proof


def receipt(node, registry, header, digest, proof):
    data = call(header, digest, proof)
    _, gas = tx(node, data, registry, word(1))
    if gas >= 4_600_000:
        raise ValueError(f"cold receipt too expensive: {gas}")
    tokens = 4 * len(data) - 3 * data.count(0)
    intrinsic = 21000 + 4 * tokens
    return dict(registry=registry, proof=len(proof), calldata=len(data),
                intrinsic=intrinsic, execution=gas-intrinsic, receipt=gas)


def generic_routes(node, registry, receipts):
    """Append both depth-two chains to the deployment with leanVM at ID 3, index zero."""
    info = json.loads((vm.BASE / "registry.json").read_text())
    for i, (name, adapter, shrink, vk) in enumerate((
        ("production", "adapter", "shrink", "vk"),
        ("counter", "counterAdapter", "counterShrink", "counterVk"),
    ), 1):
        statement = (vm.BASE / f"{name}.statement").read_bytes()
        proof = (vm.PROOFS / f"{name}.bin").read_bytes()
        if len(statement) != 65 or statement[0] != 3 or not 0 < len(proof) <= 39_424:
            raise ValueError("invalid generic route")
        programs = b"".join(bytes.fromhex(info[k][2:]) for k in (adapter, shrink))
        tx(node, ADD + word(3) + word(64) + word(2) + programs, registry, word(i))
        header = word(3) + word(i) + bytes.fromhex(info[vk][2:])
        tx(node, REGISTER + header, registry, statement[1:33])
        receipts[name] = receipt(node, registry, header, statement[33:], proof)
        print(name, receipts[name], flush=True)


def measure(node, contracts, routes):
    registry = install(node, contracts)
    headers = {}
    receipts = {}
    for name, (vm_id, programs, key, _, v, _) in routes.items():
        # Preserve the existing deployment order within ID 3.
        if name == "leanpcs":
            generic_routes(node, registry, receipts)
        index = {"leanpcs": 3, "gkr-keccak": 4}.get(name, 0)
        tx(node, ADD + word(vm_id) + word(64) + word(3) + programs, registry, word(index))
        header = word(vm_id) + word(index) + key
        tx(node, REGISTER + header, registry, v)
        headers[name] = header
    for name, (_, _, _, digest, _, proof) in routes.items():
        header = headers[name]
        receipts[name] = receipt(node, registry, header, digest, proof)
        print(name, receipts[name], flush=True)
        tx(node, REGISTER + flip(header), registry)
        reject(node, registry, call(flip(header), digest, proof))
        reject(node, registry, call(header, flip(digest), proof))
        for i in (0, 5040, len(proof)//2, -1):
            reject(node, registry, call(header, digest, flip(proof, i)))
        for other, foreign in headers.items():
            if other != name:
                reject(node, registry, call(foreign, digest, proof))
    # Hold program key, hash and proof fixed and change only the VM ID.
    # These extra local entries are negative controls, never proof fixtures.
    for vm_id, programs, key, digest, v, proof in routes.values():
        for other in {0, 1, 3} - {vm_id}:
            index = node.rpc("eth_call", {"to": registry, "data": "0x" + (
                keccak(b"chainCount(uint8)")[:4] + word(other)).hex()}, "latest")
            slot = bytes.fromhex(index[2:])
            tx(node, ADD + word(other) + word(64) + word(3) + programs, registry, slot)
            header = word(other) + slot + key
            tx(node, REGISTER + header, registry, v)
            reject(node, registry, call(header, digest, proof))
    print("All registered-key, public hash, proof and cross-ID mutations reverted with InvalidProof")
    (vm.TMP / "track-osaka.json").write_text(json.dumps(receipts, indent=2) + "\n")


if __name__ == "__main__":
    vm.TMP.mkdir(parents=True, exist_ok=True)
    folder = Path(sys.argv[1]) if len(sys.argv) > 1 else vm.ROOT / "crates/zisk-verifier/fixtures"
    sp1 = Path(sys.argv[2]) if len(sys.argv) > 2 else vm.ROOT / "crates/sp1-verifier/fixtures"
    leanvm = Path(sys.argv[3]) if len(sys.argv) > 3 else vm.PROOFS
    cases = {
        "leanvm": route(3, vm.BASE / "leanvm.json", (leanvm / "leanvm.bin").read_bytes()),
        "zisk": route(0, folder / "zisk.json", (folder / "zisk.bin").read_bytes()),
        "sp1": route(1, sp1 / "sp1.json", (sp1 / "sp1.bin").read_bytes()),
        "leanpcs": route(3, vm.BASE / "leanpcs.json", (vm.PROOFS / "leanpcs.bin").read_bytes()),
        "gkr-keccak": route(3, vm.BASE / "gkr_keccak.json", (vm.PROOFS / "gkr_keccak.bin").read_bytes()),
    }
    with TemporaryDirectory(dir=vm.TMP) as work:
        built = stage(Path(work))
        with vm.osaka() as anvil:
            measure(anvil, built, cases)
