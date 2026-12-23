"""Deploy both Stage B implementations to a private Osaka Anvil and compare receipts."""

import json
import socket
import subprocess
import time
import urllib.request

from tarn_stage_b import DEST, KEY, OUTPUT, PROXY, ROOT, bundle, keccak, runtime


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

    def transact(self, data, to=None):
        tx = {"from": self.sender, "gas": hex(2**24), "data": "0x" + data.hex()}
        if to is not None:
            tx["to"] = "0x" + to[-20:].hex()
            if to != PROXY and self.rpc("eth_call", tx, "latest") != "0x" + word(1).hex():
                raise RuntimeError("verifier did not return true")
        txid = self.rpc("eth_sendTransaction", tx)
        for _ in range(100):
            receipt = self.rpc("eth_getTransactionReceipt", txid)
            if receipt:
                if int(receipt["status"], 16) != 1:
                    raise RuntimeError(f"transaction failed {txid}")
                return receipt["contractAddress"], int(receipt["gasUsed"], 16)
            time.sleep(0.05)
        raise RuntimeError(f"missing receipt {txid}")

    def execution(self, data, to):
        """Execution gas of a call: the traced total less its intrinsic cost."""
        tx = {"from": self.sender, "to": "0x" + to[-20:].hex(), "gas": hex(2**24), "data": "0x" + data.hex()}
        trace = self.rpc("debug_traceCall", tx, "latest", {"tracer": "callTracer"})
        return int(trace["gasUsed"], 16) - 21000 - 16 * len(data) + 12 * data.count(0)

    def deploy(self, name, args=b""):
        artifact = ROOT / f"contracts/out/{name}.sol/{name}.json"
        init = bytes.fromhex(json.loads(artifact.read_text())["bytecode"]["object"][2:])
        address, gas = self.transact(init + args)
        size = (len(self.rpc("eth_getCode", address, "latest")) - 2) // 2
        if not 0 < size <= 24576:
            raise RuntimeError(f"invalid runtime size for {name}")
        print(f"{name} {size:,} bytes, {gas:,} deployment gas")
        return word(int(address, 16)), gas


    def deploy_bundle(self):
        """Install the Tarn contracts through the CREATE2 deployer, Main last."""
        total = 0
        contracts = bundle((DEST / "StageBCoreDeploy.sol").read_text())
        for i, (init, code) in enumerate(contracts):
            _, gas = self.transact(bytes(32) + init, PROXY)
            address = keccak(b"\xff" + PROXY + bytes(32) + keccak(init))[12:]
            deployed = bytes.fromhex(self.rpc("eth_getCode", "0x" + address.hex(), "latest")[2:])
            if deployed != runtime(init, code):
                raise RuntimeError("deployed code differs from the verified runtime")
            name = "StageBCore" if i == len(contracts) - 1 else f"StageBCore satellite {i}"
            print(f"{name} {len(deployed):,} bytes, {gas:,} deployment gas")
            total += gas
        return word(int(address.hex(), 16)), total


def compare(evm):
    core, core_cost = evm.deploy_bundle()
    air, air_cost = evm.deploy("StageBAir")
    claims, claims_cost = evm.deploy("StageBClaims")
    pcs, pcs_cost = evm.deploy("StageBWhirVerifier")
    shared = air_cost + claims_cost + pcs_cost
    for mode, name in enumerate(("nonzk.bin", "zk.bin")):
        proof = (ROOT / "crates/wrapper-core/tests/stage_b_vectors" / name).read_bytes()
        reference, ref_cost = evm.deploy("StageBWrapperVerifier", word(mode) + air + claims + pcs)
        facade, gas = evm.deploy("StageBTarnWrapperVerifier", word(mode) + core)
        print(f"{name} Solidity standalone {shared + ref_cost:,}, "
              f"Tarn standalone {gas + core_cost:,} deployment gas")
        data = bytes.fromhex("dbce17ff") + word(0) + KEY + OUTPUT + word(128) + word(len(proof))
        data += proof + bytes(-len(proof) % 32)
        pectra = 21000 + 10 * (4 * len(data) - 3 * data.count(0))
        glamsterdam = 21000 + 64 * len(data)
        print(f"{name} Pectra {pectra:,}, Glamsterdam {glamsterdam:,}")
        for label, to in [("Solidity", reference), ("Tarn", facade)]:
            _, gas = evm.transact(data, to)
            execution = evm.execution(data, to)
            print(f"{name} {label} {len(data):,} calldata bytes, {gas:,} receipt gas, {execution:,} execution gas, "
                  f"{gas / pectra:.3f}x Pectra, {gas / glamsterdam:.3f}x Glamsterdam")


if __name__ == "__main__":
    with socket.socket() as sock:
        sock.bind(("127.0.0.1", 0))
        port = sock.getsockname()[1]
    with subprocess.Popen([
        "anvil", "--silent", "--host", "127.0.0.1", "--port", str(port),
        "--hardfork", "osaka", "--enable-tx-gas-limit",
    ]) as node:
        try:
            compare(Anvil(port))
        finally:
            node.terminate()
