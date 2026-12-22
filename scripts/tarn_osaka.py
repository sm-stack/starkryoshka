"""Deploy both Stage B implementations to a private Osaka Anvil and compare receipts."""

import json
import socket
import subprocess
import time
import urllib.request

from tarn_stage_b import KEY, OUTPUT, ROOT, page_runtimes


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
            if self.rpc("eth_call", tx, "latest") != "0x" + word(1).hex():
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

    def deploy(self, name, args=b""):
        artifact = ROOT / f"contracts/out/{name}.sol/{name}.json"
        init = bytes.fromhex(json.loads(artifact.read_text())["bytecode"]["object"][2:])
        address, gas = self.transact(init + args)
        size = (len(self.rpc("eth_getCode", address, "latest")) - 2) // 2
        if not 0 < size <= 24576:
            raise RuntimeError(f"invalid runtime size for {name}")
        print(f"{name} {size:,} bytes, {gas:,} deployment gas")
        return word(int(address, 16)), gas


def compare(evm):
    core, core_cost = evm.deploy("StageBCore")
    gkr, gkr_cost = evm.deploy("GkrVerifier")
    for mode, name in enumerate(("nonzk.bin", "zk.bin")):
        program = (ROOT / "contracts/src/generated" / name).read_bytes()
        proof = (ROOT / "crates/wrapper-core/tests/stage_b_vectors" / name).read_bytes()
        pages = []
        page_cost = 0
        for page in page_runtimes(program):
            # FrontierData prepends one STOP byte to its constructor payload.
            raw = page[1:]
            addr, gas = evm.deploy("FrontierData", word(32) + word(len(raw)) + raw + b"\0")
            pages.append(addr)
            page_cost += gas
        tail = word(len(pages)) + b"".join(pages)
        projection, map_cost = evm.deploy("StageBProjection", word(mode) + word(64) + tail)
        pcs, pcs_cost = evm.deploy("StageBWhirVerifier", projection)
        reference, ref_cost = evm.deploy("StageBWrapperVerifier", word(mode) + gkr + pcs)
        facade, gas = evm.deploy("StageBTarnWrapperVerifier", word(mode) + core + word(96) + tail)
        solidity = page_cost + map_cost + pcs_cost + ref_cost + gkr_cost
        print(f"{name} pages {page_cost:,}, Solidity standalone {solidity:,}, "
              f"Tarn standalone {page_cost + gas + core_cost:,} deployment gas")
        data = bytes.fromhex("dbce17ff") + word(0) + KEY + OUTPUT + word(128) + word(len(proof))
        data += proof + bytes(-len(proof) % 32)
        pectra = 21000 + 10 * (4 * len(data) - 3 * data.count(0))
        glamsterdam = 21000 + 64 * len(data)
        print(f"{name} Pectra {pectra:,}, Glamsterdam {glamsterdam:,}")
        for label, to in [("Solidity", reference), ("Tarn", facade)]:
            _, gas = evm.transact(data, to)
            print(f"{name} {label} {len(data):,} calldata bytes, {gas:,} receipt gas, "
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
