"""Run both command lines on the same arguments, and compare output, errors and exit codes.

usage: cli_check.py RUST BLOOD DIRECTORY, in the directory of the Blood workspace. The directory keeps the changed proofs.
"""

import concurrent.futures
import pathlib
import random
import subprocess
import sys

CORE = pathlib.Path("../core/l1-verifier/fixtures/vmless")
ROUTES = {
    "production": CORE / "production.bin",
    "counter": CORE / "counter.bin",
    "leanvm": CORE / "leanvm.bin",
    "zisk": pathlib.Path("../adapters/zisk-verifier/fixtures/zisk.bin"),
    "sp1": pathlib.Path("../adapters/sp1-verifier/fixtures/sp1.bin"),
    "leanpcs": CORE / "leanpcs.bin",
    "gkr-keccak": CORE / "gkr_keccak.bin",
}


def cases(work):
    """Arguments with the exit code that they must give."""
    work.mkdir(parents=True, exist_ok=True)

    def file(name, data):
        # The last run may have left a file that cannot be opened.
        (work / name).unlink(missing_ok=True)
        (work / name).write_bytes(data)
        return str(work / name)

    yield from ((a, 0) for a in (["--help"], ["-h"], ["verify", "all"]))
    wrong = ["", "verify", "all", "help", "--help all", "verify other", "verify all proof", "verify other proof", "verify sp1 a b"]
    yield from ((a.split(), 1) for a in wrong)
    yield from ((["verify", "sp1", p], 1) for p in ("missing", str(work), "package.blood/proof", "", "/dev/null"))
    denied = pathlib.Path(file("denied", b""))
    denied.chmod(0)
    yield ["verify", "sp1", str(denied)], 1
    rng = random.Random(1)
    for route, path in ROUTES.items():
        proof = path.read_bytes()
        yield ["verify", route], 0
        for target in ROUTES:
            yield ["verify", target, str(path)], int(target != route)
        n = len(proof)
        # Each section of the proof, and random places in the opening.
        places = [0, 32, 32 + 3840, 32 + 5007, 32 + 5008, 5200, 9000, n - 336, n - 1] + [rng.randrange(n) for _ in range(12)]
        for at in places:
            changed = bytearray(proof)
            changed[at] ^= 1 << rng.randrange(8)
            yield ["verify", route, file(f"{route}-{at}", changed)], 1
        for name, data in {
            "empty": b"", "short": proof[:-1], "header": proof[:5039], "long": proof + b"\0" * 32, "cap": proof.ljust(40_000, b"\0"),
            "longer": proof.ljust(90_000, b"\0"), "twice": proof + proof, "noise": rng.randbytes(n),
        }.items():
            yield ["verify", route, file(f"{route}-{name}", data)], 1


def run(program, args):
    done = subprocess.run([program, *args], capture_output=True, timeout=60)
    return done.returncode, done.stdout, done.stderr


def main():
    rust, blood, work = sys.argv[1:]
    todo = list(cases(pathlib.Path(work)))
    with concurrent.futures.ThreadPoolExecutor(4) as pool:
        got = list(pool.map(lambda case: (run(rust, case[0]), run(blood, case[0])), todo))
    for (args, code), (a, b) in zip(todo, got):
        if a != b or a[0] != code:
            sys.exit(f"{args}: expected exit code {code}\nRust  {a}\nBlood {b}")
    refused = sum(code for _, code in todo)
    print(f"command line: {len(todo)} runs are the same, {refused} of them refused")


main()
