"""Checks and builds of `tarn/stage-b-rvm`.

Cheap, run by `make ci` (`make stage-b-rvm-check`):

    python3 scripts/stage_b_rvm.py lean    # kernel-check the Stage B RVM soundness
    python3 scripts/stage_b_rvm.py forge   # generated constants, fmt and the Foundry suite

    python3 scripts/stage_b_rvm.py arithmetic  # 258 independent Rust/Lean arithmetic records

Expensive, run by hand or `make stage-b-rvm-tarn` (never by `make ci`):

    python3 scripts/stage_b_rvm.py tarn    # print the pinned tarn CLI, bootstrapping it if needed
    python3 scripts/stage_b_rvm.py check   # `tarn check`: elaborate the verifier, no bytecode
    python3 scripts/stage_b_rvm.py build   # `tarn build`, `verify` and `audit`, then pin
    python3 scripts/stage_b_rvm.py replay  # compare the Lean sources' intermediate values with Rust's
    python3 scripts/stage_b_rvm.py parity  # run the Lean sources on both proofs and all mutations
    python3 scripts/stage_b_rvm.py pin     # copy the bundle of .tarn/out into contracts/src/generated

`pin` copies the deployment library into `contracts/src/generated/` with
`StageBRvmCoreHash.sol` (the code hashes of Main and its satellites) and
`manifest.json` (sizes and hashes), after checking every contract: runtime
at most 24,576 bytes, creation code at most 49,152, no reachable
DELEGATECALL, SELFDESTRUCT or other state-changing opcode, and each
satellite at the CREATE2 address that Main calls and pins at deployment.
`forge` (run by `make ci`) recomputes both files from
the copied library and frozen source inputs and fails on drift.

The tarn CLI must be built from the pinned revision `TARN_REV`, which
`tarn/stage-b-rvm/Tarn.toml` and `soundness/lake-manifest.json` must both
name. The CLI is looked up first at `$TARN_BIN`, then at the local bootstrap
build (whose stamp file records the revision it was built from), then on
PATH. A tarn binary cannot report its revision, so one from `$TARN_BIN` or
PATH is used only if `TARN_BIN_REV=<TARN_REV>` is set by whoever built it.
Failing all three, the CLI is built from the Tarn source that Lake already
fetched for the frozen package (checked to be at `TARN_REV`), with
one job unless `CARGO_BUILD_JOBS` says otherwise.

Before the first `tarn` call, the Lean library of the project
(`tarn/stage-b-rvm/.tarn/.lake/packages/tarn`) is seeded from the same
checkout at `TARN_REV`. Its origin is the pinned URL, so Lake accepts the
checkout, and its prebuilt oleans are cloned, so it is not rebuilt.

`lean` builds the soundness package (incrementally: the frozen Stage B
modules it imports are replayed, not rebuilt) and requires every theorem
below to depend on exactly `propext`, `Classical.choice` and `Quot.sound`,
and the sources to contain no `sorry`, `admit`, `native_decide` or `axiom`.
"""

import hashlib
import json
import os
import pathlib
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parents[1]
PKG = ROOT / "tarn/stage-b-rvm"
SOUNDNESS = PKG / "soundness"
THEOREMS = [
    "BeepRvmSoundness.beep_stage_b_rvm_sound",
    "BeepRvmSoundness.stage_b_rvm_bits",
    "BeepRvmSoundness.stage_b_rvm_sharp",
    "BeepRvmSoundness.beep_stage_b_rvm_128",
]
AXIOMS = "[propext, Classical.choice, Quot.sound]"
TARN_REV = "7dfdba89cf34b5ce9296c695442741264a1a5208"
TARN_SRC = ROOT / "tarn/stage-b/soundness/.lake/packages/tarn"
TARN_TARGET = ROOT / ".context/tmp/tarn-target"
TARN_LOCAL = TARN_TARGET / "release/tarn"
TARN_STAMP = TARN_TARGET / "release/tarn.rev"
TARN_URL = "https://github.com/sm-stack/tarn"
TARN_LIBRARY = PKG / ".tarn/.lake/packages/tarn"
PROOFS = ROOT / "crates/stage-b-rvm/fixtures"
GENERATED = PKG / "contracts/src/generated"
# The deterministic CREATE2 deployer that Tarn bundles are installed through.
PROXY = bytes.fromhex("4e59b44847b379578588920ca78fbf26c0b4956c")
FORBIDDEN = re.compile(r"\b(sorry|admit|native_decide)\b|^\s*axiom\s", re.M)


def lean_sources():
    yield from sorted((PKG / "src").glob("*.lean"))
    yield from sorted(SOUNDNESS.glob("*.lean"))
    yield from sorted((SOUNDNESS / "BeepRvm").glob("*.lean"))


def strip_comments(text):
    text = re.sub(r"/-.*?-/", "", text, flags=re.S)
    return re.sub(r"--.*", "", text)


def lean():
    for path in lean_sources():
        if FORBIDDEN.search(strip_comments(path.read_text())):
            sys.exit(f"{path.relative_to(ROOT)}: forbidden sorry/admit/native_decide/axiom")
    env = dict(os.environ, LEAN_NUM_THREADS=os.environ.get("LEAN_NUM_THREADS", "2"))
    run = subprocess.run(["lake", "build"], cwd=SOUNDNESS, env=env, capture_output=True, text=True)
    out = run.stdout + run.stderr
    if run.returncode != 0:
        sys.stdout.write(out[-20000:])
        sys.exit("lake build failed")
    if "declaration uses 'sorry'" in out:
        sys.exit("a declaration uses sorry")
    for name in THEOREMS:
        found = re.findall(rf"'{re.escape(name)}' depends on axioms: (\[[^\]]*\])", out)
        if found != [AXIOMS]:
            sys.exit(f"{name}: axioms {found or 'not printed'}, want {AXIOMS}")
    print(f"tarn/stage-b-rvm soundness: {len(THEOREMS)} theorems, axioms {AXIOMS}")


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


def reachable(code):
    """The opcodes of a runtime that execution can reach.

    The lookup tables follow the code as data that only CODECOPY reads, so a
    linear sweep would decode them as instructions. This walks from pc 0 and,
    erring towards more, treats every pushed constant that is a JUMPDEST as
    a jump target. Tarn only jumps to pushed constants.
    """
    dests, i = set(), 0
    while i < len(code):
        if code[i] == 0x5B:
            dests.add(i)
        i += 1 + (code[i] - 0x5F if 0x60 <= code[i] <= 0x7F else 0)
    seen, work = set(), [0]
    while work:
        i = work.pop()
        while i < len(code) and i not in seen:
            seen.add(i)
            op, size = code[i], 0
            if 0x60 <= op <= 0x7F:
                size = op - 0x5F
                target = int.from_bytes(code[i + 1:i + 1 + size], "big")
                if target in dests:
                    work.append(target)
            # STOP, JUMP, RETURN, REVERT, INVALID, SELFDESTRUCT end the walk.
            if op in (0x00, 0x56, 0xF3, 0xFD, 0xFE, 0xFF):
                break
            i += 1 + size
    return {code[i] for i in seen}


def source_digest():
    """SHA-256 over framed package-relative paths and raw bytes, including the CLI pin."""
    pinned_revisions()
    digest = hashlib.sha256()
    paths = [PKG / "Tarn.toml", *sorted((PKG / "src").glob("*.lean"))]
    if len(paths) == 1:
        sys.exit("missing stage-b-rvm Lean sources")

    def record(name, data):
        digest.update(name.encode() + b"\0" + len(data).to_bytes(8, "big") + data)

    record("TARN_REV", TARN_REV.encode())
    for path in paths:
        record(path.relative_to(PKG).as_posix(), path.read_bytes())
    return digest.hexdigest()


def manifest(source):
    """The code hash pins and the manifest of a deployment library."""
    *satellites, (main_init, main_hash) = bundle(source)
    entries, checks, addresses = [], ["core.codehash == STAGE_B_RVM_CORE_HASH"], []
    called = runtime(main_init, main_hash) + b"".join(runtime(*s) for s in satellites)
    for role, (init, code) in [("main", (main_init, main_hash))] + [("satellite", s) for s in satellites]:
        body = runtime(init, code)
        # Nothing that runs foreign code in place, changes state or destroys
        # the contract: CREATE, CALL, CALLCODE, DELEGATECALL, CREATE2,
        # SELFDESTRUCT, SSTORE and TSTORE.
        bad = {0xF0, 0xF1, 0xF2, 0xF4, 0xF5, 0xFF, 0x55, 0x5D} & reachable(body)
        if bad:
            sys.exit(f"{role} uses forbidden opcodes {sorted(map(hex, bad))}")
        entry = {"role": role, "runtime": len(body), "creation": len(init), "codehash": "0x" + code.hex()}
        if role == "satellite":
            address = keccak(b"\xff" + PROXY + bytes(32) + keccak(init))[12:]
            if address not in called:
                sys.exit("satellite address is not called by the bundle")
            if b"\x73" + address + b"\x3f\x7f" + code not in main_init:
                sys.exit("Main does not pin the satellite at deployment")
            checksum = subprocess.check_output(["cast", "to-check-sum-address", "0x" + address.hex()],
                                               text=True).strip()
            entry["address"] = checksum
            addresses.append(checksum)
            checks.append(f"{checksum}.codehash == 0x{code.hex()}")
        entries.append(entry)
    condition = " && ".join(checks)
    slots = " ".join(f"all[{i}] = {address};" for i, address in enumerate(addresses))
    pins = subprocess.run(["forge", "fmt", "--raw", "-"], cwd=PKG, check=True, text=True, capture_output=True,
                          input=f"""// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.28;

// Generated by scripts/stage_b_rvm.py from the Tarn deployment library.
bytes32 constant STAGE_B_RVM_CORE_HASH = 0x{main_hash.hex()};

/// @dev Main and each satellite it calls hold the verified bytes. A satellite address commits to
/// its creation code and the runtime has no way to change, so one check at deployment is final.
function stageBRvmCoreReady(address core) view returns (bool) {{
    return {condition};
}}

/// @dev The satellites of the bundle at their CREATE2 addresses.
function stageBRvmSatellites() pure returns (address[] memory all) {{
    all = new address[]({len(addresses)}); {slots}
}}
""").stdout
    metadata = {"coreHash": "0x" + main_hash.hex(), "sourceSha256": source_digest(), "contracts": entries}
    listing = json.dumps(metadata, indent=2) + "\n"
    return pins, listing


def pin():
    """Copy the deployment library of .tarn/out and write its pins and manifest."""
    GENERATED.mkdir(parents=True, exist_ok=True)
    for name in ("IStageBRvmCore.sol", "StageBRvmCoreDeploy.sol"):
        shutil.copyfile(PKG / ".tarn/out" / name, GENERATED / name)
    subprocess.run(["forge", "fmt", "--root", str(PKG), str(GENERATED)], check=True)
    pins, listing = manifest((GENERATED / "StageBRvmCoreDeploy.sol").read_text())
    (GENERATED / "StageBRvmCoreHash.sol").write_text(pins)
    (GENERATED / "manifest.json").write_text(listing)
    print(listing, end="")


def pinned():
    """The pins and manifest must follow from the copied library."""
    pins, listing = manifest((GENERATED / "StageBRvmCoreDeploy.sol").read_text())
    if (GENERATED / "StageBRvmCoreHash.sol").read_text() != pins or (GENERATED / "manifest.json").read_text() != listing:
        sys.exit("stage-b-rvm bundle drift: rerun `python3 scripts/stage_b_rvm.py pin`")


def forge():
    subprocess.run([sys.executable, str(ROOT / "scripts/gen_poseidon2_sol.py"), "--check"], check=True)
    pinned()
    subprocess.run(["forge", "fmt", "--check", "--root", str(PKG)], check=True)
    subprocess.run(["forge", "build", "--root", str(PKG), "--sizes", "--deny", "warnings"], check=True)
    subprocess.run(["forge", "test", "--root", str(PKG)], check=True)


def pinned_revisions():
    """Every pin of Tarn must name TARN_REV."""
    toml = (PKG / "Tarn.toml").read_text()
    url = re.search(r'^tarn_git = "([^"]+)"$', toml, re.M)
    rev = re.search(r'^tarn_rev = "([0-9a-f]{40})"$', toml, re.M)
    if not url or url.group(1) != TARN_URL:
        sys.exit(f"Tarn.toml: tarn_git must be {TARN_URL}")
    manifest = json.loads((SOUNDNESS / "lake-manifest.json").read_text())
    lake = {p["rev"] for p in manifest["packages"] if p.get("name") == "tarn"}
    found = {rev.group(1) if rev else None} | lake
    if found != {TARN_REV}:
        sys.exit(f"Tarn pins disagree: {sorted(map(str, found))}, want {TARN_REV}")


def revision(repo):
    run = subprocess.run(["git", "rev-parse", "HEAD"], cwd=repo, capture_output=True, text=True)
    return run.stdout.strip() if run.returncode == 0 else None


def vouched(candidate):
    if os.environ.get("TARN_BIN_REV") != TARN_REV:
        sys.exit(f"{candidate}: set TARN_BIN_REV={TARN_REV} to vouch for its revision, or unset TARN_BIN "
                 "and remove tarn from PATH to use the local bootstrap build")
    return candidate


def tarn_bin():
    """Path of a tarn CLI built from TARN_REV, bootstrapping it if needed."""
    pinned_revisions()
    if os.environ.get("TARN_BIN"):
        return vouched(os.environ["TARN_BIN"])
    if TARN_LOCAL.exists() and TARN_STAMP.exists() and TARN_STAMP.read_text().strip() == TARN_REV:
        return str(TARN_LOCAL)
    if shutil.which("tarn"):
        return vouched(shutil.which("tarn"))
    if revision(TARN_SRC) != TARN_REV:
        sys.exit(f"{TARN_SRC} is not at {TARN_REV}: run `lake build` in tarn/stage-b-rvm/soundness first")
    env = dict(os.environ, CARGO_TARGET_DIR=str(TARN_TARGET), CARGO_BUILD_JOBS=os.environ.get("CARGO_BUILD_JOBS", "1"))
    subprocess.run(["cargo", "build", "--release", "--locked", "-p", "tarn-lang"], cwd=TARN_SRC, env=env, check=True)
    TARN_STAMP.write_text(TARN_REV + "\n")
    return str(TARN_LOCAL)


def library():
    """Seed the project's Lake checkout of Tarn at TARN_REV from TARN_SRC."""
    if TARN_LIBRARY.exists():
        if revision(TARN_LIBRARY) != TARN_REV:
            sys.exit(f"{TARN_LIBRARY} is not at {TARN_REV}: remove tarn/stage-b-rvm/.tarn and rerun")
        return
    if revision(TARN_SRC) != TARN_REV:
        sys.exit(f"{TARN_SRC} is not at {TARN_REV}: run `lake build` in tarn/stage-b-rvm/soundness first")
    TARN_LIBRARY.parent.mkdir(parents=True, exist_ok=True)
    subprocess.run(["git", "clone", "--quiet", "--no-checkout", str(TARN_SRC), str(TARN_LIBRARY)], check=True)
    subprocess.run(["git", "-C", str(TARN_LIBRARY), "checkout", "--quiet", "--detach", TARN_REV], check=True)
    subprocess.run(["git", "-C", str(TARN_LIBRARY), "remote", "set-url", "origin", TARN_URL], check=True)
    built = TARN_SRC / "formal/.lake"
    if built.is_dir():
        # A copy-on-write clone on APFS; a plain copy elsewhere.
        subprocess.run(["cp", "-Rc", str(built), str(TARN_LIBRARY / "formal/.lake")], check=False)
        if not (TARN_LIBRARY / "formal/.lake").is_dir():
            shutil.copytree(built, TARN_LIBRARY / "formal/.lake", symlinks=True)


def run_tarn(*args):
    binary = tarn_bin()
    library()
    env = dict(os.environ)
    for key in ("LEAN_NUM_THREADS", "CHECK_JOBS", "CARGO_BUILD_JOBS", "RAYON_NUM_THREADS"):
        env.setdefault(key, "1")
    print(f"$ tarn {' '.join(args)}", flush=True)
    subprocess.run([binary, *args], cwd=PKG, env=env, check=True)


def tarn():
    print(tarn_bin())


def calldata():
    """The calls that drive the layout search ([[bench]] in Tarn.toml)."""
    out = PKG / ".tarn/fixtures"
    out.mkdir(parents=True, exist_ok=True)
    selector = keccak(b"verify(bytes)")[:4]
    for name in ("production", "counter"):
        # uint256(zkvm) || vk || public-values hash || proof
        statement, proof = ((PROOFS / f"{name}.{kind}").read_bytes() for kind in ("statement", "bin"))
        data = bytes(31) + statement + proof
        head = (32).to_bytes(32, "big") + len(data).to_bytes(32, "big")
        (out / f"{name}.bin").write_bytes(selector + head + data + bytes(-len(data) % 32))


def check():
    calldata()
    run_tarn("check")


def harness(name, *args, **options):
    """Run a harness of tarn/stage-b-rvm on the verifier's sources, in Lean."""
    env = dict(os.environ, LEAN_NUM_THREADS=os.environ.get("LEAN_NUM_THREADS", "1"))
    lake = ["lake", "--keep-toolchain"]
    subprocess.run([*lake, "build", "Verify"], cwd=PKG / ".tarn", env=env, check=True)
    run = subprocess.run([*lake, "env", "lean", "--run", str(PKG / f"harness/{name}.lean"), *args],
                         cwd=PKG / ".tarn", env=env, text=True, **options)
    if run.returncode and run.stdout:
        sys.stderr.write(run.stdout)
    run.check_returncode()
    return run.stdout


def replay():
    """Every intermediate value that both sides name must agree, on both proofs."""
    with tempfile.TemporaryDirectory() as out:
        subprocess.run(["cargo", "test", "--release", "-p", "starkryoshka-stage-b-rvm", "--features", "prover",
                        "--lib", "intermediates_for_the_lean_port", "--", "--test-threads=1"],
                       cwd=ROOT, env=dict(os.environ, STAGE_B_RVM_G1_OUTPUT=out), check=True)
        for name in ("production", "counter"):
            rust = json.loads((pathlib.Path(out) / f"{name}.json").read_text())
            lean = json.loads(harness("Replay", f"{out}/{name}.calldata", stdout=subprocess.PIPE))
            shared = [key for key in lean if key in rust]
            wrong = [key for key in shared if list(map(str, lean[key])) != list(map(str, rust[key]))]
            if wrong or len(shared) != 28 or len(shared) != len(rust) or lean["run"] != [1]:
                sys.exit(f"{name}: {wrong} differ of {shared}; run = {lean['run']}")
            print(f"{name}: {len(shared)} intermediate values agree, run = 1")


def arithmetic():
    """Compare the six packed arithmetic stages on extreme and seeded random limbs."""
    with tempfile.TemporaryDirectory() as out:
        path = str(pathlib.Path(out) / "arithmetic.bin")
        subprocess.run(["cargo", "test", "--release", "-p", "starkryoshka-stage-b-rvm", "--features", "prover",
                        "--lib", "arithmetic_vectors_for_lean", "--", "--test-threads=1"],
                       cwd=ROOT, env=dict(os.environ, STAGE_B_RVM_ARITHMETIC=path), check=True)
        harness("Arithmetic", path)


def parity():
    """The verifier's sources accept both proofs and refuse every mutation."""
    harness("Parity", str(ROOT))


def build():
    # `tarn build` writes the deployment library of a bundle itself
    # (`tarn export --sol` refuses more than one contract).
    calldata()
    # One layout trial at a time: Tarn's default is one per CPU, up to eight.
    run_tarn("build", "-j", "1", "--opt-jobs", "1")
    run_tarn("verify", "-j", "1")
    run_tarn("audit", "-j", "1")
    pin()


if __name__ == "__main__":
    commands = {"lean": lean, "forge": forge, "tarn": tarn, "check": check, "build": build,
                "replay": replay, "arithmetic": arithmetic, "parity": parity, "pin": pin}
    if len(sys.argv) != 2 or sys.argv[1] not in commands:
        sys.exit(f"usage: {sys.argv[0]} {{{'|'.join(commands)}}}")
    commands[sys.argv[1]]()
