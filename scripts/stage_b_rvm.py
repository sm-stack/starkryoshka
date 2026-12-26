"""Checks and builds of `tarn/stage-b-rvm`.

Cheap, run by `make ci` (`make stage-b-rvm-check`):

    python3 scripts/stage_b_rvm.py lean    # kernel-check the Stage B RVM soundness
    python3 scripts/stage_b_rvm.py forge   # generated constants, fmt and the Foundry suite

Expensive, run by hand or `make stage-b-rvm-tarn` (never by `make ci`):

    python3 scripts/stage_b_rvm.py tarn    # print the pinned tarn CLI, bootstrapping it if needed
    python3 scripts/stage_b_rvm.py check   # `tarn check`: elaborate the verifier, no bytecode
    python3 scripts/stage_b_rvm.py build   # `tarn build` + `tarn audit` + `tarn export --sol`

The tarn CLI must be built from the pinned revision `TARN_REV`, which
`tarn/stage-b-rvm/Tarn.toml` and `soundness/lake-manifest.json` must both
name. The CLI is looked up first at `$TARN_BIN`, then at the local bootstrap
build (whose stamp file records the revision it was built from), then on
PATH. A tarn binary cannot report its revision, so one from `$TARN_BIN` or
PATH is used only if `TARN_BIN_REV=<TARN_REV>` is set by whoever built it.
Failing all three, the CLI is built from the Tarn source that Lake already
fetched for the frozen package (checked to be at `TARN_REV`), with
`CARGO_BUILD_JOBS=4`.

Before the first `tarn` call, the Lean library of the project
(`tarn/stage-b-rvm/.tarn/.lake/packages/tarn`) is seeded from the same
checkout at `TARN_REV`. Its origin is the pinned URL, so Lake accepts the
checkout, and its prebuilt oleans are cloned, so it is not rebuilt.

`lean` builds the soundness package (incrementally: the frozen Stage B
modules it imports are replayed, not rebuilt) and requires every theorem
below to depend on exactly `propext`, `Classical.choice` and `Quot.sound`,
and the sources to contain no `sorry`, `admit`, `native_decide` or `axiom`.
"""

import json
import os
import pathlib
import re
import shutil
import subprocess
import sys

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


def forge():
    subprocess.run([sys.executable, str(ROOT / "scripts/gen_poseidon2_sol.py"), "--check"], check=True)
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
    env = dict(os.environ, CARGO_TARGET_DIR=str(TARN_TARGET), CARGO_BUILD_JOBS="4")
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
        env.setdefault(key, "2")
    print(f"$ tarn {' '.join(args)}", flush=True)
    subprocess.run([binary, *args], cwd=PKG, env=env, check=True)


def tarn():
    print(tarn_bin())


def check():
    run_tarn("check")


def build():
    run_tarn("build")
    run_tarn("audit")
    run_tarn("export", "--sol")


if __name__ == "__main__":
    commands = {"lean": lean, "forge": forge, "tarn": tarn, "check": check, "build": build}
    if len(sys.argv) != 2 or sys.argv[1] not in commands:
        sys.exit(f"usage: {sys.argv[0]} {{{'|'.join(commands)}}}")
    commands[sys.argv[1]]()
