"""Checks of `tarn/stage-b-rvm` for `make ci`.

    python3 scripts/stage_b_rvm.py lean   # kernel-check the Stage B RVM soundness
    python3 scripts/stage_b_rvm.py forge  # generated constants, fmt and the Foundry suite

`lean` builds the soundness package (incrementally: the frozen Stage B
modules it imports are replayed, not rebuilt) and requires every theorem
below to depend on exactly `propext`, `Classical.choice` and `Quot.sound`,
and the sources to contain no `sorry`, `admit`, `native_decide` or `axiom`.
"""

import os
import pathlib
import re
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
FORBIDDEN = re.compile(r"\b(sorry|admit|native_decide)\b|^\s*axiom\s", re.M)


def lean_sources():
    yield PKG / "src/RvmParams.lean"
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


if __name__ == "__main__":
    commands = {"lean": lean, "forge": forge}
    if len(sys.argv) != 2 or sys.argv[1] not in commands:
        sys.exit(f"usage: {sys.argv[0]} {{{'|'.join(commands)}}}")
    commands[sys.argv[1]]()
