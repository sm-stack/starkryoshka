"""Production qualification (`make qualify`): the ignored production Stage B
proof and the three pipelines, one test per process under the RSS guard.

Each invocation must report exactly one passed test, so a renamed test or a
filter that matches nothing fails instead of passing vacuously.
"""

import os
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
TESTS = [
    "tests::production",
    "tests::pipeline_from_the_shrink_proof",
    "tests::pipeline_from_a_dedicated_air",
    "tests::track2::production_case_a",
]
CARGO = ["cargo", "test", "--release", "-p", "starkryoshka-stage-b-rvm", "--features", "prover", "--lib"]


def main():
    env = dict(os.environ)
    # Qualification must always compare the Case A fixtures, never export.
    env.pop("TRACK2_OUTPUT", None)
    env.setdefault("LIMIT_GB", os.environ.get("QUALIFY_GB", "8"))
    env.setdefault("CARGO_BUILD_JOBS", "2")
    env.setdefault("RAYON_NUM_THREADS", "4")
    subprocess.run([*CARGO, "--no-run"], cwd=ROOT, env=env, check=True)
    for test in TESTS:
        cmd = [sys.executable, str(ROOT / "scripts/rss_guard.py"), *CARGO, "--",
               "--ignored", "--exact", "--test-threads=1", test]
        run = subprocess.run(cmd, cwd=ROOT, env=env, capture_output=True, text=True)
        sys.stdout.write(run.stdout)
        sys.stderr.write(run.stderr)
        if run.returncode != 0:
            sys.exit(f"qualify: {test} failed ({run.returncode})")
        results = re.findall(r"test result: ok\. (\d+) passed; 0 failed", run.stdout)
        if results != ["1"]:
            sys.exit(f"qualify: {test} ran {results or 'no'} tests, want exactly 1")
    print(f"qualify: {len(TESTS)} tests passed")


if __name__ == "__main__":
    main()
