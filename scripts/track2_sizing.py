#!/usr/bin/env python3
"""Run the Rust Case A witness generator and check both measured shapes."""

from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[1]


def main():
    run = subprocess.run(
        ["cargo", "test", "--release", "-p", "starkryoshka-leanvm-verifier",
         "--features", "witness,test-vectors", "--lib", "witness::", "--",
         "--test-threads=1", "--nocapture"],
        cwd=ROOT, check=True, text=True, stdout=subprocess.PIPE,
    )
    print(run.stdout, end="")
    if not all(f"synthetic {shape}," in run.stdout for shape in ("false", "true")):
        raise SystemExit("missing a witness run")
    if "no_wrap_at_full_fan_in ... ok" not in run.stdout:
        raise SystemExit("missing no-wrap test")


if __name__ == "__main__":
    main()
