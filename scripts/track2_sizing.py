#!/usr/bin/env python3
"""Run the Rust Case A witness generator and check both measured shapes."""

from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[1]


def measure(package, selector):
    run = subprocess.run(
        ["cargo", "test", "--release", "-p", package, "--all-features", "--lib",
         selector, "--", "--test-threads=1", "--nocapture"],
        cwd=ROOT, check=True, text=True, stdout=subprocess.PIPE,
    )
    print(run.stdout, end="")
    return run.stdout


def main():
    graph = measure("starkryoshka-leanvm-verifier", "witness::")
    if "no_wrap_at_full_fan_in ... ok" not in graph:
        raise SystemExit("missing no-wrap test")
    trace = measure("starkryoshka-rvm", "case_a_materialized")
    for shape in ("false", "true"):
        if f"synthetic {shape}," not in graph or f"materialized synthetic {shape}," not in trace:
            raise SystemExit(f"missing witness run for synthetic={shape}")


if __name__ == "__main__":
    main()
