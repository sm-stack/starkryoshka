"""Time one cache-free, verified proof chain under rss_guard.py."""

import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import threading
import time

from rss_guard import tree_rss


VERIFIED = re.compile(r"[.](n[0-9]+|bin) verified (\d+) bytes in ([\d.]+)(s|ms|µs|ns)$")
SECONDS = {"s": 1, "ms": 1e-3, "µs": 1e-6, "ns": 1e-9}


def sample(child, start, stop, samples, limit):
    while not stop.is_set():
        rss = tree_rss(child.pid)
        if rss is not None:
            samples.append((time.monotonic() - start, rss))
            if rss >= limit * 2**30:
                print(f"Stopping prover at sampled RSS {rss / 2**30:.3f} GiB", flush=True)
                child.kill()
                return
        stop.wait(0.5)


def profile(pid, start, stop, out):
    """Optional macOS call-stack samples, kept separate from the RSS measurements."""
    for t in (130, 430, 970, 1450, 1850, 2050, 2200):
        if stop.wait(max(0, start + t - time.monotonic())):
            return
        subprocess.run(
            ["sample", str(pid), "3", "10", "-file", out / f"sample-{t}.txt"], check=False
        )


def measure(command, out, profiling, limit):
    start = time.monotonic()
    samples = []
    stages = {}
    stop = threading.Event()
    with subprocess.Popen([command, out], stdout=subprocess.PIPE, text=True) as child:
        timer = threading.Thread(target=sample, args=(child, start, stop, samples, limit), daemon=True)
        timer.start()
        if profiling:
            threading.Thread(target=profile, args=(child.pid, start, stop, out), daemon=True).start()
        print("pid", child.pid, flush=True)
        for line in child.stdout:
            now = time.monotonic() - start
            print(f"{now:.3f} {line}", end="", flush=True)
            hit = VERIFIED.search(line)
            if hit:
                key = "n17" if hit[1] == "bin" else hit[1]
                seconds = float(hit[3]) * SECONDS[hit[4]]
                peak = max((v for t, v in samples if now - seconds <= t <= now), default=0)
                stages[key] = dict(seconds=seconds, bytes=int(hit[2]), peak_bytes=peak)
                print(f"{key} peak sampled {peak / 2**30:.3f} GiB", flush=True)
        stop.set()
        timer.join()
        if child.wait():
            raise SystemExit(child.returncode)
    if len(stages) != 5 or not all(s["peak_bytes"] for s in stages.values()):
        raise SystemExit("incomplete chain measurements")
    return dict(
        stages=stages,
        total_seconds=time.monotonic() - start,
        peak_bytes=max(v for _, v in samples),
        requested_workers=os.environ.get("STARKRYOSHKA_PROVER_THREADS"),
        binary=str(command),
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("example", choices=["sp1", "zisk"])
    parser.add_argument("output", type=Path)
    parser.add_argument("--bin-dir", type=Path, default=Path("target/release/examples"))
    parser.add_argument("--reference", type=Path, help="compare all proofs and registration bytes")
    parser.add_argument("--profile", action="store_true")
    parser.add_argument("--stop-gib", type=float, default=3.0, help="additional prover RSS cutoff")
    args = parser.parse_args()
    out = args.output
    # The examples replay instead of generating if any proof is present.
    out.mkdir(parents=True, exist_ok=False)
    report = measure(args.bin_dir / args.example, out, args.profile, args.stop_gib)
    (out / "timing.json").write_text(json.dumps(report, indent=2) + "\n")
    if args.reference:
        inner = "n26" if args.example == "sp1" else "n22"
        for suffix in (inner, "n24", "n20", "n19", "bin", "json"):
            name = f"{args.example}.{suffix}"
            if (out / name).read_bytes() != (args.reference / name).read_bytes():
                raise SystemExit(f"reference mismatch for {name}")
        print("All five proofs and registration match the reference byte for byte.")
    print(report, flush=True)


if __name__ == "__main__":
    main()
