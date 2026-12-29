"""Time a cache-free proof chain or a verified leanVM segment under rss_guard.py."""

import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import threading
import time

from rss_guard import tree_rss


VERIFIED = re.compile(r"[.](bridge[.]n22|n[0-9]+|bin) verified (\d+) bytes in ([\d.]+)(s|ms|µs|ns)$")
WORKERS = re.compile(r"prover workers (\d+)$")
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


def measure(command, out, profiling, limit, expected):
    start = time.monotonic()
    samples = []
    stages = {}
    effective = None  # Saved pre-pool binaries do not report a worker count.
    usage = {}
    stop = threading.Event()
    with subprocess.Popen(command, stdout=subprocess.PIPE, text=True) as child:
        timer = threading.Thread(target=sample, args=(child, start, stop, samples, limit), daemon=True)
        timer.start()
        if profiling:
            threading.Thread(target=profile, args=(child.pid, start, stop, out), daemon=True).start()
        print("pid", child.pid, flush=True)
        for line in child.stdout:
            now = time.monotonic() - start
            print(f"{now:.3f} {line}", end="", flush=True)
            if workers := WORKERS.search(line):
                effective = int(workers[1])
            hit = VERIFIED.search(line)
            if hit:
                key = "n17" if hit[1] == "bin" else hit[1]
                if key in stages:
                    raise SystemExit(f"duplicate stage {key}")
                seconds = float(hit[3]) * SECONDS[hit[4]]
                peak = max((v for t, v in samples if now - seconds <= t <= now), default=0)
                stages[key] = dict(seconds=seconds, bytes=int(hit[2]), peak_bytes=peak)
                print(f"{key} peak sampled {peak / 2**30:.3f} GiB", flush=True)
        stop.set()
        timer.join()
        if hasattr(os, "wait4") and child.returncode is None:
            _, status, stats = os.wait4(child.pid, 0)
            child.returncode = os.waitstatus_to_exitcode(status)
            usage["cpu_seconds"] = stats.ru_utime + stats.ru_stime
            if sys.platform in ("darwin", "linux"):
                usage["maxrss_bytes"] = stats.ru_maxrss * (1 if sys.platform == "darwin" else 1024)
        if child.wait():
            raise SystemExit(child.returncode)
    if stages.keys() != expected or not all(s["peak_bytes"] for s in stages.values()):
        raise SystemExit("incomplete chain measurements")
    requested = os.environ.get("STARKRYOSHKA_PROVER_THREADS")
    rayon = os.environ.get("RAYON_NUM_THREADS")
    return dict(
        stages=stages,
        total_seconds=time.monotonic() - start,
        peak_bytes=max(v for _, v in samples),
        requested_workers=rayon if requested is None else requested,
        rayon_num_threads=rayon,
        effective_workers=effective,
        binary=str(command[0]),
        **usage,
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("example", choices=["sp1", "zisk", "leanvm", "leanvm-n25", "leanvm-recursion"])
    parser.add_argument("output", type=Path)
    parser.add_argument("--bin-dir", type=Path, default=Path("target/release/examples"))
    parser.add_argument("--test-binary", type=Path, help="release test harness for the leanVM prefix")
    parser.add_argument("--reference", type=Path, help="compare generated files against this directory")
    parser.add_argument("--profile", action="store_true")
    parser.add_argument("--shared-fixed", action="store_true", help="reuse SP1 registration in n26")
    parser.add_argument("--stop-gib", type=float, default=3.0, help="additional prover RSS cutoff")
    args = parser.parse_args()
    if args.shared_fixed and args.example != "sp1":
        parser.error("--shared-fixed applies only to sp1")
    out = args.output
    name = args.example.split("-")[0]
    if args.example.startswith("leanvm-"):
        if not args.test_binary or not args.test_binary.is_file():
            parser.error("provide the release test executable with --test-binary")
        if args.example == "leanvm-n25":
            test = "leanvm::tests::production_n25"
            os.environ["TRACK2_OUTPUT"] = str(out.resolve())
            expected = {"n25"}
            suffixes = ("key", "n25")
        else:
            if args.reference:
                parser.error("the recursion test checks its own frozen references")
            test = "tests::track2::vmless_leanvm_recursion"
            expected = {"n22", "n20"}
            suffixes = ()
        command = [args.test_binary, "--ignored", "--exact", test, "--nocapture", "--test-threads=1"]
    elif args.example == "leanvm":
        command = [args.bin_dir / "vmless", "leanvm", out]
        expected = {"n19", "n17"}
        suffixes = ("bin",)
    else:
        command = [args.bin_dir / args.example, out]
        if args.shared_fixed:
            command.append("--shared-fixed")
        inner = "n26" if args.example == "sp1" else "n22"
        bridge = "n22" if args.example == "sp1" else "bridge.n22"
        expected = {inner, bridge, "n20", "n19", "n17"}
        suffixes = (inner, bridge, "n20", "n19", "bin", "json")
    # The examples replay instead of generating if any proof is present.
    out.mkdir(parents=True, exist_ok=False)
    report = measure(command, out, args.profile, args.stop_gib, expected)
    if args.example == "sp1":
        report["shared_fixed"] = args.shared_fixed
    if args.reference:
        for suffix in suffixes:
            filename = f"{name}.{suffix}"
            if (out / filename).read_bytes() != (args.reference / filename).read_bytes():
                raise SystemExit(f"reference mismatch for {filename}")
        print("All requested files match the reference byte for byte.")
    (out / "timing.json").write_text(json.dumps(report, indent=2) + "\n")
    print(report, flush=True)


if __name__ == "__main__":
    main()
