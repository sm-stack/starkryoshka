"""Run a command; kill its process group if the sampled RSS of its tree exceeds LIMIT_GB.

Usage: LIMIT_GB=3.5 python3 scripts/rss_guard.py <command...>

The tree's resident set is sampled once a second with `ps`, so the reported
peak is the largest sample, not an exact maximum: a spike shorter than the
interval can be missed. Exits with the command's status, or 99 if the guard
killed it. A failed or unparsable `ps` sample is skipped, not fatal.
"""

import os
import signal
import subprocess
import sys
import time

INTERVAL = 1.0


def tree_rss(root):
    """Total RSS in bytes of `root` and its descendants, or None if `ps` failed."""
    try:
        out = subprocess.run(
            ["ps", "-axo", "pid=,ppid=,rss="], capture_output=True, text=True, timeout=10, check=True
        ).stdout
    except (OSError, subprocess.SubprocessError):
        return None
    kids, rss = {}, {}
    for line in out.splitlines():
        fields = line.split()
        if len(fields) != 3:
            continue
        try:
            pid, ppid, kb = map(int, fields)
        except ValueError:
            continue
        kids.setdefault(ppid, []).append(pid)
        rss[pid] = kb * 1024
    total, stack, seen = 0, [root], set()
    while stack:
        pid = stack.pop()
        if pid in seen:
            continue
        seen.add(pid)
        total += rss.get(pid, 0)
        stack += kids.get(pid, [])
    return total


def main(argv):
    if not argv:
        sys.exit("usage: LIMIT_GB=3.5 rss_guard.py <command...>")
    limit = float(os.environ.get("LIMIT_GB", "8")) * 2**30
    child = subprocess.Popen(argv, start_new_session=True)
    peak = 0
    while child.poll() is None:
        rss = tree_rss(child.pid)
        if rss is not None:
            peak = max(peak, rss)
            if rss > limit:
                try:
                    os.killpg(child.pid, signal.SIGKILL)
                except ProcessLookupError:
                    pass  # it exited between the sample and the kill
                child.wait()
                print(f"GUARD: killed at sampled RSS {rss / 2**30:.2f} GB", file=sys.stderr)
                return 99
        try:
            child.wait(timeout=INTERVAL)
        except subprocess.TimeoutExpired:
            pass
    print(f"GUARD: peak sampled tree RSS {peak / 2**30:.2f} GB, exit {child.returncode}", file=sys.stderr)
    return child.returncode


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
