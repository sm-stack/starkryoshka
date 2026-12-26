"""Run a command; kill its process tree if its total RSS exceeds LIMIT_GB.

Usage: LIMIT_GB=8 python3 scripts/rss_guard.py <command...>
Prints the peak RSS of the tree and exits with the command's status, or 99
if the guard killed it.
"""
import os, signal, subprocess, sys, time
limit = float(os.environ.get("LIMIT_GB", "8")) * 2**30
p = subprocess.Popen(sys.argv[1:], start_new_session=True)
peak = 0
def tree_rss(root):
    out = subprocess.run(["ps", "-axo", "pid=,ppid=,rss="], capture_output=True, text=True).stdout
    kids, rss = {}, {}
    for line in out.split("\n"):
        f = line.split()
        if len(f) == 3:
            pid, ppid, r = map(int, f); kids.setdefault(ppid, []).append(pid); rss[pid] = r * 1024
    total, stack = 0, [root]
    while stack:
        x = stack.pop(); total += rss.get(x, 0); stack += kids.get(x, [])
    return total
while p.poll() is None:
    r = tree_rss(p.pid); peak = max(peak, r)
    if r > limit:
        os.killpg(p.pid, signal.SIGKILL); print(f"GUARD: killed at {r/2**30:.2f} GB", file=sys.stderr); sys.exit(99)
    time.sleep(1)
print(f"GUARD: peak tree RSS {peak/2**30:.2f} GB, exit {p.returncode}", file=sys.stderr)
sys.exit(p.returncode)
