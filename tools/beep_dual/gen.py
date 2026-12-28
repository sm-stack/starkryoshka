#!/usr/bin/env python3
"""Reproducible Dual-LP certificates for the two BEEP Stage B codes.

    gen.py solve {0,1}   float LP per band -> solutions/round{r}.json   (numpy, scipy)
    gen.py emit          solutions -> exact certificates -> Lean modules (stdlib; gmpy2 optional)
    gen.py check         re-derive the certificates and compare with the Lean modules

The two layers are the round-0 and round-1 codes of `tarn/stage-b-vmless/soundness/BeepVmless/Params.lean`
(checked on every run) over the input alphabet of `2^63` words. The agreement `m` of a layer is the
protocol agreement minus the collision allowance `s` (`m + s <= a`, see
`Beep/Domain.lean`). The witness constants `p`, `r`, `N`, `e` satisfy the side
conditions `margin`, `suff` and `keep` of `witness_of_marks`, which the Lean
side re-checks.

Solving uses at most two worker processes.
"""
from __future__ import annotations

import json
import math
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(HERE))

LIST_BITS = 96
COLLISIONS = 8  # s: repeated domain positions tolerated
LAYERS = {
    # round: (n, d, a, p)
    0: (2**22, 4095, 20000, 6),
    1: (2**21, 127, 942, 4),
}
CERTS = ROOT / "tarn/stage-b-vmless/soundness/Beep/Certs"


def check_params():
    """The layers, list size and collision allowance are those of Params.lean."""
    sys.path.insert(0, str(ROOT / "soundcalc"))
    from soundcalc_wrapper.beep import params
    c = params()
    want = {0: (c["domain0"], c["width0"] - 1, c["agree0"]), 1: (c["domain1"], c["width1"] - 1, c["agree1"])}
    got = {r: LAYERS[r][:3] for r in LAYERS}
    if got != want or c["listLog"] != LIST_BITS or c["collisions"] != COLLISIONS or c["domainBits"] != 63:
        raise SystemExit(f"gen.py layers {got} differ from Params.lean {want}")


def layer_constants(r: int):
    n, d, a, p = LAYERS[r]
    m = a - COLLISIONS
    margin = (p / (p + 1)) ** (p + 1) / p + 1 / (d + 1)
    e = math.ceil(margin * 1e6)
    rr = -(-n * (d + 1) // m)
    N = (2**LIST_BITS + 1) * (d + 1) ** (p + 1) // rr ** (p + 1)
    return dict(n=n, d=d, a=a, m=m, p=p, r=rr, N=N, e=e)


def bands():
    pts = [0.0] + [2.0 ** (-12 + 12 * i / 55) for i in range(56)]
    return [(pts[i], pts[i + 1]) for i in range(len(pts) - 1)]


def _job(args):
    from lp import Layer, solve_band
    r, lo, hi, tmax = args if len(args) == 4 else (*args, 2048)
    c = layer_constants(r)
    L = Layer(c["n"], c["d"], c["m"], LIST_BITS, c["p"], tmax=tmax)
    assert L.N == c["N"] and L.e == c["e"]
    v, sol = solve_band(L, lo, hi)
    if sol is None:
        return dict(lo=lo, hi=hi, budget=math.inf)
    return dict(lo=lo, hi=hi, budget=v,
                trials=[[[float(x) for x in tp], float(w)] for tp, w in sol["trials"]],
                coef={k: float(x) for k, x in sol["coef"].items()})


def solve(r: int):
    from multiprocessing import Pool
    c = layer_constants(r)
    todo = [(r, lo, hi) for lo, hi in bands()]
    with Pool(2) as pool:  # RAM cap: never more than two workers
        out = []
        for i, s in enumerate(pool.imap(_job, todo)):
            out.append(s)
            print(f"round {r} band {i:2d} [{s['lo']:.5f},{s['hi']:.5f}] budget {s['budget']:.1f} / {c['m']}",
                  flush=True)
    fix(r, out)


def fix(r: int, out: list):
    """Re-solve tight bands with larger trials, then split (at most 64 bands)."""
    from multiprocessing import Pool
    c = layer_constants(r)
    tight = [i for i, s in enumerate(out) if s["budget"] > 0.97 * c["m"]]
    if tight:
        with Pool(2) as pool:
            redo = pool.map(_job, [(r, out[i]["lo"], out[i]["hi"], 8192) for i in tight])
        for i, s in zip(tight, redo):
            print(f"retry band {i} [{s['lo']:.5f},{s['hi']:.5f}] t<=8192: {out[i]['budget']:.1f} -> {s['budget']:.1f}",
                  flush=True)
            if s["budget"] < out[i]["budget"]:
                out[i] = s
    while len(out) < 64:
        worst = max(range(len(out)), key=lambda i: out[i]["budget"])
        if out[worst]["budget"] <= 0.97 * c["m"]:
            break
        lo, hi = out[worst]["lo"], out[worst]["hi"]
        mid = math.sqrt(lo * hi) if lo > 0 else hi / 2
        halves = [_job((r, lo, mid, 8192)), _job((r, mid, hi, 8192))]
        print(f"split [{lo:.5f},{hi:.5f}] -> {[round(h['budget'], 1) for h in halves]}", flush=True)
        out[worst:worst + 1] = halves
    path = HERE / "solutions" / f"round{r}.json"
    path.parent.mkdir(exist_ok=True)
    path.write_text(json.dumps(dict(constants=c, list_bits=LIST_BITS, bands=out), indent=1) + "\n")
    print(f"worst {max(s['budget'] for s in out):.1f} / {c['m']} -> {path}")


def certify_round(r: int, verbose=False):
    from certify import certify_band
    from exact import Layer, bands_ok
    data = json.loads((HERE / "solutions" / f"round{r}.json").read_text())
    c = data["constants"]
    L = Layer(c["n"], c["d"], c["m"], c["N"], c["e"])
    out = []
    for s in data["bands"]:
        out.append(certify_band(s, L, c["n"], verbose=verbose))
    # lo is floored and hi is ceiled to the grid, so consecutive bands chain
    assert bands_ok(out), "band chain"
    assert all(b.check(L, c["n"]) for b in out)
    return c, L, out


def emit(check_only=False):
    from emit import module
    ok = True
    for r in (0, 1):
        c, L, out = certify_round(r, verbose=not check_only)
        cells = sum(len(b.front) + len(b.rest) for b in out)
        tests = sum(len(b.tests) for b in out)
        worst = max(b.budget_marks(L, c["n"]) for b in out)
        print(f"round {r}: {len(out)} bands, {tests} tests, {cells} cells, worst budget {worst:.2f} / {c['m']}")
        text = module(f"Round{r}", f"the round-{r} code (n = {c['n']}, K = {c['d'] + 1}, "
                      f"agreement {c['m']} = {c['a']} - {COLLISIONS})", L, c["n"], out, c["p"], c["r"])
        path = CERTS / f"Round{r}.lean"
        if check_only:
            same = path.exists() and path.read_text() == text
            print(f"  {path.name}: {'matches' if same else 'DIFFERS'}")
            ok &= same
        else:
            path.parent.mkdir(exist_ok=True)
            path.write_text(text)
            print(f"  wrote {path.relative_to(ROOT)} ({len(text)} bytes)")
    return ok


if __name__ == "__main__":
    check_params()
    cmd = sys.argv[1] if len(sys.argv) > 1 else ""
    if cmd == "solve":
        solve(int(sys.argv[2]))
    elif cmd == "fix":
        r = int(sys.argv[2])
        path = HERE / "solutions" / f"round{r}.json"
        data = json.loads(path.read_text())
        fix(r, data["bands"])
        path.write_text(json.dumps(data, indent=1) + "\n")
        print(f"worst {max(s['budget'] for s in data['bands']):.1f} / {data['constants']['m']}")
    elif cmd == "emit":
        emit()
    elif cmd == "check":
        sys.exit(0 if emit(check_only=True) else 1)
    else:
        print(__doc__)
        sys.exit(2)
