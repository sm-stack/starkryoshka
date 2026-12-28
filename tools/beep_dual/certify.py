"""Turn float band solutions (from `lp.py`) into exact band certificates.

For each band the float trials are rounded to exact `RawTrial`s, the mixture
weights and the dual coefficients `D, C, H, B` to integers, and the intercept
`D` is raised until both grid lists close with a bounded number of cells while
the exact budget still holds. Every certificate is re-checked with the exact
mirror of the Lean checker before it is emitted.
"""
from __future__ import annotations

import math

from exact import (GRID, LN2, SCALE, Entry, Layer, RawBand, build_grid, make_entry, make_trial)


def entries_of(sol: dict, L: Layer) -> list[Entry]:
    out = []
    for tp, w in sol["trials"]:
        t, lz, lx, lg, lr = int(round(tp[0])), *tp[1:]
        R = make_trial(t, lz, lx, lg, lr, L.d)
        # the checker needs b <= 0, z >= 16 and K >= 1.5 ln 2
        if R.B > 0 or 16 * R.z.den > R.z.num or R.K < 3 * 2**47:
            raise ValueError(f"trial out of range: {tp}")
        out.append(make_entry(R, L, w))
    return out


def certify_band(sol: dict, L: Layer, W: int, max_cells: int = 3000, verbose: bool = False) -> RawBand:
    lo = math.floor(sol["lo"] * GRID)
    hi = min(GRID, math.ceil(sol["hi"] * GRID))
    c = sol["coef"]
    tests = entries_of(sol, L)
    base = RawBand(D=math.ceil(c["D"] * SCALE**2), C=math.ceil(c["C"] * SCALE),
                   H=min(0, math.ceil(c["H"] * SCALE)), B=math.ceil(c["B"] * SCALE),
                   lo=lo, hi=hi, tests=tests)
    slack = L.m - base.budget_marks(L, W)
    if verbose:
        print(f"  [{lo},{hi}] float {sol['budget']:.1f} rounded {base.budget_marks(L, W):.2f} slack {slack:.2f}")
    if slack <= 0:
        raise ValueError("no budget slack after rounding")
    # spend a growing share of the slack on the intercept
    for share in (0.9, 0.7, 0.5, 0.3, 0.15, 0.05):
        extra = int(share * slack * SCALE**2 / L.n)
        band = RawBand(D=base.D + extra, C=base.C, H=base.H, B=base.B, lo=lo, hi=hi, tests=tests)
        front, _ = build_grid(band, True, lo, GRID, max_cells)
        if front is None:
            continue
        rest, _ = build_grid(band, False, 0, hi, max_cells)
        if rest is None:
            continue
        band.front, band.rest = front, rest
        if band.budget(L, W) and band.check(L, W):
            if verbose:
                print(f"    share {share}: cells {len(front)}+{len(rest)} budget {band.budget_marks(L, W):.2f}/{L.m}")
            return band
    raise ValueError("grid did not close within the budget")
