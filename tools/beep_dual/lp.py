"""Float column-generation solver for the Dual-LP band certificates.

For one band `[lo, hi]` of the prefix frequency, it looks for a mixture of
trials `(t, z, x, g, r)` and dual coefficients `D, C, H, B` that satisfy the
pointwise constraint of `Guess.Mixture.Valid` (vendored `RS130Dual.lean`) on a
grid of `u`, and minimises the budget left side

    n D + C W + H (d+1) + B (d + (m-d)/N) + sum_i w_i (cost_i + 264 ln 2).

The band is certifiable when the minimum is below the agreement `m`.
Columns are priced with Nelder-Mead from the LP duals; violations found on a
fine grid are added as cutting planes. The result is then sparsified to a few
trials so that the kernel check stays cheap. Exploration and float only: the
exact certificate is built by `certify.py` and re-checked by Lean.

Requires numpy and scipy (HiGHS).
"""
from __future__ import annotations

import math

import numpy as np
from scipy.optimize import linprog, minimize
from scipy.stats import binom

LN2 = math.log(2)
B3, B4 = 1.5 * LN2, 2.5 * LN2
TARGET = 264 * LN2
Q = 2.0**63


class Layer:
    """One code: `n` points, degree `d`, agreement `m`, list `2^listBits`,
    witness exponent `p` (the margin parameter of `witness_of_marks`)."""

    def __init__(self, n, d, m, list_bits, p, tmax=2048):
        self.n, self.d, self.m, self.p, self.tmax = n, d, m, p, tmax
        margin = (p / (p + 1)) ** (p + 1) / p + 1 / (d + 1)
        self.e = math.ceil(margin * 1e6)
        self.eps = self.e / 1e6 * (d + 1)
        self.r = -(-n * (d + 1) // m)
        self.N = (2**list_bits + 1) * (d + 1) ** (p + 1) // self.r ** (p + 1)
        self.W = n

    def params(self, tp):
        t, lz, lx, lg, lr = tp
        if not all(math.isfinite(v) for v in tp[1:]):
            return None
        if t < 3 or t > min(self.N, self.tmax) or lz < 4 or lz > 120 or lx > 0 or lx < -300:
            return None
        if lg < -1000 or lr > 8 or lr < -60:
            return None
        z, x, g, r = 2.0**lz, 2.0**lx, 2.0**lg, 2.0**lr
        a = (lr - lx) * LN2
        b = (lg + lx) * LN2
        v = math.log1p(z)
        if b > 0:
            return None
        K = max(a, v, 3 * a + b - v, B3)
        c2 = t * (t - 1) / 2
        tl = t * math.log1p(r)
        if tl + lg * LN2 > 600:
            return None
        if r * t < 1e-3:
            sm = g * (c2 * (t - 2) / 3) * r**3
        elif tl < 700:
            sm = g * (math.expm1(tl) - t * r - c2 * r * r)
        else:  # g * e^tl without overflowing e^tl
            sm = math.exp(tl + lg * LN2) - g * (1 + t * r + c2 * r * r)
        inner = sm + 1 + c2 * z * (x + self.d / Q)
        if not (inner > 0 and math.isfinite(inner)):
            return None
        cost = (self.n * math.log(inner) - (t - 1) * (self.d + 1) * math.log(x)
                + K * (t * self.eps + self.m * c2 / self.N))
        return a, b, v, cost

    @staticmethod
    def scores(u, t, a, b, v):
        """Boosted score outside and inside the prefix (binomial tails)."""
        P2 = binom.sf(1, t, u)
        P3 = binom.pmf(3, t, u)
        P4 = binom.sf(3, t, u)
        so = v * P2 + B3 * P3 + B4 * P4
        si = so.copy()
        if a > 0:
            if 3 * a + b >= v + B3:
                si = si + P3 * (3 * a + b - v - B3)
            c4 = max(4, math.ceil((v + B4 - b) / a))
            if c4 <= t:
                si = si + a * t * u * binom.sf(c4 - 2, t - 1, u) + (b - v - B4) * binom.sf(c4 - 1, t, u)
        return so, si


SEEDS = [(lz, lx, lg, lr) for lz in (26, 30, 34, 37) for lx in (-56, -52, -46)
         for lg in (-5, -15, -50, -120, -220) for lr in (-8, -5, -3.5, -2.5, -1.5)]


def _grids(lo, hi, G=200):
    if hi > 0:
        uo = np.concatenate([np.linspace(0, hi, G), np.geomspace(hi * 1e-7, hi, G),
                             hi * (1 - np.geomspace(1e-5, 1, G // 2))])
        uo = np.unique(uo[(uo >= 0) & (uo <= hi)])
    else:
        uo = np.array([0.0])
    ui = np.concatenate([np.linspace(lo, 1, G), lo + (1 - lo) * np.geomspace(1e-6, 1, G),
                         1 - (1 - lo) * np.geomspace(1e-6, 1, G // 2)])
    return uo, np.unique(ui[(ui >= lo) & (ui <= 1)])


def _lp(L, costs, so, si, uo, ui):
    k = len(costs)
    nv = k + 5  # w..., D, C, -H, (unused), B
    Ao = np.zeros((len(uo), nv)); Ao[:, :k] = -so; Ao[:, k] = -1; Ao[:, k + 4] = -uo**2
    Ai = np.zeros((len(ui), nv)); Ai[:, :k] = -si; Ai[:, k] = -1; Ai[:, k + 1] = -1
    Ai[:, k + 2] = ui; Ai[:, k + 4] = -ui**2
    c = np.zeros(nv); c[:k] = costs
    c[k] = L.n; c[k + 1] = L.W; c[k + 2] = -(L.d + 1); c[k + 4] = L.d + (L.m - L.d) / L.N
    bounds = [(0, None)] * nv
    bounds[k + 3] = (0, 0)
    return linprog(c, A_ub=np.vstack([Ao, Ai]), b_ub=np.concatenate([-uo, -ui]),
                   bounds=bounds, method="highs")


def _fine_violation(L, lo, hi, cols, x):
    uof = (np.unique(np.concatenate([np.linspace(0, hi, 20000), np.geomspace(hi * 1e-9, hi, 4000)]))
           if hi > 0 else np.array([0.0]))
    uif = np.unique(np.concatenate([np.linspace(lo, 1, 20000), lo + (1 - lo) * np.geomspace(1e-8, 1, 4000)]))
    D, C, Hn, _, Bq = x[-5:]
    ro = D + Bq * uof**2 - uof
    ri = D + C - Hn * uif + Bq * uif**2 - uif
    for tp, w in zip(cols, x[:-5]):
        if w > 1e-14:
            a, b, v, _ = L.params(tp)
            so, _ = L.scores(uof, tp[0], a, b, v)
            _, si = L.scores(uif, tp[0], a, b, v)
            ro += w * so
            ri += w * si
    return max(0.0, -ro.min(), -ri.min()), uof[np.argsort(ro)[:40]], uif[np.argsort(ri)[:40]]


def _solve_cols(L, lo, hi, cols, uo, ui, outer=6):
    """LP over fixed columns with cutting planes. Returns (budget, x, uo, ui)."""
    for _ in range(outer):
        data = [L.params(tp) for tp in cols]
        so = np.array([L.scores(uo, tp[0], *d[:3])[0] for tp, d in zip(cols, data)]).T
        si = np.array([L.scores(ui, tp[0], *d[:3])[1] for tp, d in zip(cols, data)]).T
        res = _lp(L, [d[3] + TARGET for d in data], so, si, uo, ui)
        if res.status != 0:
            return math.inf, None, uo, ui
        viol, ao, ai = _fine_violation(L, lo, hi, cols, res.x)
        if L.n * viol < 0.5:
            return res.fun + L.n * viol, res.x, uo, ui
        uo = np.unique(np.concatenate([uo, ao])); ui = np.unique(np.concatenate([ui, ai]))
    return res.fun + L.n * viol, res.x, uo, ui


def solve_band(L, lo, hi, verbose=False, inner=8, keep=6):
    uo, ui = _grids(lo, hi)
    tg = sorted(set(int(round(x)) for x in np.geomspace(3, min(L.N, L.tmax), 24)))
    cols = [tp for t in tg for g in SEEDS[::7] if L.params(tp := (t, *g)) is not None]
    for it in range(inner):
        data = [L.params(tp) for tp in cols]
        so = np.array([L.scores(uo, tp[0], *d[:3])[0] for tp, d in zip(cols, data)]).T
        si = np.array([L.scores(ui, tp[0], *d[:3])[1] for tp, d in zip(cols, data)]).T
        res = _lp(L, [d[3] + TARGET for d in data], so, si, uo, ui)
        if res.status != 0:
            return math.inf, None
        y = -res.ineqlin.marginals
        yo, yi = y[:len(uo)], y[len(uo):]

        def rc(tp):
            pr = L.params(tp)
            if pr is None:
                return 1e30
            a, b, v, cost = pr
            s1, _ = L.scores(uo, tp[0], a, b, v)
            _, s2 = L.scores(ui, tp[0], a, b, v)
            return cost + TARGET - yo @ s1 - yi @ s2

        used = [cols[i] for i in range(len(cols)) if res.x[i] > 1e-13]
        cand = set(tg)
        for tp in used:
            for f in (0.8, 0.9, 1.0, 1.1, 1.25):
                cand.add(max(3, min(L.N, L.tmax, int(round(tp[0] * f)))))
        found = []
        for t in sorted(cand):
            starts = [s[1:] for s in used if s[0] == t]
            starts += [g for _, g in sorted((rc((t, *g)), g) for g in SEEDS)[:2]]
            for s0 in starts:
                r0 = minimize(lambda xv: rc((t, *xv)), np.array(s0, float), method="Nelder-Mead",
                              options=dict(maxiter=400, xatol=1e-3, fatol=1e-7))
                if r0.fun < -1e-6 * max(1, abs(res.fun)):
                    found.append((r0.fun, (t, *r0.x)))
        found.sort()
        added = 0
        for _, tp in found[:30]:
            if L.params(tp) is not None:
                cols.append(tp); added += 1
        if verbose:
            print(f"   it{it} cols={len(cols)} budget={res.fun:.2f} added={added}", flush=True)
        if added == 0:
            break
    used = [(cols[i], res.x[i]) for i in range(len(cols)) if res.x[i] > 1e-13]
    full, x, uo, ui = _solve_cols(L, lo, hi, [tp for tp, _ in used], uo, ui)
    # sparsify: the fewest heaviest trials whose budget stays within 1% of m of the full one
    order = sorted(used, key=lambda tw: -tw[1] * (L.params(tw[0])[3] + TARGET))
    best = (full, [tp for tp, _ in used], x)
    for k in range(1, min(keep, len(order)) + 1):
        sub = [tp for tp, _ in order[:k]]
        b, xs, _, _ = _solve_cols(L, lo, hi, sub, uo, ui)
        if b <= full + 0.01 * L.m:
            best = (b, sub, xs)
            break
    b, cols_, x = best
    if x is None:
        return math.inf, None
    trials = [(tp, w) for tp, w in zip(cols_, x[:-5]) if w > 1e-14]
    D, C, Hn, _, Bq = x[-5:]
    return b, dict(trials=trials, coef=dict(D=D, C=C, H=-Hn, B=Bq))
