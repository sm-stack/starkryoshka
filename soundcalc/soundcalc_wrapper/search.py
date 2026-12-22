"""Bounded one-stage search with domain halving and no fold grinding."""

import math
from dataclasses import replace
from itertools import product

from .profiles import LIMIT, Profile, analyze, verify
from .sizes import proof_size


def one_stage(n, b0):
    """Minimize expanded dual bytes, then public dual bytes and union error."""
    best = None
    rounds = 2 if n <= 16 else 3
    work = [26] + [24] * (rounds - 1)
    for first in (5, 6):
        for rest in product(range(2, 6), repeat=rounds - 1):
            folds = [first, *rest]
            if not 5 <= n - sum(folds) <= 7:
                continue
            rates = [b0 + sum(folds[:i]) - i for i in range(rounds)]
            for m in range(1, 33):
                minimum = [
                    math.ceil((128 - w) / (b / 2 - math.log2(1 + 0.5 / m)))
                    for b, w in zip(rates, work)
                ]
                p = Profile(
                    n + 1, b0, m, folds, [1] * rounds, minimum, work, 256, False
                )
                result = analyze(p, row_log=n)
                if any(
                    v > LIMIT for k, v in result.errors.items() if k.startswith("fold")
                ):
                    break
                if (
                    best
                    and proof_size(result.whir, False, private=True).dual > best[0][0]
                ):
                    continue
                for extra in product(range(2), repeat=rounds):
                    q = [v + e for v, e in zip(minimum, extra)]
                    a = analyze(replace(p, num_queries=q), row_log=n)
                    if a.union > LIMIT:
                        continue
                    public = replace(p, log_degree=n, num_queries=q)
                    key = (
                        proof_size(a.whir, False, private=True).dual,
                        proof_size(analyze(public).whir, False).dual,
                        a.union,
                    )
                    if best is None or key < best[0]:
                        best = key, public
                    if not any(extra):
                        break
    if best is None:
        raise ValueError("no feasible schedule")
    verify(best[1])
    verify(best[1], expanded=True)
    return best[1]


if __name__ == "__main__":
    for degree, rate in ((14, 10), (14, 12), (16, 8), (18, 8), (20, 7)):
        print(one_stage(degree, rate))
