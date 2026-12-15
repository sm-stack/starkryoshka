"""Reproduce the bounded Stage B search without writing parameter files."""

import math
from dataclasses import replace
from itertools import product

from .field import PROTH191
from .gas_model import estimate
from .profiles import LIMIT, Profile, analyze, verify
from .sizes import proof_size
from .whir_jbr import WHIR, JohnsonBoundRegime


def stage_b(b0):
    """Minimize worst dual bytes, then expected bytes, then error probability."""
    best_key, best = None, None
    for rounds in range(2, 6):
        work = [26] + [24] * (rounds - 1)
        for folds in product(range(2, 6), repeat=rounds):
            if not 4 <= 14 - sum(folds) <= 7:
                continue
            # The final transition creates no further tree. Fix its unused shrink to one.
            for prefix in product((1, 2), repeat=rounds - 1):
                shrink = [*prefix, 1]
                rates = [2.0**-b0]
                for k, delta in zip(folds, prefix):
                    rates.append(rates[-1] * 2.0 ** (delta - k))
                for m in range(1, 33):
                    regime = JohnsonBoundRegime(PROTH191, explicit_m=m)
                    # The batching bound increases monotonically with m.
                    if regime.get_error_linear(rates[0], 2**14) > LIMIT:
                        break
                    minimum = [
                        math.ceil(
                            (128 - w) / -math.log2(1 - regime.get_proximity_parameter(rate, 1))
                        )
                        for rate, w in zip(rates, work)
                    ]
                    p = Profile(14, b0, m, list(folds), shrink, minimum, work, 256, False)
                    # Each extra query adds a leaf payload, and worst sibling
                    # counts cannot decrease when the query budget increases.
                    lower = proof_size(WHIR(p.config()), False).dual
                    if best_key and lower > best_key[0]:
                        continue
                    for extra in product(range(3), repeat=rounds):
                        trial = replace(p, num_queries=[q + x for q, x in zip(minimum, extra)])
                        a = analyze(trial)
                        if a.union > LIMIT:
                            continue
                        if not estimate(a.whir).eip7623_absorbed:
                            continue
                        key = (
                            proof_size(a.whir, False).dual,
                            proof_size(a.whir, True).dual,
                            a.union,
                        )
                        if best_key is None or key < best_key:
                            best_key, best = key, trial
                        if not any(extra):
                            break
    if best is None:
        raise ValueError(f"no feasible schedule for b0={b0}")
    verify(best)
    return best


if __name__ == "__main__":
    for b in (10, 12):
        print(stage_b(b))
