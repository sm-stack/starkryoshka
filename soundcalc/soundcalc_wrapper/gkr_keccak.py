"""Conditional interactive error budget for the Keccak reductions.

Uses leanpcs' BCHKS25/Johnson model, including its stated assumptions.
The n25 wrapper is a sizing assumption. This calculation
does not certify ZK, Fiat-Shamir security, or that a verifier fits n25.
"""
from fractions import Fraction

from . import leanpcs, track2, vmless_core


def dimensions(depth):
    """Return batch log and padded witness commitment log."""
    if not 0 <= depth <= 32:
        raise ValueError("depth outside 0..32")
    b = max(2, (depth + 1).bit_length())
    return b, max(16, b + 13)


def piop_terms(depth):
    """Degree charges for the implemented reduction, in units of 1/|E|."""
    b, _ = dimensions(depth)
    n = b + 6
    return {
        "digest identity": n + 2,
        "chi": 24 * 3 * n,
        "linear": 24 * 2 * 6,
        "intermediate powers": 24 * 24,
        "input lane equality": 24 * 5,
        "wiring identity": n,
        "constraint powers": 72,
        "wiring sumcheck": 3 * n,
        "wiring lane powers": 29,
        "claim powers": 2,
        "witness sumcheck": 2 * (n + 5),
        "product identity": 10,
        "product sumcheck": 3 * 10,
        # 48 round endpoints, wiring, witness, product and 3 projections.
        "mask equation powers": 54 - 1,
        "blind combination": 1,
        "mask sumcheck": 2 * 12,
    }


def compose(rate, depth=32):
    """Exact rational sum for the reduction and its two one-shot openings."""
    if rate not in (leanpcs.RATE4, leanpcs.RATE16):
        raise ValueError("only Poseidon2 schedules have these certificates")
    _, n = dimensions(depth)
    fixed = sum(v for k, v in vmless_core.compose().items()
                if not k.startswith("leanVM"))
    return {
        "wrapper": fixed + leanpcs.dedicated(track2.N25),
        "piop": Fraction(sum(piop_terms(depth).values()), leanpcs.E),
        "witness": sum(leanpcs.opening_terms(n, rate).values()),
        "mask": sum(leanpcs.opening_terms(17, rate).values()),
    }


if __name__ == "__main__":
    for rate in (leanpcs.RATE16, leanpcs.RATE4):
        terms = compose(rate)
        print(f"Rate{1 << rate}", {k: leanpcs.bits(v) for k, v in terms.items()},
              "conditional total", leanpcs.bits(sum(terms.values())))
