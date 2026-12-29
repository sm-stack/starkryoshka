"""V2 conditional interactive error, under leanpcs' BCHKS25/Johnson model.

The wrapper profiles are sizing assumptions. This does not certify ZK,
Fiat-Shamir security, or that the verifier fits either profile.
"""
from fractions import Fraction

from . import leanpcs, track2, vmless_core


def dimensions(depth):
    """Return instance log and the fixed combined commitment log."""
    if not 0 <= depth <= 32:
        raise ValueError("depth outside 0..32")
    return max(2, (depth + 1).bit_length()), 16


def piop_terms(depth):
    """Degree charges in units of 1/|E|, with independent duplex draws."""
    b, _ = dimensions(depth)
    n = b + 6
    return {
        "digest identity": n + 2,
        "chi": 24 * 3 * (n + 3),
        "linear": 2 * 6,
        "column powers": 24 * 4,
        "input lane equality": 5,
        "wiring identity": n,
        "constraint powers": 72,
        "wiring sumcheck": 3 * n,
        "wiring lane powers": 29,
        "claim powers": 2,
        "witness sumcheck": 2 * 12,
        "product identity": 8,
        "product sumcheck": 3 * 8,
        # 24 chi, one linear, wiring, witness, product and 3 projections.
        "mask equation powers": 31 - 1,
        # A nonzero slice discrepancy survives some Moore row. Undo
        # that block's Frobenius before charging a linear g test, then f.
        "ring switch": 2,
        "combined claims": 1,
        "combined sumcheck": 2 * 14,
    }


def compose(rate, depth=32, profile=track2.N25):
    """Exact rational union bound for one opening and the selected wrapper."""
    if rate not in (leanpcs.RATE4, leanpcs.RATE16):
        raise ValueError("only Poseidon2 schedules have these certificates")
    _, n = dimensions(depth)
    fixed = sum(v for k, v in vmless_core.compose().items()
                if not k.startswith("leanVM"))
    return {
        "wrapper": fixed + leanpcs.dedicated(profile),
        "piop": Fraction(sum(piop_terms(depth).values()), leanpcs.E),
        "combined": sum(leanpcs.opening_terms(n, rate).values()),
    }


if __name__ == "__main__":
    for rate in (leanpcs.RATE16, leanpcs.RATE4):
        for profile in (track2.N25, track2.N26):
            terms = compose(rate, profile=profile)
            print(f"Rate{1 << rate} N{profile.log_degree}",
                  {k: leanpcs.bits(v) for k, v in terms.items()},
                  "conditional total", leanpcs.bits(sum(terms.values())))
