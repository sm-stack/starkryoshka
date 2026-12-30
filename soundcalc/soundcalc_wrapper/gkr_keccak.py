"""V2 conditional interactive error, under leanpcs' BCHKS25/Johnson model.

The depth-32 N25 profiles use materialized fixed rows and witness equalities.
Other profiles remain sizing estimates. This does not certify ZK or Fiat-Shamir security.
"""
from fractions import Fraction

from . import leanpcs, track2, vmless_core


# (active rows, equality checks) pinned by gkr_keccak_depth32 in RVM.
MATERIALIZED = {
    leanpcs.RATE16: (306_810, 91),
    leanpcs.RATE4: (334_014, 112),
}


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
    active, checks = MATERIALIZED[rate]
    if depth != 32 or profile != track2.N25:
        active = None
    return {
        "wrapper": fixed + leanpcs.dedicated(profile, active_rows=active, equalities=checks),
        "piop": Fraction(sum(piop_terms(depth).values()), leanpcs.E),
        "combined": sum(leanpcs.opening_terms(n, rate).values()),
    }


def blueprint_dimensions(batch):
    """Return (GKR variables, word variables, masked commitment variables)."""
    if batch not in (64, 128, 256, 512, 1024, 2048, 4096):
        raise ValueError("unsupported batch")
    b = batch.bit_length() - 1
    w = b + (6 if batch < 256 else 5)
    return b + 6, w, w + (4 if w < 15 else 3)


def blueprint_terms(batch=64):
    """Worst case over all programs admitted for this batch."""
    n, w, committed = blueprint_dimensions(batch)
    terms = piop_terms(32)
    # Raw outputs use five lane variables. The prefix selector for
    # additional outputs is multilinear in the instance variables.
    terms["digest identity"] = n + 5
    terms["chi"] = 24 * 3 * (n + 3)
    terms["wiring identity"] = 6
    terms["output batching"] = 1
    # One placement constraint and one bitness check per cell,
    # at most one equation per opcode plus three per addition.
    terms["constraint powers"] = (32 + 32 + 64 + 3) * batch - 1
    terms["wiring sumcheck"] = 3 * n
    terms["wiring lane powers"] = 31
    terms["witness sumcheck"] = 2 * w
    terms["combined sumcheck"] = 2 * (committed - 2)
    return terms


def blueprint(rate, profile=track2.N26, batch=64):
    """Conditional sizing bound. No materialized wrapper is assumed."""
    if rate not in (leanpcs.RATE4, leanpcs.RATE16, leanpcs.SHAKE):
        raise ValueError("unsupported suite")
    _, _, n = blueprint_dimensions(batch)
    fixed = sum(v for k, v in vmless_core.compose().items()
                if not k.startswith("leanVM"))
    return {
        "wrapper": fixed + leanpcs.dedicated(profile),
        "piop": Fraction(sum(blueprint_terms(batch).values()), leanpcs.E),
        "combined": sum(leanpcs.opening_terms(n, rate).values()),
    }


if __name__ == "__main__":
    for suite in (leanpcs.RATE16, leanpcs.RATE4, leanpcs.SHAKE):
        print("Blueprint N26 estimate", suite, leanpcs.bits(sum(blueprint(suite).values())))
    for rate in (leanpcs.RATE16, leanpcs.RATE4):
        for profile in (track2.N25, track2.N26):
            terms = compose(rate, profile=profile)
            print(f"Rate{1 << rate} N{profile.log_degree}",
                  {k: leanpcs.bits(v) for k, v in terms.items()},
                  "conditional total", leanpcs.bits(sum(terms.values())))
