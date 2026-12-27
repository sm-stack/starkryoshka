"""B1. Poseidon2-authenticated BEEP n19 inside Keccak BEEP n17.

Both codes reuse the random-domain, arbitrary-interleaving list bounds in
beep.py. No list-decoding conjecture or extension-domain estimate. As in
track2, these are interactive errors with ideal transcripts and binding
commitments. This is not a concrete quantum reduction for Fiat-Shamir.
"""

from fractions import Fraction
from math import log2

from . import rvm, stage_b_rvm as sb, track2
from .field import GOLDILOCKS3
from .profiles import LIMIT

QUERIES = (14, 10)
CORE_WORK = (24, 21)
OUTER_WORK = (22, 21)
HEIGHT = 11  # pad the high half of tree 1, still sample exactly 21 bits
LEAF = (128, 3 * 32)
MERKLE = sum(q * (HEIGHT + (n + 11) // 12) for q, n in zip(QUERIES, LEAF))
TRANSCRIPT = 6 + 90 + 2 * 13 + 21 + 128 // 4
ROWS = 3 * (MERKLE + TRANSCRIPT + 9)
PUBLIC = 3 * 32 + 2 * 96 + (107 + 12 * 6 + 2 + 7 * 2 + 1) * 24 + 2 * 8
# Pin the exact powers used by claims::emit, including the 90 openings.
POWERS = 90 + 393 + 4 + 4 + 2 + 2 + 4 + 1 + 669 + 1 + sum(QUERIES) + QUERIES[0] * 4 + 2
CONSTRAINTS = 68 + 58 + 32 + 4 + 16 + 8 + 8 + 2 + 1 + 3


def max_proof():
    """Worst case for independent outer binary multiproofs, all distinct."""
    def siblings(log, q):
        return 2 + sum(min(1 << i, q) for i in range(1, log)) - q

    return (PUBLIC + 32 + 96 + (11 * 8 + 90) * 24
            + 10 * 144 + 32 + 96 + 16 + 128 * 24
            + sum(q * payload + 32 * siblings(log, q)
                  for q, log, payload in zip(QUERIES, (22, 21), (256, 768))))


def core_terms():
    # Same one-tree RVM lookup and zerocheck as rvm.analyze_rvm_layer.
    # No WHIR zero-point or OOD claims. BEEP batch 1 is in beep_terms.
    spec = rvm.CORE_SHRINK_N19
    rows = spec.row_log
    tuples = rvm.RVM_TERMS_PER_ROW * (1 << rows) + rvm.RVM_PUBLIC_TERMS
    piop = (
        rvm.RVM_ONE_TREE_CONSTRAINTS - 1 + (1 + rvm.RVM_DEGREE) * rows
        + rvm.gkr_error(spec) * GOLDILOCKS3.F
        + 2 * rvm.RVM_TUPLE_DEGREE * tuples + rvm.RVM_OPENINGS
    )
    terms = sb.beep_terms(7, piop, QUERIES, CORE_WORK)
    # Batch the last four DEEP and ten leaf checks with the existing
    # functional after committing the final polynomial, then 7 quadratic folds.
    terms["final batch"] = Fraction(4 + QUERIES[1], GOLDILOCKS3.F)
    terms["final sumcheck"] = Fraction(2 * 7, GOLDILOCKS3.F)
    return terms


def compose():
    if ROWS > 2048 or max_proof() >= 40000:
        raise ValueError("B1 layout or wire budget exceeded")
    base = track2.compose()
    layers = {name: base[name] for name in (
        "leanVM AIR n26 including bytecode opening", "bridge n24", "shrink n20"
    )}
    core = sum(core_terms().values())
    if core > LIMIT / 8:
        raise ValueError("core below 131 bits")
    layers["core BEEP n19"] = core
    piop = sb.piop_numerator(CONSTRAINTS, 11, 8, POWERS - 1)
    layers["Stage B BEEP n17"] = sum(sb.beep_terms(5, piop, QUERIES, OUTER_WORK).values())
    if 2 * sum(layers.values()) ** 2 > LIMIT**2:
        raise ValueError("wrapper below 128.5 bits")
    return layers


if __name__ == "__main__":
    print(f"{MERKLE} paths/leaf permutations + {TRANSCRIPT} transcript permutations")
    print(f"{ROWS} rows, {PUBLIC} public bytes, at most {max_proof()} proof bytes")
    layers = compose()
    for name, err in {**core_terms(), **layers, "wrapper": sum(layers.values())}.items():
        print(f"{name:42} {-log2(err):.6f}")
