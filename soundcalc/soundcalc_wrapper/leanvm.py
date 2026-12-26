"""leanVM Case A constants shared by the RVM chain analysis.

The inner leanVM proof is a GF(2^192) binary WHIR proof whose outer Merkle tree
and Fiat-Shamir sponge use Goldilocks Poseidon2 (our patched upstream, see
`patches/README.md`). Its grinding checks a Goldilocks lane, so each work check
is slightly weaker than 2^-w.
"""

from fractions import Fraction

from .field import P

LEANVM_UPSTREAM_REV = "521e2b2"
LEANVM_EXTENSION_ORDER = 1 << 192
LEANVM_GRINDING_BITS = 17


def case_a_work_inflation(bits: int = LEANVM_GRINDING_BITS) -> Fraction:
    """Exact work-check probability inflation 1 + (2^w - 1) / p_GL for even-dividing 2^w | (p_GL - 1)."""
    if not 0 < bits <= 32:
        raise ValueError("work bits must divide p_GL - 1 (1..=32)")
    return Fraction(1) + Fraction((1 << bits) - 1, P)
