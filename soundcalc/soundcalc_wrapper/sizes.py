"""Official bit estimates and byte-aligned wrapper transport."""

import math
from dataclasses import dataclass
from functools import lru_cache

FRONTIER = 9
FIELD_BYTES = 24
DIGEST_BYTES = 32
# The PCS claim cap is independent of intermediate tree messages.
PIOP_CLAIMS = 64


def piop_rounds(n):
    """One zerocheck and one combined table/query tree."""
    return n + n * (n + 1) // 2


def piop_bytes(n, *, width=3, private=False):
    """GKR messages only. Both reductions use the initial witness root."""
    if not 1 <= n <= 20 or not 1 <= width <= 64:
        raise ValueError("unsupported GKR dimensions")
    fields = 3 * piop_rounds(n) + width + 2 + 4 * (n + 1)
    # Boolean sum and terminal evaluation per nonempty instance.
    if private:
        return FIELD_BYTES * (fields + 2 * (n + 1))
    return FIELD_BYTES * fields


@lru_cache(maxsize=8192)
def multiproof_bits(depth, queries, leaf_bits, expected, frontier=0):
    """Uniform draws with replacement. Count leaf payloads even for repeated draws."""
    if not 0 <= frontier <= depth:
        raise ValueError("frontier deeper than tree")
    levels = range(frontier + 1, depth + 1)

    def width(d):
        return min(leaf_bits, 256) if d == depth else 256

    if expected:
        siblings = 0.0
        for d in levels:
            probability = (1 - 2.0**-d) ** queries - (1 - 2.0 ** (1 - d)) ** queries
            siblings += 2**d * probability * width(d)
        return queries * leaf_bits + math.ceil(siblings)

    # For j maximally spread paths, p_d = min(2^d,j). The sibling sum
    # is piecewise linear in j with breakpoints only at powers of two.
    limit = min(queries, 2**depth)
    candidates = {limit, *(2**d for d in range(limit.bit_length()))}
    worst = max(
        sum((2 * min(2 ** (d - 1), j) - min(2**d, j)) * width(d) for d in levels)
        for j in candidates
    )
    return queries * leaf_bits + worst


def trees(whir):
    for i, k in enumerate(whir.config.folding_factors):
        yield whir.log_domain_sizes[i] - k, whir.config.num_queries[i], 2**k


def message_fields(whir):
    c = whir.config
    return (
        sum(c.folding_factors) * (c.constraint_degree - 1)
        + sum(c.num_ood_samples)
        + 2 ** whir.log_degrees[-1]
    )


def reference_bits(whir, expected):
    """Upstream counts bit-packed field elements and one batched initial tree."""
    c = whir.config
    bits = c.field.F.bit_length()
    total = 256 * c.num_iterations + message_fields(whir) * bits
    for i, (depth, q, block) in enumerate(trees(whir)):
        width = block * bits * (c.batch_size if i == 0 else 1)
        total += multiproof_bits(depth, q, width, expected)
    return total


@dataclass(frozen=True)
class Proof:
    total: int
    dual: int
    single: int
    saved: int
    fields: int
    digests: int
    nonces: int
    piop: int

    @property
    def whir_bytes(self):
        return self.total - self.piop


def proof_size(whir, expected, *, private=False, row_log=None, width=3, linear=False):
    """Use the physical WHIR schedule. GKR runs on logical rows only."""
    if whir.config.batch_size not in (1, 2):
        raise ValueError("expected one or two trees")
    logical = whir.config.log_degree - int(private)
    rows = logical if row_log is None else row_log
    if rows > logical:
        raise ValueError("row domain exceeds logical witness")
    piop = piop_bytes(rows, width=width, private=private)
    fields = message_fields(whir) + piop // FIELD_BYTES
    digest_bits = 8 * DIGEST_BYTES * whir.config.num_iterations
    nonces = sum(w > 0 for w in whir.grinding)
    for i, (depth, q, block) in enumerate(trees(whir)):
        leaf = block * FIELD_BYTES * 8
        fields += q * block
        full = multiproof_bits(depth, q, leaf, expected)
        digest_bits += full - q * leaf
        if i == 0:
            setup = multiproof_bits(depth, q, leaf, expected, FRONTIER)
            unpruned = full
            setup_fields = q * block
    fixed = fields * FIELD_BYTES + 8 * nonces
    single = fixed + (digest_bits + 7) // 8
    # A dual sparse opening sends the setup inner product before alpha.
    extra = int(private or linear)
    fixed += extra * FIELD_BYTES
    dual = fixed + (digest_bits + setup + 7) // 8
    saved = fixed + (digest_bits + unpruned + 7) // 8 - dual
    total = single
    if whir.config.batch_size == 2:
        total = dual
        fields += setup_fields + extra
        digest_bits += setup - setup_fields * FIELD_BYTES * 8
    return Proof(total, dual, single, saved, fields, (digest_bits + 255) // 256, nonces, piop)
