"""Official bit estimates and byte-aligned wrapper transport."""

import math
from dataclasses import dataclass
from functools import lru_cache

from .field import BASE_BYTES, EXT_BYTES

FRONTIER = 9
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
    fields = 5 * n + 3 * piop_rounds(n) + width + 2 + 4 * (n + 1)
    # Boolean sum and terminal evaluation per nonempty instance.
    if private:
        return EXT_BYTES * (fields + 2 * (n + 1))
    return EXT_BYTES * fields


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


def opening_bits(whir, depth, q, leaf_bits, expected):
    """Wide Merkle leaves with a full digest per missing child."""
    if whir.arity == 2:
        return multiproof_bits(depth, q, leaf_bits, expected)
    if depth % 2:
        raise ValueError("incomplete quaternary level")

    # At each level the missing children number 4*A(parent) - A(child).
    # The sum is monotone in active prefixes for leaves >= one digest.
    def active(nodes):
        if expected:
            return nodes * -math.expm1(q * math.log1p(-1 / nodes)) if nodes > 1 else 1
        return min(nodes, q)

    missing = sum(
        4 * active(1 << (d - 2)) - active(1 << d) for d in range(2, depth + 1, 2)
    )
    return q * leaf_bits + math.ceil(256 * missing)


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
        width = (
            block
            * (BASE_BYTES * 8 if i == 0 else bits)
            * (c.batch_size if i == 0 else 1)
        )
        total += multiproof_bits(depth, q, width, expected)
    return total


@dataclass(frozen=True)
class Proof:
    total: int
    dual: int | None
    single: int
    saved: int
    base_fields: int
    fields: int
    digests: int
    nonces: int
    piop: int

    @property
    def whir_bytes(self):
        return self.total - self.piop


def proof_size(whir, expected, *, private=False, row_log=None, width=3, linear=False):
    """Use the physical WHIR schedule. GKR runs on logical rows only."""
    native = whir.arity == 4
    if native and whir.config.batch_size != 1:
        raise ValueError("Stage A requires a single witness tree")
    if whir.config.batch_size not in (1, 2):
        raise ValueError("expected one or two trees")
    logical = whir.config.log_degree - int(private)
    rows = logical if row_log is None else row_log
    if rows > logical:
        raise ValueError("row domain exceeds logical witness")
    if native:
        # Native 12-variable gate reduction, 16 columns, no range lookup.
        private = whir.config.log_degree == 17
        piop = EXT_BYTES * (12 * 8 + 16 + 2 * private)
    else:
        piop = piop_bytes(rows, width=width, private=private)
    fields = message_fields(whir) + piop // EXT_BYTES
    if native:
        # Complete the inner product sumcheck after the last fold.
        fields += 2 * whir.log_degrees[-1]
    digest_bits = 8 * DIGEST_BYTES * whir.config.num_iterations
    nonces = sum(w > 0 for w in whir.grinding)
    for i, (depth, q, block) in enumerate(trees(whir)):
        leaf = block * (BASE_BYTES if i == 0 else EXT_BYTES) * 8
        if i:
            fields += q * block
        full = opening_bits(whir, depth, q, leaf, expected)
        digest_bits += full - q * leaf
        if i == 0:
            setup = 0 if native else multiproof_bits(depth, q, leaf, expected, FRONTIER)
            unpruned = full
            setup_fields = q * block
    base_fields = setup_fields
    fixed = base_fields * BASE_BYTES + fields * EXT_BYTES + 8 * nonces
    single = fixed + (digest_bits + 7) // 8
    if native:
        return Proof(
            single,
            None,
            single,
            0,
            base_fields,
            fields,
            (digest_bits + 255) // 256,
            nonces,
            piop,
        )
    # A dual sparse opening sends the setup inner product before alpha.
    extra = int(private or linear)
    fixed += extra * EXT_BYTES
    dual = fixed + (digest_bits + setup + 7) // 8
    saved = fixed + (digest_bits + unpruned + 7) // 8 - dual
    total = single
    if whir.config.batch_size == 2:
        total = dual
        base_fields += setup_fields
        fields += extra
        digest_bits += setup - setup_fields * BASE_BYTES * 8
    return Proof(
        total,
        dual,
        single,
        saved,
        base_fields,
        fields,
        (digest_bits + 255) // 256,
        nonces,
        piop,
    )
