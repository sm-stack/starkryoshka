"""Static L1 planning estimate. No storage writes, refunds or warm-slot discounts."""

from dataclasses import dataclass

from .sizes import FRONTIER, piop_rounds, proof_size, trees

FRONTIER_BYTES = 32 * 2**FRONTIER
EIP170_LIMIT = 24_576


def words(size):
    return (size + 31) // 32


def memory_cost(peak_words):
    return 3 * peak_words + peak_words**2 // 512


def keccak(*parts):
    """Part lengths in bytes, plus tag, count and u32 length per part."""
    return 30 + 6 * words(1 + 4 + 4 * len(parts) + sum(parts))


@dataclass(frozen=True)
class Gas:
    total_bytes: int
    decoding: int
    memory: int
    leaves: int
    nodes: int
    transcript: int
    folding: int
    sumcheck: int
    piop: int
    frontier: int
    overhead: int

    @property
    def execution(self):
        return (
            self.decoding
            + self.memory
            + self.leaves
            + self.nodes
            + self.transcript
            + self.folding
            + self.sumcheck
            + self.piop
            + self.frontier
            + self.overhead
        )

    @property
    def eip7623_floor(self):
        return 21_000 + 40 * self.total_bytes

    @property
    def calldata(self):
        return 21_000 + 16 * self.total_bytes

    @property
    def standard_tx_gas(self):
        return self.calldata + self.execution

    @property
    def safety_margin(self):
        return self.eip7623_floor - self.standard_tx_gas

    @property
    def eip7623_absorbed(self):
        return self.safety_margin >= 0

    @property
    def l1_gas(self):
        return max(self.standard_tx_gas, self.eip7623_floor)


def estimate(whir):
    """Price the worst dual proof, including ABI head, length and tail padding."""
    if FRONTIER_BYTES > EIP170_LIMIT:
        raise ValueError("setup frontier exceeds EIP-170")
    proof = proof_size(whir, expected=False)
    c = whir.config
    total_bytes = 4 + 5 * 32 + words(proof.dual) * 32
    # CALLDATALOAD, shift/mask, canonical comparison/branch, bounds and cursor.
    decoding = proof.fields * (3 + 6 + 20 + 36) + (proof.digests + proof.nonces) * (3 + 36)
    queries = sum(c.num_queries)
    accesses = min(2**FRONTIER, c.num_queries[0])
    # One cold EXTCODEHASH, warm hash/copy per index, one copied word and addressing.
    frontier = 2600 + accesses * (100 + 100 + 3 + 100)

    leaf_gas = node_count = pairs = index_ops = 0
    for i, (height, q, block) in enumerate(trees(whir)):
        # One-byte tree IDs. Bound path hashing by counting unshared paths.
        leaf_gas += q * keccak(1, 8, block * 24) * (2 if i == 0 else 1)
        node_count += q * (height + (height - FRONTIER if i == 0 else 0))
        pairs += q * (block - 1)
        index_ops += 2 * height * q
    node_gas = node_count * keccak(1, 4, 32, 32)

    folds = sum(c.folding_factors)
    oods = sum(c.num_ood_samples)
    final = 2 ** whir.log_degrees[-1]
    # Sixteen-byte label allowance. Reserve eight tries per field draw.
    rounds = piop_rounds(c.log_degree)
    claims = 5 + 4 * (c.log_degree + 1)
    draws = 8 * (folds + oods + rounds + claims + 3 * c.num_iterations) + queries
    transcript = keccak(len("starkryoshka/params/v1"), 32, 1)
    transcript += keccak(len("starkryoshka/v1"), 1, 1, 1, 32, 32, 65)
    transcript += draws * keccak(32, 16, 4, 4, 4)
    transcript += proof.nonces * keccak(32, 4, 8)
    transcript += c.num_iterations * keccak(32, 16, 4, 32)
    transcript += folds * keccak(32, 16, 4, 24 * (c.constraint_degree - 1))
    transcript += rounds * keccak(32, 16, 4, 3 * 24)
    transcript += (oods + claims) * keccak(32, 16, 4, 24)
    transcript += keccak(32, 16, 4, final * 24)

    # Simultaneous proof copy, hash/index pairs, cosets, three batch inversion
    # arrays, final coefficients and scratch. Cost is for the peak, charged once.
    peak = (
        words(total_bytes)
        + 2 * proof.digests
        + 2 * 2 ** max(c.folding_factors)
        + 3 * (queries + oods)
        + final
        + 256
    )
    # Price each ADDMOD/MULMOD (8) with stack, loop and memory allowance (32).
    op = 40
    folding = op * (
        8 * pairs
        + index_ops
        + 2 * c.num_queries[0] * 2 ** c.folding_factors[0]
        + 2 * final * c.num_queries[-1]
    )
    # Batch inversion via Fermat (at most 382 multiplies), OODS, interpolation.
    sumcheck = op * (382 * c.num_iterations + 16 * (queries + oods) + 24 * folds)
    piop = op * (40 * rounds + 24 * claims)
    overhead = 75_000 + 120 * (node_count + queries + accesses) + 80 * draws
    return Gas(
        total_bytes,
        decoding,
        memory_cost(peak),
        leaf_gas,
        node_gas,
        transcript,
        folding,
        sumcheck,
        piop,
        frontier,
        overhead,
    )
