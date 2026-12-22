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
    def eip7976_floor(self):
        return 21_000 + 64 * self.total_bytes

    @property
    def eip7976_margin(self):
        return self.eip7976_floor - self.standard_tx_gas

    @property
    def eip7976_absorbed(self):
        return self.eip7976_margin >= 0

    @property
    def glamsterdam_gas(self):
        return max(self.standard_tx_gas, self.eip7976_floor)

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


def estimate(whir, *, private=False, row_log=None, width=3):
    """Price the worst proof, including ABI head, length and tail padding."""
    if FRONTIER_BYTES > EIP170_LIMIT:
        raise ValueError("setup frontier exceeds EIP-170")
    proof = proof_size(
        whir, expected=False, private=private, row_log=row_log, width=width
    )
    c = whir.config
    dual = c.batch_size == 2
    total_bytes = 4 + 5 * 32 + words(proof.total) * 32
    # CALLDATALOAD, shift/mask, canonical comparison/branch, bounds and cursor.
    decoding = (proof.base_fields + proof.fields) * (3 + 6 + 20 + 36) + (
        proof.digests + proof.nonces
    ) * (3 + 36)
    queries = sum(c.num_queries)
    accesses = min(2**FRONTIER, c.num_queries[0]) if dual else 0
    # One cold EXTCODEHASH, warm hash/copy per index, one copied word and addressing.
    frontier = 2600 + accesses * (100 + 100 + 3 + 100) if dual else 0

    leaf_gas = node_count = pairs = index_ops = 0
    for i, (height, q, block) in enumerate(trees(whir)):
        # One-byte tree IDs. Bound path hashing by counting unshared paths.
        leaf_gas += (
            q
            * keccak(1, 8, block * (8 if i == 0 else 24))
            * (2 if dual and i == 0 else 1)
        )
        node_count += q * (height + (height - FRONTIER if dual and i == 0 else 0))
        pairs += q * (block - 1)
        index_ops += 2 * height * q
    node_gas = node_count * keccak(1, 4, 32, 32)

    folds = sum(c.folding_factors)
    oods = sum(c.num_ood_samples)
    final = 2 ** whir.log_degrees[-1]
    # Sixteen-byte label allowance. Reserve eight tries per field draw.
    rows = c.log_degree - int(private) if row_log is None else row_log
    rounds = piop_rounds(rows)
    claims = width + 2 + 4 * (rows + 1)
    masks = 3 * rounds + rows + 1 if private else 0
    draws = 8 * (folds + oods + rounds + claims + 3 * c.num_iterations) + queries
    if private:
        draws += 8 * (rows + 1 + 3)  # rho per instance, two local batches and one merge
    transcript = keccak(len("starkryoshka/params/v2"), 32, 1, 1)
    if private:
        transcript += (2 * (rows + 1) + 1 + dual) * keccak(32, 16, 4, 24)
        transcript += keccak(32, 16, 4, 4) + keccak(32, 16, 4, 24 * masks)
    transcript += keccak(len("starkryoshka/v2"), 1, 1, 1, 32, 32, 65)
    transcript += draws * keccak(32, 16, 4, 4, 4)
    transcript += proof.nonces * keccak(32, 4, 8)
    transcript += c.num_iterations * keccak(32, 16, 4, 32)
    transcript += folds * keccak(32, 16, 4, 24 * (c.constraint_degree - 1))
    transcript += (rounds - rows) * keccak(32, 16, 4, 3 * 24) + rows * keccak(
        32, 16, 4, 8 * 24
    )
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
        + 3 * masks
        + 256
    )
    # Price each ADDMOD/MULMOD (8) with stack, loop and memory allowance (32).
    op = 40
    folding = op * (
        8 * pairs
        + index_ops
        + 2 * dual * c.num_queries[0] * 2 ** c.folding_factors[0]
        + 2 * final * c.num_queries[-1]
    )
    # Batch inversion via Fermat (at most 382 multiplies), OODS, interpolation.
    sumcheck = op * (382 * c.num_iterations + 16 * (queries + oods) + 24 * folds)
    # Per coefficient allow 3 operations for aggregation/merge, 5 for
    # projection and 4 for folding. Direct identity evaluation takes 2 per bit.
    piop = op * (40 * rounds + 24 * claims + 12 * masks + (0 if dual else 2 * rows))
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
