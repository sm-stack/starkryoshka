"""Starkryoshka v2 Field-Native Recursion VM (RVM) 128-bit BCHKS25 JBR soundness analysis.

Models the wrapper chain:
1. Step 1 (Adapter RVM, extensible, n22): 64-col multiplexed AIR + LogUp bus, 2-tree 4-ary
   Poseidon2 WHIR.
2. Intermediate shrink (n20): the same machine and program shape at 2^14 rows.
3. Core shrink (immutable, n19): the same machine at 2^13 rows in one tree. A quaternary
   LogUp-GKR replaces the auxiliary table; only Stage B verifies it.

The live n19 fixed circuit and n17 opening use `vmless_core.py`.
Only the first two WHIR layers feed that calculation.

Permutation counts are exact. The Rust test `transcript_cost_is_exact` measures them on real proofs.
"""

from dataclasses import dataclass, replace
from fractions import Fraction

from . import poseidon2
from .field import GOLDILOCKS3, P, verify_field
from .profiles import LIMIT, Analysis, Profile, analyze

RVM_COLS = 64
RVM_COL_LOG = 6
RVM_DEGREE = 8  # Seventh-power S-box under a selector
RVM_CONSTRAINTS = 82  # 68 shared chip powers and 14 of the lookup argument
RVM_TERMS_PER_ROW = 24
RVM_PUBLIC_TERMS = 9
RVM_TUPLE_DEGREE = 7  # Largest power of beta in a bus tuple
RVM_STATEMENT = 17  # Description, program digest and public words, one element each
RVM_OPENINGS = 84  # Of the main table, batched by powers of eta
RVM_AUX_OPENINGS = 42  # The others are zero, and a one-tree machine has none

# One-tree machines (`crates/rvm/src/gkr.rs`): 32 leaves per row, four-way additions.
RVM_GKR_TERM_LOG = 5
RVM_GKR_DEGREE = 4  # Of a round message: a product of four denominators
RVM_GKR_VALUES = 8  # Children of a node that end a layer
RVM_ONE_TREE_CONSTRAINTS = 69  # 68 chip powers and the claim of the lookup argument


@dataclass(frozen=True)
class RvmLayerSpec:
    """Pinned Goldilocks^3 RVM layer specification."""

    name: str
    row_log: int
    trees_r0: int
    profile: Profile


# Step 1: Adapter RVM (n22 = 2^16 x 64, 2-tree main+aux)
BRIDGE_N22 = RvmLayerSpec(
    name="rvm_step1_n22",
    row_log=16,
    trees_r0=2,
    profile=Profile(
        log_degree=22,
        log_inv_rate=4,
        explicit_m=17,
        folding_factors=[4, 4, 4, 4],
        domain_shrink=[2, 2, 2, 1],
        num_queries=[60, 40, 30, 24],
        grinding_bits_queries=[18] * 4,
        hash_size_bits=256,
        insecure_test_only=False,
    ),
)

# Intermediate shrink (n20 = 2^14 x 64). Step 1 costs more rows than the core machine has.
SHRINK_N20 = RvmLayerSpec(
    name="rvm_shrink_n20",
    row_log=14,
    trees_r0=2,
    profile=Profile(
        log_degree=20,
        log_inv_rate=8,
        explicit_m=6,
        folding_factors=[4, 4, 4],
        domain_shrink=[2, 2, 1],
        num_queries=[30, 24, 21],
        grinding_bits_queries=[20, 18, 16],
        hash_size_bits=256,
        insecure_test_only=False,
    ),
)

# Immutable core shrink (n19 = 8,192 x 64) in one tree. Without the auxiliary tree the exact
# permutation count fits Stage B at rate 2^-8, a quarter of the encoding of rate 2^-10. The
# queries balance the rounds and the light work keeps proving fast.
CORE_SHRINK_N19 = RvmLayerSpec(
    name="rvm_core_shrink_n19",
    row_log=13,
    trees_r0=1,
    profile=Profile(
        log_degree=19,
        log_inv_rate=8,
        explicit_m=8,
        folding_factors=[5, 5],
        domain_shrink=[2, 1],
        num_queries=[29, 21],
        grinding_bits_queries=[20, 20],
        hash_size_bits=256,
        insecure_test_only=False,
    ),
)

def gkr_layers(spec: RvmLayerSpec) -> int:
    """Layers of the lookup argument below its top four nodes."""
    variables = spec.row_log + RVM_GKR_TERM_LOG
    if spec.trees_r0 != 1 or variables % 2:
        raise ValueError("a quaternary lookup argument needs one tree and an even height")
    return variables // 2 - 1


def gkr_error(spec: RvmLayerSpec) -> Fraction:
    """Layer i has 2 i rounds. A false claim survives a round with probability at most
    degree / |F|. False children survive the random node and the weight of the denominators
    with probability at most 3 / |F|, the total degree of the next claim."""
    layers = gkr_layers(spec)
    rounds = layers * (layers + 1)
    return Fraction(RVM_GKR_DEGREE * rounds + 3 * (layers + 1), GOLDILOCKS3.F)


def transcript_permutations(spec: RvmLayerSpec) -> int:
    """Permutations of the verifier's transcript, without the constant protocol description."""
    p = spec.profile
    n, rounds = p.log_degree, len(p.folding_factors)

    def blocks(elements: int) -> int:
        return -(-3 * elements // 12)

    def extra(draws: int) -> int:
        """Empty blocks for draws past the four that follow every message."""
        return -(-draws // 4) - 1

    # Statement, roots, lookup argument or auxiliary openings, zerocheck and openings.
    piop = blocks(RVM_STATEMENT) + spec.trees_r0 + spec.row_log * blocks(RVM_DEGREE)
    piop += blocks(RVM_OPENINGS)
    if spec.trees_r0 == 1:
        layers = gkr_layers(spec)
        piop += layers * (layers + 1) * blocks(RVM_GKR_DEGREE)
        piop += (layers + 1) * blocks(RVM_GKR_VALUES)
    else:
        piop += extra(1 + spec.row_log) + blocks(RVM_AUX_OPENINGS)
    # Claimed values, folds, roots with their samples, final polynomial.
    whir = spec.trees_r0 + n + 2 * (rounds - 1) + blocks(1 << (n - sum(p.folding_factors)))
    # Work, positions and answers.
    whir += sum(1 + extra(1 + q) + blocks(q) for q in p.num_queries)
    return piop + whir


def merkle_permutations(spec: RvmLayerSpec) -> int:
    """Permutations of all authentication paths, hashed separately for every query."""
    p = spec.profile
    dom = p.log_degree + p.log_inv_rate
    total = 0
    for i, (k, sh, q) in enumerate(zip(p.folding_factors, p.domain_shrink, p.num_queries)):
        if (dom - k) % 2 != 0:
            raise ValueError("4-ary algebraic Merkle height must be even")
        lanes, trees = ((1 << k), spec.trees_r0) if i == 0 else (3 << k, 1)
        leaf = 1 if i == 0 and lanes == 16 else -(-lanes // 12)
        total += trees * q * (leaf + (dom - k) // 2)
        dom -= sh
    return total


def verifier_permutations(spec: RvmLayerSpec) -> int:
    """All Poseidon2 permutations needed to verify `spec` in a circuit."""
    return transcript_permutations(spec) + merkle_permutations(spec)


def analyze_rvm_layer(spec: RvmLayerSpec) -> Analysis:
    """Analyze a Goldilocks^3 RVM layer under BCHKS25 JBR."""
    verify_field()
    poseidon2.verify()
    p = spec.profile
    if (
        p.insecure_test_only is not False
        or p.log_degree != spec.row_log + RVM_COL_LOG
        or p.log_degree + p.log_inv_rate > 32
        or any(k > 5 for k in p.folding_factors)
        or any(w <= 0 or w % 2 or w > 26 for w in p.grinding_bits_queries)
    ):
        raise ValueError(f"invalid RVM layer profile: {spec.name}")
    dom = p.log_degree + p.log_inv_rate
    for k, sh in zip(p.folding_factors, p.domain_shrink):
        if (dom - k) % 2 != 0:
            raise ValueError("algebraic 4-ary Merkle height must be even")
        dom -= sh

    # All tables are opened together, so round zero pays for their batching.
    a = analyze(p, batch_size=spec.trees_r0, row_log=spec.row_log, algebraic=True)
    one_tree = spec.trees_r0 == 1
    constraints = RVM_ONE_TREE_CONSTRAINTS if one_tree else RVM_CONSTRAINTS
    zc = Fraction(
        (constraints - 1) + spec.row_log + RVM_DEGREE * spec.row_log,
        GOLDILOCKS3.F,
    )
    gkr = gkr_error(spec) if one_tree else Fraction(0)
    # A false multiset equation has at most `terms` poles gamma = T(beta).
    # Clearing them leaves a nonzero polynomial of that many factors, each of
    # total degree at most the tuple degree. The poles are excluded as well.
    terms = RVM_TERMS_PER_ROW * (1 << spec.row_log) + RVM_PUBLIC_TERMS
    logup = Fraction(2 * RVM_TUPLE_DEGREE * terms, GOLDILOCKS3.F)
    terminal = Fraction(
        p.num_queries[-1] + 2 * a.whir.log_degrees[-1] + RVM_OPENINGS, GOLDILOCKS3.F
    )
    base_union = a.union - sum(a.piop.values()) + zc + logup + gkr + terminal
    work = base_union * Fraction((1 << max(p.grinding_bits_queries)) - 1, P)
    piop = {
        "RVM-Zerocheck": zc,
        "RVM-LogUp": logup,
        **({"RVM-GKR": gkr} if one_tree else {}),
        "Terminal": terminal,
        "Work": work,
    }
    union = base_union + work
    if union > LIMIT:
        raise ValueError(f"RVM layer {spec.name} below 128 bits")
    return replace(a, piop=piop, union=union)


RVM_CHAIN = (BRIDGE_N22, SHRINK_N20, CORE_SHRINK_N19)
