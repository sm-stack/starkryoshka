"""Starkryoshka v2 Field-Native Recursion VM (RVM) 128-bit BCHKS25 JBR soundness analysis.

Models the wrapper chain:
1. Step 1 (Adapter RVM, extensible, n24): 64-col multiplexed AIR + LogUp bus, 2-tree 4-ary
   Poseidon2 WHIR.
2. Intermediate shrink (n20): the same machine and program shape at 2^14 rows.
3. Core shrink (immutable, n19): the same machine at 2^13 rows in one tree. A quaternary
   LogUp-GKR replaces the auxiliary table; only Stage B verifies it.
4. Immutable Stage B (n18): 1-tree Keccak-256 WHIR, verified by the immutable Tarn L1 contract.

Permutation counts are exact. The Rust test `transcript_cost_is_exact` measures them on real proofs.
"""

import math
from dataclasses import dataclass, replace
from fractions import Fraction

from . import leanvm, poseidon2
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

STAGE_B_N18_ROWS = 4096
STAGE_B_N18_COLS = 64
STAGE_B_N18_ROW_LOG = 12
STAGE_B_N18_CONSTRAINTS = 24
STAGE_B_N18_DEGREE = 8


@dataclass(frozen=True)
class RvmLayerSpec:
    """Pinned Goldilocks^3 RVM layer specification."""

    name: str
    row_log: int
    trees_r0: int
    profile: Profile


# Step 1: Adapter RVM (n24 = 2^18 x 64, 2-tree main+aux)
STEP1_ADAPTER_N24 = RvmLayerSpec(
    name="rvm_step1_n24",
    row_log=18,
    trees_r0=2,
    profile=Profile(
        log_degree=24,
        log_inv_rate=4,
        explicit_m=6,
        folding_factors=[4, 4, 4, 4],
        domain_shrink=[2, 2, 2, 1],
        num_queries=[58, 39, 30, 24],
        grinding_bits_queries=[24, 24, 22, 20],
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
        num_queries=[29, 23, 20],
        grinding_bits_queries=[24, 22, 20],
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

# Immutable Stage B n18 (4,096 x 64, 1-tree Keccak-256) — CPU (b0=10) and GPU (b0=12)
STAGE_B_N18_CPU = Profile(
    log_degree=18,
    log_inv_rate=10,
    explicit_m=8,
    folding_factors=[5, 5],
    domain_shrink=[1, 1],
    num_queries=[25, 18],
    grinding_bits_queries=[26, 24],
    hash_size_bits=256,
    insecure_test_only=False,
)

STAGE_B_N18_GPU = Profile(
    log_degree=18,
    log_inv_rate=12,
    explicit_m=4,
    folding_factors=[5, 5],
    domain_shrink=[1, 1],
    num_queries=[21, 16],
    grinding_bits_queries=[26, 24],
    hash_size_bits=256,
    insecure_test_only=False,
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
        total += trees * q * (-(-lanes // 12) + (dom - k) // 2)
        dom -= sh
    return total


def verifier_permutations(spec: RvmLayerSpec) -> int:
    """All Poseidon2 permutations needed to verify `spec` in a circuit."""
    return transcript_permutations(spec) + merkle_permutations(spec)


def stage_b_rows(spec: RvmLayerSpec) -> int:
    """Stage B rows: three per permutation and a pair per query and work check."""
    p = spec.profile
    return 3 * verifier_permutations(spec) + 2 * (sum(p.num_queries) + len(p.num_queries))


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


def analyze_stage_b_n18(p: Profile) -> Analysis:
    """Analyze immutable Stage B n18 (4,096 x 64, 1-tree Keccak-256) under BCHKS25 JBR."""
    verify_field()
    if (
        p.insecure_test_only is not False
        or p.log_degree != STAGE_B_N18_ROW_LOG + RVM_COL_LOG
        or p.folding_factors != [5, 5]
        or p.domain_shrink != [1, 1]
    ):
        raise ValueError("invalid Stage B n18 profile")
    a = analyze(p, batch_size=1, row_log=STAGE_B_N18_ROW_LOG, algebraic=False)
    zc = Fraction(
        (STAGE_B_N18_CONSTRAINTS - 1)
        + STAGE_B_N18_ROW_LOG
        + STAGE_B_N18_DEGREE * STAGE_B_N18_ROW_LOG,
        GOLDILOCKS3.F,
    )
    terminal = Fraction(p.num_queries[-1] + 2 * a.whir.log_degrees[-1], GOLDILOCKS3.F)
    union = a.union - sum(a.piop.values()) + zc + terminal
    if union > LIMIT:
        raise ValueError("Stage B n18 below 128 bits")
    return replace(a, piop={"StageB-Zerocheck": zc, "Terminal": terminal}, union=union)


@dataclass(frozen=True)
class RvmComposition:
    """Composed soundness and Stage B budget of the whole wrapper chain."""

    layers: tuple[Analysis, ...]
    stage_b: Analysis
    stage_b_permutations: int
    stage_b_rows: int
    wrapper_union: Fraction
    e2e_union_with_130b_inner: Fraction

    @property
    def wrapper_bits(self) -> float:
        return -math.log2(self.wrapper_union)

    @property
    def e2e_bits(self) -> float:
        return -math.log2(self.e2e_union_with_130b_inner)


RVM_CHAIN = (STEP1_ADAPTER_N24, SHRINK_N20, CORE_SHRINK_N19)


def compose_rvm(*, gpu: bool = False) -> RvmComposition:
    """Compose adapter (n24) -> shrink (n20) -> core shrink (n19) -> immutable Stage B (n18)."""
    layers = tuple(analyze_rvm_layer(spec) for spec in RVM_CHAIN)
    sb = analyze_stage_b_n18(STAGE_B_N18_GPU if gpu else STAGE_B_N18_CPU)

    # Permutations alone must leave rows for the rest of the verifier.
    for inner, outer in zip(RVM_CHAIN, RVM_CHAIN[1:]):
        if 3 * verifier_permutations(inner) >= 1 << outer.row_log:
            raise ValueError(f"{inner.name} does not fit {outer.name}")
    rows = stage_b_rows(CORE_SHRINK_N19)
    if rows > STAGE_B_N18_ROWS:
        raise ValueError(f"core shrink exceeds Stage B n18 rows: {rows} > {STAGE_B_N18_ROWS}")

    wrapper_union = sum((a.union for a in layers), sb.union)
    if wrapper_union > LIMIT:
        raise ValueError("RVM wrapper union below 128 bits")

    inner = Fraction(1, 1 << 130) * leanvm.case_a_work_inflation()
    e2e = wrapper_union + inner
    if e2e > LIMIT:
        raise ValueError("RVM end-to-end union below 128 bits")

    return RvmComposition(
        layers=layers,
        stage_b=sb,
        stage_b_permutations=verifier_permutations(CORE_SHRINK_N19),
        stage_b_rows=rows,
        wrapper_union=wrapper_union,
        e2e_union_with_130b_inner=e2e,
    )
