"""Starkryoshka v2 Field-Native Recursion VM (RVM) 128-bit BCHKS25 JBR soundness analysis.

Models the permanent three-layer wrapper chain:
1. Step 1 (Adapter RVM, extensible): 64-col multiplexed AIR + LogUp Bus + pluggable precompiles
   (e.g. GF(2^64) 32-query/row chip for leanVM Case A), 2-tree batched 4-ary Poseidon2 WHIR.
2. Step 2 (Core Shrink RVM, immutable n19 = 8,192 x 64): CPU + LogUp RAM + ROM + Poseidon2 +
   WHIR Coset-Fold, 2-tree batched 4-ary Poseidon2 WHIR (k=[4,4,4], 1,309 Poseidon2 perms).
3. Step 3 (Immutable Stage B n18 = 4,096 x 64): 1-tree Keccak-256 WHIR -> Immutable Tarn L1.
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
RVM_CONSTRAINTS = 85  # 64 shared chip powers and 21 of the lookup argument
RVM_TERMS_PER_ROW = 36
RVM_PUBLIC_TERMS = 9
RVM_TUPLE_DEGREE = 26  # Largest power of beta in a bus tuple
RVM_OPENINGS = 84  # Per table, batched by powers of eta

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


# Step 1: Adapter RVM (n24 = 2^18 x 64, 2-tree main+aux, 135.64b JBR)
STEP1_ADAPTER_N24 = RvmLayerSpec(
    name="rvm_step1_n24",
    row_log=18,
    trees_r0=2,
    profile=Profile(
        log_degree=24,
        log_inv_rate=8,
        explicit_m=2,
        folding_factors=[4, 4, 4, 4],
        domain_shrink=[2, 2, 2, 1],
        num_queries=[32, 26, 22, 18],
        grinding_bits_queries=[22, 18, 16, 16],
        hash_size_bits=256,
        insecure_test_only=False,
    ),
)

# Step 2: Immutable Core Shrink RVM (n19 = 8,192 x 64, 2-tree main+aux, k=[4,4,4], 131.19b JBR)
STEP2_SHRINK_N19 = RvmLayerSpec(
    name="rvm_step2_shrink_n19",
    row_log=13,
    trees_r0=2,
    profile=Profile(
        log_degree=19,
        log_inv_rate=11,
        explicit_m=4,
        folding_factors=[4, 4, 4],
        domain_shrink=[2, 2, 1],
        num_queries=[23, 18, 15],
        grinding_bits_queries=[26, 24, 22],
        hash_size_bits=256,
        insecure_test_only=False,
    ),
)

# Step 3: Immutable Stage B n18 (4,096 x 64, 1-tree Keccak-256) — CPU (b0=10) and GPU (b0=12)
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


def verifier_cost_in_next_stage(spec: RvmLayerSpec) -> tuple[int, int]:
    """Return `(poseidon2_perms, next_stage_rows)` to verify `spec` inside a 64-col Goldilocks stage."""
    p = spec.profile
    dom = p.log_degree + p.log_inv_rate
    heights: list[int] = []
    for k, sh in zip(p.folding_factors, p.domain_shrink):
        h = dom - k
        if h % 2 != 0:
            raise ValueError("4-ary algebraic Merkle height must be even")
        heights.append(h)
        dom -= sh
    leaf_blocks = [((1 << p.folding_factors[0]) + 11) // 12] + [
        (3 * (1 << k) + 11) // 12 for k in p.folding_factors[1:]
    ]
    p_r0 = spec.trees_r0 * p.num_queries[0] * (leaf_blocks[0] + heights[0] // 2)
    p_rest = sum(
        q * (lb + h // 2)
        for q, lb, h in zip(p.num_queries[1:], leaf_blocks[1:], heights[1:])
    )
    nt = 80 + 2 * spec.row_log
    perms = nt + p_r0 + p_rest
    fold_rows = sum(
        q * (2 if i > 0 and k == 5 else 1)
        for i, (q, k) in enumerate(zip(p.num_queries, p.folding_factors))
    )
    term_rows = sum(p.num_queries) + len(p.num_queries)
    return perms, 3 * perms + fold_rows + term_rows


def analyze_rvm_layer(spec: RvmLayerSpec) -> Analysis:
    """Analyze a Goldilocks^3 RVM layer (Step 1 or Step 2) under BCHKS25 JBR."""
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

    # Both tables are opened together, so round zero pays for their batching.
    a = analyze(p, batch_size=spec.trees_r0, row_log=spec.row_log, algebraic=True)
    zc = Fraction(
        (RVM_CONSTRAINTS - 1) + spec.row_log + RVM_DEGREE * spec.row_log,
        GOLDILOCKS3.F,
    )
    # A false multiset equation has at most `terms` poles gamma = T(beta).
    # Clearing them leaves a nonzero polynomial of that many factors, each of
    # total degree at most the tuple degree. The poles are excluded as well.
    terms = RVM_TERMS_PER_ROW * (1 << spec.row_log) + RVM_PUBLIC_TERMS
    logup = Fraction(2 * RVM_TUPLE_DEGREE * terms, GOLDILOCKS3.F)
    terminal = Fraction(
        p.num_queries[-1] + 2 * a.whir.log_degrees[-1] + RVM_OPENINGS, GOLDILOCKS3.F
    )
    base_union = a.union - sum(a.piop.values()) + zc + logup + terminal
    work = base_union * Fraction((1 << max(p.grinding_bits_queries)) - 1, P)
    piop = {
        "RVM-Zerocheck": zc,
        "RVM-LogUp": logup,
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
    """Composed soundness and row-budget certification for Starkryoshka v2."""

    step1: Analysis
    step2: Analysis
    stage_b: Analysis
    step2_perms_in_b: int
    step2_rows_in_b: int
    wrapper_union: Fraction
    e2e_union_with_130b_inner: Fraction

    @property
    def wrapper_bits(self) -> float:
        return -math.log2(self.wrapper_union)

    @property
    def e2e_bits(self) -> float:
        return -math.log2(self.e2e_union_with_130b_inner)


def compose_rvm(*, gpu: bool = False) -> RvmComposition:
    """Compose Step 1 (n24) -> Step 2 Shrink (n19) -> Immutable Stage B (n18)."""
    s1 = analyze_rvm_layer(STEP1_ADAPTER_N24)
    s2 = analyze_rvm_layer(STEP2_SHRINK_N19)
    sb = analyze_stage_b_n18(STAGE_B_N18_GPU if gpu else STAGE_B_N18_CPU)

    perms_b, rows_b = verifier_cost_in_next_stage(STEP2_SHRINK_N19)
    if rows_b > STAGE_B_N18_ROWS:
        raise ValueError(f"Step 2 shrink exceeds Stage B n18 rows: {rows_b} > {STAGE_B_N18_ROWS}")

    wrapper_union = s1.union + s2.union + sb.union
    if wrapper_union > LIMIT:
        raise ValueError("3-way RVM wrapper union below 128 bits")

    inner = Fraction(1, 1 << 130) * leanvm.case_a_work_inflation()
    e2e = wrapper_union + inner
    if e2e > LIMIT:
        raise ValueError("4-way RVM E2E union below 128 bits")

    return RvmComposition(
        step1=s1,
        step2=s2,
        stage_b=sb,
        step2_perms_in_b=perms_b,
        step2_rows_in_b=rows_b,
        wrapper_union=wrapper_union,
        e2e_union_with_130b_inner=e2e,
    )
