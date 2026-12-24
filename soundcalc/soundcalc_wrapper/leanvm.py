"""Phase 2A leanVM Case A soundness and sizing analysis under BCHKS25 JBR.

Tracks:
1. Case A inner leanVM proof (GF(2^192) binary WHIR + Bus GKR with Goldilocks Poseidon2
   outer Merkle and Fiat-Shamir, work factor 2^-w * (1 + (2^w - 1)/p_GL)).
2. Stage A Goldilocks^3 Plonkish AIR-LogUp + WHIR verifying the Case A leanVM trace
   (row_log in {16, 17, 18}, 64 columns, degree-3 pairwise-batched LogUp).
3. Composition with the existing Stage B n17 Keccak-256 L1 wrapper (>= 128 bits JBR).
"""

import math
from dataclasses import dataclass, replace
from fractions import Fraction

from . import poseidon2, stages
from .field import GOLDILOCKS3, P, verify_field
from .profiles import LIMIT, Analysis, Profile, analyze

LEANVM_UPSTREAM_REV = "521e2b2"
LEANVM_EXTENSION_ORDER = 1 << 192
LEANVM_GRINDING_BITS = 17
AIR_LOGUP_CONSTRAINTS = 12
AIR_LOGUP_DEGREE = 3  # degree-3 pairwise inverse (max constraint degree in row variable)
AIR_LOGUP_DENOMS_PER_ROW = 18  # 16 queries + 2 table entries (zero selector columns)
STAGE_A_COLS = 32
STAGE_A_COL_LOG = 5


@dataclass(frozen=True)
class LeanVmStageAProfile:
    """Pinned Stage A Goldilocks^3 AIR-LogUp + WHIR schedule for leanVM Case A."""

    name: str
    row_log: int
    profile: Profile


# Verified Goldilocks^3 Stage A schedules (b0 + log_degree <= 32 two-adicity,
# even 4-ary Merkle heights at every WHIR level, final_degree <= 8, max q <= 32, m = 2).
PROFILES = (
    LeanVmStageAProfile(
        name="leanvm_r16_n21",
        row_log=16,
        profile=Profile(
            log_degree=21,
            log_inv_rate=9,
            explicit_m=2,
            folding_factors=[4, 5, 4],
            domain_shrink=[1, 1, 1],
            num_queries=[31, 22, 17],
            grinding_bits_queries=[18, 16, 16],
            hash_size_bits=256,
            insecure_test_only=False,
        ),
    ),
    LeanVmStageAProfile(
        name="leanvm_r17_n22",
        row_log=17,
        profile=Profile(
            log_degree=22,
            log_inv_rate=9,
            explicit_m=2,
            folding_factors=[5, 4, 5],
            domain_shrink=[1, 1, 1],
            num_queries=[30, 22, 16],
            grinding_bits_queries=[18, 16, 16],
            hash_size_bits=256,
            insecure_test_only=False,
        ),
    ),
    LeanVmStageAProfile(
        name="leanvm_r18_n23",
        row_log=18,
        profile=Profile(
            log_degree=23,
            log_inv_rate=8,
            explicit_m=2,
            folding_factors=[5, 5, 5],
            domain_shrink=[2, 2, 1],
            num_queries=[32, 24, 19],
            grinding_bits_queries=[20, 18, 16],
            hash_size_bits=256,
            insecure_test_only=False,
        ),
    ),
    LeanVmStageAProfile(
        name="leanvm_r19_n24",
        row_log=19,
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
    ),
)


def case_a_work_inflation(bits: int = LEANVM_GRINDING_BITS) -> Fraction:
    """Exact work-check probability inflation 1 + (2^w - 1) / p_GL for even-dividing 2^w | (p_GL - 1)."""
    if not 0 < bits <= 32:
        raise ValueError("work bits must divide p_GL - 1 (1..=32)")
    return Fraction(1) + Fraction((1 << bits) - 1, P)


def stage_a_leanvm(spec: LeanVmStageAProfile) -> Analysis:
    """Analyze a Goldilocks^3 Plonkish AIR-LogUp + WHIR Stage A profile for leanVM Case A."""
    verify_field()
    poseidon2.verify()
    p = spec.profile
    if (
        p.insecure_test_only is not False
        or p.log_degree != spec.row_log + STAGE_A_COL_LOG
        or p.log_degree + p.log_inv_rate > 32
        or any(w <= 0 or w % 2 or w > 26 for w in p.grinding_bits_queries)
    ):
        raise ValueError("invalid leanVM Stage A profile")
    dom = p.log_degree + p.log_inv_rate
    for k, d in zip(p.folding_factors, p.domain_shrink):
        if (dom - k) % 2 != 0:
            raise ValueError("algebraic 4-ary Merkle height must be even")
        dom -= d

    a = analyze(p, batch_size=1, row_log=spec.row_log, algebraic=True)
    # Replace default PIOP with AIR-LogUp Zerocheck, rational identity, terminal, and work inflation.
    zerocheck = Fraction(
        (AIR_LOGUP_CONSTRAINTS - 1) + spec.row_log + AIR_LOGUP_DEGREE * spec.row_log,
        GOLDILOCKS3.F,
    )
    logup_air = Fraction(
        AIR_LOGUP_DENOMS_PER_ROW * (1 << spec.row_log),
        GOLDILOCKS3.F,
    )
    terminal = Fraction(
        p.num_queries[-1] + 2 * a.whir.log_degrees[-1],
        GOLDILOCKS3.F,
    )
    base_union = a.union - sum(a.piop.values()) + zerocheck + logup_air + terminal
    work = base_union * Fraction((1 << max(p.grinding_bits_queries)) - 1, P)
    piop = {
        "AIR-Zerocheck": zerocheck,
        "AIR-LogUp": logup_air,
        "Terminal": terminal,
        "Work": work,
    }
    union = base_union + work
    if union > LIMIT:
        raise ValueError("leanVM Stage A below 128 bits")
    return replace(a, piop=piop, union=union)


@dataclass(frozen=True)
class LeanVmComposition:
    """Composed soundness of Stage A (leanVM AIR-LogUp) + Stage B (L1 Keccak) + optional inner."""

    spec: LeanVmStageAProfile
    stage_a: Analysis
    stage_b: Analysis
    wrapper_union: Fraction
    end_to_end_union_with_130b_inner: Fraction

    @property
    def wrapper_bits(self) -> float:
        return -math.log2(self.wrapper_union)

    @property
    def end_to_end_bits(self) -> float:
        return -math.log2(self.end_to_end_union_with_130b_inner)


def compose_leanvm(spec: LeanVmStageAProfile, *, gpu: bool = False) -> LeanVmComposition:
    """Compose leanVM Stage A with the pinned Stage B Keccak-256 L1 schedule."""
    _, cpu_b = stages.profiles()
    b_profile = stages.gpu_profiles()[0] if gpu else cpu_b
    outer = stages.stage_b(b_profile, gpu=gpu)
    inner_a = stage_a_leanvm(spec)
    wrapper_union = inner_a.union + outer.union
    if wrapper_union > LIMIT:
        raise ValueError("leanVM wrapper union below 128 bits")
    # 3-way union assuming a 130-bit inner leanVM Case A schedule (upstream +1 query/level)
    # inflated by the exact Goldilocks Poseidon2 work factor.
    inner_leanvm = Fraction(1, 1 << 130) * case_a_work_inflation()
    e2e = wrapper_union + inner_leanvm
    if e2e > LIMIT:
        raise ValueError("leanVM 3-way end-to-end union below 128 bits")
    return LeanVmComposition(
        spec=spec,
        stage_a=inner_a,
        stage_b=outer,
        wrapper_union=wrapper_union,
        end_to_end_union_with_130b_inner=e2e,
    )
