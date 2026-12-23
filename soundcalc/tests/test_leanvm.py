"""Phase 2A leanVM Case A soundness and composition tests."""

from dataclasses import replace
from fractions import Fraction

import pytest
from soundcalc_wrapper import leanvm
from soundcalc_wrapper.field import GOLDILOCKS3
from soundcalc_wrapper.profiles import LIMIT


def test_case_a_work_inflation():
    factor = leanvm.case_a_work_inflation(17)
    assert factor > 1
    assert factor - 1 < Fraction(1, 2**46)
    with pytest.raises(ValueError):
        leanvm.case_a_work_inflation(0)
    with pytest.raises(ValueError):
        leanvm.case_a_work_inflation(33)


@pytest.mark.parametrize(
    "spec,min_wrapper_bits,min_e2e_bits",
    [
        (leanvm.PROFILES[0], 129.35, 128.60),
        (leanvm.PROFILES[1], 129.30, 128.60),
        (leanvm.PROFILES[2], 129.40, 128.65),
        (leanvm.PROFILES[3], 129.40, 128.65),
    ],
)
def test_leanvm_stage_a_and_composition(spec, min_wrapper_bits, min_e2e_bits):
    comp = leanvm.compose_leanvm(spec)
    assert comp.stage_a.union <= LIMIT
    assert comp.wrapper_union <= LIMIT
    assert comp.end_to_end_union_with_130b_inner <= LIMIT
    assert comp.wrapper_bits >= min_wrapper_bits
    assert comp.end_to_end_bits >= min_e2e_bits
    assert set(comp.stage_a.piop) == {"AIR-Zerocheck", "AIR-LogUp", "Terminal", "Work"}
    assert comp.stage_a.piop["AIR-LogUp"] == Fraction(
        10 * (1 << spec.row_log), GOLDILOCKS3.F
    )
    # GPU outer schedule also composes cleanly above 128 bits.
    gpu_comp = leanvm.compose_leanvm(spec, gpu=True)
    assert gpu_comp.wrapper_union <= LIMIT
    assert gpu_comp.end_to_end_union_with_130b_inner <= LIMIT


def test_leanvm_rejects_invalid_profiles():
    base = leanvm.PROFILES[0]
    # Exceeds Goldilocks 32 two-adicity (24 + 9 = 33 > 32)
    too_wide = replace(
        leanvm.PROFILES[3],
        profile=replace(leanvm.PROFILES[3].profile, log_inv_rate=9),
    )
    with pytest.raises(ValueError):
        leanvm.stage_a_leanvm(too_wide)
    # Odd 4-ary Merkle height rejected (21 + 9 - 5 = 25 is odd)
    odd_height = replace(
        base,
        profile=replace(base.profile, folding_factors=[5, 5, 4]),
    )
    with pytest.raises(ValueError):
        leanvm.stage_a_leanvm(odd_height)
    # Odd work bits rejected
    odd_work = replace(
        base,
        profile=replace(base.profile, grinding_bits_queries=[17, 16, 16]),
    )
    with pytest.raises(ValueError):
        leanvm.stage_a_leanvm(odd_work)
    # Test-only profile rejected
    test_only = replace(
        base,
        profile=replace(base.profile, insecure_test_only=True),
    )
    with pytest.raises(ValueError):
        leanvm.stage_a_leanvm(test_only)
