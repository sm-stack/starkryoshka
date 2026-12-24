"""Tests for the composed soundness and exact verifier cost of the recursion VM chain."""

from dataclasses import replace

import pytest
from soundcalc_wrapper import rvm
from soundcalc_wrapper.profiles import LIMIT


@pytest.mark.parametrize(("gpu", "wrapper", "e2e"), [(False, 128.87, 128.33), (True, 128.53, 128.08)])
def test_chain_is_128_bit_secure(gpu, wrapper, e2e):
    chain = rvm.compose_rvm(gpu=gpu)
    assert len(chain.layers) == 3
    assert chain.wrapper_union < chain.e2e_union_with_130b_inner <= LIMIT
    assert chain.wrapper_bits >= wrapper
    assert chain.e2e_bits >= e2e
    # Every layer is charged.
    total = sum(a.union for a in chain.layers) + chain.stage_b.union
    assert chain.wrapper_union == total


@pytest.mark.parametrize(
    ("spec", "transcript", "merkle"),
    [
        (rvm.STEP1_ADAPTER_N24, 236, 2088),
        (rvm.SHRINK_N20, 199, 1234),
        (rvm.CORE_SHRINK_N19, 163, 1127),
    ],
)
def test_verifier_permutations(spec, transcript, merkle):
    # `transcript_cost_is_exact` in crates/rvm pins the same transcript counts on real proofs.
    assert rvm.transcript_permutations(spec) == transcript
    assert rvm.merkle_permutations(spec) == merkle


def test_core_shrink_fits_stage_b():
    chain = rvm.compose_rvm()
    assert chain.stage_b_permutations == 1290
    assert chain.stage_b_rows == 3982 <= rvm.STAGE_B_N18_ROWS


def test_first_core_schedule_overflows_stage_b():
    # The first draft of this schedule relied on an estimate of 106 transcript permutations.
    profile = replace(
        rvm.CORE_SHRINK_N19.profile,
        explicit_m=4,
        num_queries=[23, 18, 15],
        grinding_bits_queries=[26, 24, 22],
    )
    draft = replace(rvm.CORE_SHRINK_N19, profile=profile)
    assert rvm.transcript_permutations(draft) == 163
    assert 3 * rvm.verifier_permutations(draft) > rvm.STAGE_B_N18_ROWS


@pytest.mark.parametrize("folds", [[6, 6], [5, 4, 4]])
def test_rejects_invalid_layer_specs(folds):
    profile = replace(rvm.CORE_SHRINK_N19.profile, folding_factors=folds)
    with pytest.raises(ValueError):
        rvm.analyze_rvm_layer(replace(rvm.CORE_SHRINK_N19, profile=profile))
