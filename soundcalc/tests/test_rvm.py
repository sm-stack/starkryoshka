"""Tests for the composed soundness and exact verifier cost of the recursion VM chain."""

from dataclasses import replace

import pytest
from soundcalc_wrapper import rvm
from soundcalc_wrapper.profiles import LIMIT


@pytest.mark.parametrize(("gpu", "wrapper", "e2e"), [(False, 128.84, 128.31), (True, 128.50, 128.06)])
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
        (rvm.STEP1_ADAPTER_N24, 254, 2941),
        (rvm.SHRINK_N20, 199, 1437),
        (rvm.CORE_SHRINK_N19, 241, 1032),
    ],
)
def test_verifier_permutations(spec, transcript, merkle):
    # `transcript_cost_is_exact` in crates/rvm pins the same transcript counts on real proofs.
    assert rvm.transcript_permutations(spec) == transcript
    assert rvm.merkle_permutations(spec) == merkle


def test_core_shrink_fits_stage_b():
    chain = rvm.compose_rvm()
    assert chain.stage_b_permutations == 1273
    assert chain.stage_b_rows == 3905 <= rvm.STAGE_B_N18_ROWS


def test_first_core_schedule_overflows_stage_b():
    # The first draft of the rate 2^-11 schedule relied on an estimate of 106 transcript
    # permutations.
    profile = replace(
        rvm.CORE_SHRINK_N19.profile,
        log_inv_rate=11,
        explicit_m=4,
        folding_factors=[4, 4, 4],
        domain_shrink=[2, 2, 1],
        num_queries=[23, 18, 15],
        grinding_bits_queries=[26, 24, 22],
    )
    draft = replace(rvm.CORE_SHRINK_N19, profile=profile)
    assert rvm.transcript_permutations(draft) == 155
    assert rvm.stage_b_rows(draft) > rvm.STAGE_B_N18_ROWS


def test_two_tree_rate_2_8_core_overflows_stage_b():
    # Rate 2^-8 needs one tree: with the auxiliary tree its Merkle paths exceed Stage B.
    profile = replace(rvm.CORE_SHRINK_N19.profile, log_inv_rate=8, explicit_m=8,
                      num_queries=[29, 21], grinding_bits_queries=[20, 20])
    assert rvm.stage_b_rows(replace(rvm.CORE_SHRINK_N19, profile=profile)) > rvm.STAGE_B_N18_ROWS


@pytest.mark.parametrize("folds", [[6, 6], [5, 4, 4]])
def test_rejects_invalid_layer_specs(folds):
    profile = replace(rvm.CORE_SHRINK_N19.profile, folding_factors=folds)
    with pytest.raises(ValueError):
        rvm.analyze_rvm_layer(replace(rvm.CORE_SHRINK_N19, profile=profile))
