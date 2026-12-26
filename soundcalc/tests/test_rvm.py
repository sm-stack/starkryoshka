"""Tests for the composed soundness and exact verifier cost of the recursion VM chain."""

from dataclasses import replace

import pytest
from soundcalc_wrapper import rvm
from soundcalc_wrapper.profiles import LIMIT


@pytest.mark.parametrize(("gpu", "wrapper", "e2e"), [(False, 128.86, 128.32), (True, 128.51, 128.07)])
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
        (rvm.CORE_SHRINK_N19, 321, 784),
    ],
)
def test_verifier_permutations(spec, transcript, merkle):
    # `transcript_cost_is_exact` in crates/rvm pins the same transcript counts on real proofs.
    assert rvm.transcript_permutations(spec) == transcript
    assert rvm.merkle_permutations(spec) == merkle


def test_core_shrink_fits_stage_b():
    chain = rvm.compose_rvm()
    assert chain.stage_b_permutations == 1105
    assert chain.stage_b_rows == 3419 <= rvm.STAGE_B_N18_ROWS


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
    draft = replace(rvm.CORE_SHRINK_N19, profile=profile, trees_r0=2)
    assert rvm.transcript_permutations(draft) == 155
    assert rvm.stage_b_rows(draft) > rvm.STAGE_B_N18_ROWS


def test_two_tree_rate_2_8_core_overflows_stage_b():
    # Rate 2^-8 needs one tree: with the auxiliary tree its Merkle paths exceed Stage B.
    assert rvm.stage_b_rows(replace(rvm.CORE_SHRINK_N19, trees_r0=2)) > rvm.STAGE_B_N18_ROWS


def test_the_lookup_argument_is_charged_in_one_tree_machines_only():
    core = rvm.analyze_rvm_layer(rvm.CORE_SHRINK_N19)
    assert rvm.gkr_layers(rvm.CORE_SHRINK_N19) == 8
    # 72 rounds of degree four and nine moves to a random child.
    assert core.piop["RVM-GKR"] == rvm.Fraction(72 * 4 + 9 * 3, rvm.GOLDILOCKS3.F)
    assert "RVM-GKR" not in rvm.analyze_rvm_layer(rvm.SHRINK_N20).piop
    # The binary height of the quaternary tree must be even.
    with pytest.raises(ValueError, match="even height"):
        rvm.gkr_layers(replace(rvm.SHRINK_N20, trees_r0=1))


@pytest.mark.parametrize("folds", [[6, 6], [5, 4, 4]])
def test_rejects_invalid_layer_specs(folds):
    profile = replace(rvm.CORE_SHRINK_N19.profile, folding_factors=folds)
    with pytest.raises(ValueError):
        rvm.analyze_rvm_layer(replace(rvm.CORE_SHRINK_N19, profile=profile))
