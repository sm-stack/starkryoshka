"""Tests for the composed soundness and exact verifier cost of the recursion VM chain."""

from dataclasses import replace

import pytest
from soundcalc_wrapper import rvm


@pytest.mark.parametrize(
    ("spec", "transcript", "merkle"),
    [
        (rvm.BRIDGE_N22, 202, 2798),
        (rvm.SHRINK_N20, 199, 1437),
        (rvm.CORE_SHRINK_N19, 321, 784),
    ],
)
def test_verifier_permutations(spec, transcript, merkle):
    # `transcript_cost_is_exact` in crates/rvm pins the same transcript counts on real proofs.
    assert rvm.transcript_permutations(spec) == transcript
    assert rvm.merkle_permutations(spec) == merkle


def test_bridge_and_shrink_schedules():
    bridge = rvm.BRIDGE_N22.profile
    assert (bridge.log_degree, bridge.log_inv_rate, bridge.explicit_m) == (22, 4, 17)
    assert bridge.num_queries == [60, 40, 30, 24]
    assert bridge.grinding_bits_queries == [18] * 4
    shrink = rvm.SHRINK_N20.profile
    assert (shrink.log_degree, shrink.log_inv_rate, shrink.explicit_m) == (20, 8, 6)
    assert shrink.num_queries == [29, 23, 20]
    assert shrink.grinding_bits_queries == [24, 22, 20]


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
