"""Tests for Starkryoshka v2 Field-Native Recursion VM 4-way 128-bit BCHKS25 JBR soundness."""

from dataclasses import replace

import pytest
from soundcalc_wrapper import rvm
from soundcalc_wrapper.profiles import LIMIT


def test_rvm_4way_composition_cpu_and_gpu():
    cpu = rvm.compose_rvm(gpu=False)
    assert cpu.wrapper_union <= LIMIT
    assert cpu.e2e_union_with_130b_inner <= LIMIT
    assert cpu.wrapper_bits >= 128.80
    assert cpu.e2e_bits >= 128.25
    assert cpu.step2_perms_in_b == 1309
    assert cpu.step2_rows_in_b == 4042
    assert cpu.step2_rows_in_b <= rvm.STAGE_B_N18_ROWS

    gpu = rvm.compose_rvm(gpu=True)
    assert gpu.wrapper_union <= LIMIT
    assert gpu.e2e_union_with_130b_inner <= LIMIT
    assert gpu.wrapper_bits >= 128.45
    assert gpu.e2e_bits >= 128.00


def test_step1_fits_core_shrink_n19():
    perms, rows = rvm.verifier_cost_in_next_stage(rvm.STEP1_ADAPTER_N24)
    assert perms == 2204
    assert rows < 8192  # Leaves ~1,300+ rows for CPU + Coset-Fold in 8,192-row Shrink VM


def test_rvm_rejects_invalid_layer_specs():
    bad_k = replace(
        rvm.STEP2_SHRINK_N19,
        profile=replace(rvm.STEP2_SHRINK_N19.profile, folding_factors=[6, 6]),
    )
    with pytest.raises(ValueError):
        rvm.analyze_rvm_layer(bad_k)

    bad_odd = replace(
        rvm.STEP2_SHRINK_N19,
        profile=replace(rvm.STEP2_SHRINK_N19.profile, folding_factors=[5, 4, 4]),
    )
    with pytest.raises(ValueError):
        rvm.analyze_rvm_layer(bad_odd)
