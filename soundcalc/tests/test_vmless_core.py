"""Fixed-image n19 and folded n17 budgets against checked-in wires."""
from fractions import Fraction
from math import log2
from pathlib import Path

import pytest

from soundcalc_wrapper import track2, vmless_core as fixed
from soundcalc_wrapper.field import GOLDILOCKS3
from soundcalc_wrapper.profiles import LIMIT


def test_fixed_layout():
    assert (fixed.PATHS, fixed.HASH, fixed.WIRED) == (1437, 487, 1397)
    assert [lo for _, lo, _ in fixed.offsets()] == [
        0, 6381, 6527, 6602, 6730, 6830, 6903, 6978,
        7106, 7587, 7625, 8109, 8110, 8126,
    ]
    assert (fixed.CORE_ROWS, fixed.ROWS) == (8127, 2046)
    assert (fixed.POWERS, fixed.COPY_COUNT, fixed.DEGREE) == (321, 223, 320)
    assert (fixed.MERKLE, fixed.OUTER_TRANSCRIPT, fixed.CONSTRAINTS) == (498, 175, 200)
    assert (fixed.PUBLIC, fixed.CLOSING_BYTES, fixed.MAX_PROOF) == (5008, 336, 39424)
    fixtures = Path(__file__).resolve().parents[2] / "crates/stage-b-core-pcs/fixtures/vmless"
    for name in ("production", "counter", "case_a"):
        assert 0 < (fixtures / f"{name}.bin").stat().st_size <= fixed.MAX_PROOF


def test_five_layers():
    layers = fixed.compose()
    assert len(layers) == 5
    assert list(layers.items())[:3] == list(track2.compose().items())[:3]
    for terms in (fixed.core_terms(), fixed.outer_terms()):
        assert terms["final batch"] == Fraction(14, GOLDILOCKS3.F)
        assert terms["final sumcheck"] == Fraction(14, GOLDILOCKS3.F)
    assert sum(layers.values()) < LIMIT
    assert round(-log2(sum(layers.values())), 6) == 128.888265
    execution = sum(track2.execution_terms().values())
    assert round(-log2(execution), 6) == 119.397250
    assert round(-log2(execution + sum(layers.values())), 6) == 119.395246


@pytest.mark.parametrize("name, value", [
    ("ROWS", 2049), ("CORE_ROWS", 8193), ("DEGREE", 351), ("MAX_PROOF", 40000),
])
def test_limits(monkeypatch, name, value):
    monkeypatch.setattr(fixed, name, value)
    with pytest.raises(ValueError):
        fixed.compose()


def test_registry_calldata():
    assert list(fixed.wire_costs()) == [
        ("production", 38816, 39012, 640992, 1570980),
        ("counter", 38656, 38852, 638996, 1565990),
        ("case_a", 38752, 38948, 640436, 1569590),
    ]


def test_cost_gate_includes_inner_verifier():
    assert sum(fixed.core_projection().values()) == 1_220_317
    assert sum(fixed.projection().values()) == 4_400_648
    assert not fixed.passes_gate()
