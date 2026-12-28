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
    assert list(layers.items())[:3] == list(track2.prefix().items())
    for terms in (fixed.core_terms(), fixed.outer_terms()):
        assert terms["final batch"] == Fraction(14, GOLDILOCKS3.F)
        assert terms["final sumcheck"] == Fraction(14, GOLDILOCKS3.F)
    assert all(error <= LIMIT / 8 for name, error in layers.items() if name != "Stage B n17")
    assert layers["Stage B n17"] <= LIMIT
    assert 2 * sum(layers.values())**2 <= LIMIT**2
    assert round(-log2(layers["fixed circuit n19"]), 6) == 131.088369
    assert round(-log2(layers["Stage B n17"]), 6) == 129.696427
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


@pytest.mark.parametrize("name", [
    "leanVM AIR n26 including bytecode opening", "bridge n24", "shrink n20", "fixed circuit n19",
])
def test_chain_layer_budget_even_when_union_passes(monkeypatch, name):
    layers = fixed.compose()
    layers[name] = LIMIT * Fraction(9, 64)
    assert 2 * sum(layers.values())**2 <= LIMIT**2
    monkeypatch.setattr(track2, "prefix", lambda: dict(list(layers.items())[:3]))
    monkeypatch.setattr(fixed, "core_terms", lambda: {"core": layers["fixed circuit n19"]})
    with pytest.raises(ValueError, match=f"{name} below 131 bits"):
        fixed.compose()


def test_stage_b_standalone_budget(monkeypatch):
    monkeypatch.setattr(fixed, "outer_terms", lambda: {"outer": LIMIT * 2})
    with pytest.raises(ValueError, match="Stage B n17 below 128 bits"):
        fixed.compose()


def test_exact_union_cutoff(monkeypatch):
    # Straddle 1/sqrt(2) while satisfying every individual layer budget.
    layers = fixed.compose()
    del layers["Stage B n17"]
    chain = sum(layers.values())
    below = LIMIT * Fraction(707106, 10**6)
    above = LIMIT * Fraction(707107, 10**6)
    assert 2 * below**2 < LIMIT**2 < 2 * above**2
    monkeypatch.setattr(fixed, "outer_terms", lambda: {"outer": below - chain})
    assert sum(fixed.compose().values()) == below
    monkeypatch.setattr(fixed, "outer_terms", lambda: {"outer": above - chain})
    with pytest.raises(ValueError, match="wrapper below 128.5 bits"):
        fixed.compose()
