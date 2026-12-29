"""Fixed-image n19 and folded n17 budgets against checked-in wires."""
import json
from fractions import Fraction
from math import log2
from pathlib import Path

import pytest

from soundcalc_wrapper import rvm, track2, track3, track4, vmless_core as fixed
from soundcalc_wrapper.field import GOLDILOCKS3
from soundcalc_wrapper.profiles import LIMIT


def test_fixed_layout():
    assert (fixed.PATHS, fixed.HASH, fixed.WIRED) == (1434, 483, 1385)
    assert [lo for _, lo, _ in fixed.offsets()] == [
        0, 6366, 6518, 6596, 6729, 6830, 6906, 6984,
        7117, 7611, 7649, 8096, 8097, 8113,
    ]
    assert (fixed.CORE_ROWS, fixed.ROWS) == (8114, 2046)
    assert (fixed.POWERS, fixed.COPY_COUNT, fixed.DEGREE) == (321, 223, 320)
    assert (fixed.MERKLE, fixed.OUTER_TRANSCRIPT, fixed.CONSTRAINTS) == (498, 175, 200)
    assert (fixed.PUBLIC, fixed.CLOSING_BYTES, fixed.MAX_PROOF) == (5008, 336, 39424)
    fixtures = Path(__file__).resolve().parents[2] / "crates/stage-b-core-pcs/fixtures/vmless"
    for name in ("production", "counter", "leanvm", "leanpcs", "gkr_keccak"):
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
    assert 2 * sum(layers.values()) <= LIMIT
    assert round(-log2(layers["fixed circuit n19"]), 6) == 131.088369
    assert round(-log2(layers["Stage B n17"]), 6) == 129.696427
    assert round(-log2(sum(layers.values())), 6) == 129.107171
    execution = sum(track2.execution_terms().values())
    assert round(-log2(execution), 6) == 119.397250
    assert round(-log2(execution + sum(layers.values())), 6) == 119.395528


@pytest.mark.parametrize("name, value", [
    ("ROWS", 2049), ("CORE_ROWS", 8193), ("DEGREE", 351), ("MAX_PROOF", 39425),
])
def test_limits(monkeypatch, name, value):
    monkeypatch.setattr(fixed, name, value)
    with pytest.raises(ValueError):
        fixed.compose()


def test_release_schedules():
    profiles = {
        "air_n25": track2.N25,
        "air_n26": track2.N26,
        "zisk_n22": track3.N22,
        "bridge_n22": rvm.BRIDGE_N22.profile,
        "shrink_n20": rvm.SHRINK_N20.profile,
    }
    assert release()["whir"] == {
        name: dict(log_inv_rate=p.log_inv_rate, explicit_m=p.explicit_m,
                   queries=p.num_queries, work=p.grinding_bits_queries)
        for name, p in profiles.items()
    }


def release():
    path = Path(__file__).resolve().parents[2] / "tarn/stage-b-vmless/MANIFEST.json"
    return json.loads(path.read_text())["qualification"]


def test_release_measurements():
    report = release()
    assert report["max_wire_bytes"] == fixed.MAX_PROOF
    for name, compose in (("leanvm", fixed.compose), ("zisk", track3.compose), ("sp1", track4.compose)):
        layers = compose()
        layers["wrapper"] = sum(layers.values())
        assert report["interactive_bits"][name] == {k: round(-log2(x), 9) for k, x in layers.items()}
    rows = list(fixed.wire_costs())
    assert len(rows) == 7
    # The frozen Stage B manifest predates membership and has no cold
    # receipt for the n25 guest. Check the supplemental replay separately.
    fixtures = Path(__file__).resolve().parents[2] / "crates/stage-b-core-pcs/fixtures"
    replay = json.loads((fixtures / "osaka.json").read_text())
    for name, proof, calldata, intrinsic, floor in rows:
        measured = replay[name]
        for key, value in report["cold_osaka"].get(name, {}).items():
            if value is not None:
                assert measured[key] == value
        assert (proof, calldata, intrinsic) == (
            measured["proof"], measured["calldata"], measured["intrinsic"]
        )
        assert floor == 21000 + (intrinsic - 21000) * 10 // 4
        assert measured["execution"] is not None and measured["receipt"] is not None, (
            f"{name} needs a cold Osaka receipt from the pinned runtimes"
        )
        assert measured["execution"] + intrinsic == measured["receipt"] < 4_600_000


@pytest.mark.parametrize("name", [
    "leanVM AIR n25 including bytecode opening", "bridge n22", "shrink n20", "fixed circuit n19",
])
def test_chain_layer_budget_even_when_union_passes(monkeypatch, name):
    layers = fixed.compose()
    # Keep the union below 2^-129 while isolating a single layer.
    layers["Stage B n17"] = LIMIT / 8
    monkeypatch.setattr(fixed, "outer_terms", lambda: {"outer": layers["Stage B n17"]})
    layers[name] = LIMIT * Fraction(9, 64)
    assert 2 * sum(layers.values()) <= LIMIT
    monkeypatch.setattr(track2, "prefix", lambda: dict(list(layers.items())[:3]))
    monkeypatch.setattr(fixed, "core_terms", lambda: {"core": layers["fixed circuit n19"]})
    with pytest.raises(ValueError, match=f"{name} below 131 bits"):
        fixed.compose()


def test_stage_b_standalone_budget(monkeypatch):
    monkeypatch.setattr(fixed, "outer_terms", lambda: {"outer": LIMIT * 2})
    with pytest.raises(ValueError, match="Stage B n17 below 128 bits"):
        fixed.compose()


def test_exact_union_cutoff(monkeypatch):
    # Straddle 1/2 while satisfying every individual layer budget.
    layers = fixed.compose()
    del layers["Stage B n17"]
    chain = sum(layers.values())
    below = LIMIT * Fraction(500000, 10**6)
    above = LIMIT * Fraction(500001, 10**6)
    assert 2 * below == LIMIT < 2 * above
    monkeypatch.setattr(fixed, "outer_terms", lambda: {"outer": below - chain})
    assert sum(fixed.compose().values()) == below
    monkeypatch.setattr(fixed, "outer_terms", lambda: {"outer": above - chain})
    with pytest.raises(ValueError, match="wrapper below 129 bits"):
        fixed.compose()
