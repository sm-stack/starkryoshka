"""Admission of the ZisK adapter is independent of upstream execution security."""
from fractions import Fraction
from pathlib import Path
from runpy import run_path

import pytest

from soundcalc_wrapper import track3
from soundcalc_wrapper.field import P
from soundcalc_wrapper.profiles import LIMIT


def test_chain():
    terms = track3.air_terms()
    assert all(isinstance(x, Fraction) and x > 0 for x in terms.values())
    assert track3.N22.log_degree == 22
    assert track3.N22.log_inv_rate == 4
    assert track3.N22.explicit_m == 6
    assert track3.N22.folding_factors == [4, 4, 4, 4]
    assert track3.N22.domain_shrink == [2, 2, 2, 1]
    assert track3.N22.num_queries == [58, 39, 30, 24]
    assert track3.N22.grinding_bits_queries == [24, 24, 22, 20]
    config = track3.N22.config()
    assert config.num_ood_samples == [1, 1, 1]
    assert config.grinding_bits_ood == [0, 0, 0]
    assert config.grinding_bits_folding == [[0] * 4] * 4
    assert sum(track3.ROWS) == 44874
    layers = track3.compose()
    assert len(layers) == 5
    assert layers["ZisK AIR n22"] == sum(terms.values()) <= LIMIT / 8
    assert 2 * sum(layers.values())**2 <= LIMIT**2
    assert track3.query_event() == Fraction(13, 48)**54 * Fraction(2**64, P)**18 * Fraction(2**42, P)


def test_admission_gate(monkeypatch):
    monkeypatch.setattr(track3, "air_terms", lambda: {"test": LIMIT / 8 + Fraction(1, 2**200)})
    with pytest.raises(ValueError, match="ZisK AIR"):
        track3.compose()


def test_exact_threshold(monkeypatch):
    layers = track3.compose()
    del layers["Stage B n17"]
    base = dict(layers)
    monkeypatch.setattr(track3.vmless_core, "compose", lambda: base)
    for n in (707106, 707107):
        total = LIMIT * Fraction(n, 10**6)
        base["Stage B n17"] = total - sum(layers.values())
        if 2 * total**2 > LIMIT**2:
            with pytest.raises(ValueError, match="128.5"):
                track3.compose()
        else:
            assert sum(track3.compose().values()) == total


def test_pinned_pil_tables():
    exporter = run_path(str(Path(__file__).resolve().parents[2] / "scripts/zisk_air.py"))
    tables = {name: (exporter["TABLES"] / name).read_bytes() for name in exporter["PINS"]}
    exporter["check_pins"](tables)
    for name, data in tables.items():
        with pytest.raises(ValueError, match="SHA-256"):
            exporter["check_pins"]({**tables, name: bytes([data[0] ^ 1]) + data[1:]})
    register = exporter["register"]
    assert register("zi[0]") == 255
    for operand in ("zi[1]", "tmp_3[45]", "evals[130]", "_publics[69]", "challenges[11]"):
        with pytest.raises(ValueError, match="bounds"):
            register(operand)
