"""Admission of the SP1 adapter is independent of upstream execution security."""
from fractions import Fraction

import pytest

from soundcalc_wrapper import track4
from soundcalc_wrapper.profiles import LIMIT


def test_chain():
    terms = track4.air_terms()
    assert all(isinstance(x, Fraction) and x > 0 for x in terms.values())
    assert track4.TERMS == 125
    layers = track4.compose()
    assert len(layers) == 5
    assert layers["SP1 AIR n26"] == sum(terms.values()) <= LIMIT / 8
    assert 2 * sum(layers.values())**2 <= LIMIT**2
    query = Fraction(9, 16) * Fraction(1017 * 2**21, track4.KOALA)
    assert track4.query_event() == query**94 * Fraction(509, track4.KOALA)
    assert track4.PROFILE.explicit_m == 6
    assert track4.PROFILE.num_queries == [58, 39, 30, 24, 21]
    assert track4.PROFILE.grinding_bits_queries == [24, 24, 22, 20, 20]


def test_admission_gate(monkeypatch):
    monkeypatch.setattr(track4, "air_terms", lambda: {"test": LIMIT / 8 + Fraction(1, 2**200)})
    with pytest.raises(ValueError, match="SP1 AIR"):
        track4.compose()


def test_exact_threshold(monkeypatch):
    layers = track4.compose()
    del layers["Stage B n17"]
    base = dict(layers)
    monkeypatch.setattr(track4.vmless_core, "compose", lambda: base)
    for n in (707106, 707107):
        total = LIMIT * Fraction(n, 10**6)
        base["Stage B n17"] = total - sum(layers.values())
        if 2 * total**2 > LIMIT**2:
            with pytest.raises(ValueError, match="128.5"):
                track4.compose()
        else:
            assert sum(track4.compose().values()) == total
