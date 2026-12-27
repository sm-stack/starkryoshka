"""Admission of the ZisK adapter is independent of upstream execution security."""
from fractions import Fraction

import pytest

from soundcalc_wrapper import track3
from soundcalc_wrapper.field import P
from soundcalc_wrapper.profiles import LIMIT


def test_chain():
    terms = track3.air_terms()
    assert all(isinstance(x, Fraction) and x > 0 for x in terms.values())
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
