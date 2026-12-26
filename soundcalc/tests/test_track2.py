"""Pin the exact rational error decomposition and enforce I-4 in make ci."""

from fractions import Fraction
from math import log2

import pytest

from soundcalc_wrapper import track2, stage_b_rvm
from soundcalc_wrapper.field import P
from soundcalc_wrapper.profiles import LIMIT


def test_track2_terms():
    profile = track2.N26
    assert (profile.log_degree, profile.log_inv_rate) == (26, 4)
    assert profile.num_queries == [58, 39, 30, 24, 21]
    assert profile.grinding_bits_queries == [24, 24, 22, 20, 20]
    assert profile.folding_factors == [4] * 5
    assert profile.domain_shrink == [2, 2, 2, 2, 1]
    assert [level[3:] for level in track2.BYTECODE] == [(q, 17) for q in (66, 38, 26, 21)]
    terms = track2.link_terms()
    assert all(isinstance(x, Fraction) and x > 0 for x in terms.values())
    expected = Fraction(384 * (24 * 2**20 + 9), P**3)
    assert terms["late-1 LogUp beta^192"] == terms["late-2 LogUp beta'^192"] == expected
    assert terms["Q* node batch"] + terms["Q* evaluation"] == Fraction(2**20 + 129, P**3)
    assert terms["fixed and main WHIR"] == terms["late pair WHIR"]
    assert -log2(sum(track2.bytecode_terms().values())) == pytest.approx(137.470895)
    assert sum(terms.values()) <= LIMIT / 8


def test_exact_five_layers(capsys):
    layers = track2.compose()
    base = stage_b_rvm.compose()
    link = sum(track2.link_terms().values())
    assert list(layers.values()) == [link, *(a.union for a in base.layers), base.stage_b.union]
    assert sum(layers.values()) == link + base.wrapper_union
    assert 2 * sum(layers.values())**2 <= LIMIT**2
    track2.report()
    report = capsys.readouterr().out
    assert all(name in report for name in layers)
    assert "131.964" in report and "128.659" in report


def test_ci_rejects_a_low_link(monkeypatch):
    monkeypatch.setattr(track2, "link_terms", lambda: {"overflow": LIMIT * 2})
    with pytest.raises(ValueError, match="128 bits"):
        track2.compose()
