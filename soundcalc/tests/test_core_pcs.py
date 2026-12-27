"""B1 budgets for the exact core and wrapper schedules."""
from fractions import Fraction
from math import log2

from soundcalc_wrapper import core_pcs as b1, track2
from soundcalc_wrapper.field import GOLDILOCKS3
from soundcalc_wrapper.profiles import LIMIT


def test_b1_machine_and_wire():
    assert (b1.MERKLE, b1.TRANSCRIPT, b1.ROWS) == (498, 175, 2046)
    assert (b1.PUBLIC, b1.POWERS) == (5008, 1252)
    assert b1.max_proof() == 39088 < 40000


def test_b1_terminal_opening():
    terms = b1.core_terms()
    assert terms["final batch"] == Fraction(14, GOLDILOCKS3.F)
    assert terms["final sumcheck"] == Fraction(14, GOLDILOCKS3.F)
    assert sum(terms.values()) < LIMIT / 8
    assert round(-log2(sum(terms.values())), 6) == 131.088369


def test_b1_wrapper_only_replaces_the_last_two_layers():
    layers = b1.compose()
    assert len(layers) == 5
    assert list(layers.items())[:3] == list(track2.compose().items())[:3]
    assert layers["core BEEP n19"] == sum(b1.core_terms().values())
    assert sum(layers.values()) < LIMIT
    assert round(-log2(sum(layers.values())), 6) == 128.888265
