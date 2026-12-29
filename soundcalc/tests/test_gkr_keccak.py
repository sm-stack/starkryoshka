"""Pin the conditional two-opening budget and the depth transitions."""
from fractions import Fraction

import pytest

from soundcalc_wrapper import gkr_keccak as gkr, leanpcs


@pytest.mark.parametrize("rate", [leanpcs.RATE4, leanpcs.RATE16])
def test_budget(rate):
    for depth in range(33):
        b, n = gkr.dimensions(depth)
        assert 1 << b >= depth + 2
        assert b == 2 or 1 << (b - 1) < depth + 2
        assert n == max(b + 13, 16)
        terms = gkr.compose(rate, depth)
        assert all(isinstance(v, Fraction) and v > 0 for v in terms.values())
        assert terms["witness"] == sum(leanpcs.opening_terms(n, rate).values())
        assert terms["mask"] == sum(leanpcs.opening_terms(17, rate).values())
        assert terms["piop"] < Fraction(1, 1 << 180)
        assert sum(terms.values()) <= Fraction(1, 1 << 129)


def test_shapes():
    assert gkr.dimensions(0) == (2, 16)
    assert gkr.dimensions(30) == (5, 18)
    assert gkr.dimensions(32) == (6, 19)
    for bad in (-1, 33):
        with pytest.raises(ValueError):
            gkr.dimensions(bad)
    with pytest.raises(ValueError):
        gkr.compose(leanpcs.SHAKE)
