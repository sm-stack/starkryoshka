"""leanVM work factor."""

from fractions import Fraction

import pytest
from soundcalc_wrapper import leanvm


def test_leanvm_work_inflation():
    factor = leanvm.leanvm_work_inflation(17)
    assert factor > 1
    assert factor - 1 < Fraction(1, 2**46)
    with pytest.raises(ValueError):
        leanvm.leanvm_work_inflation(0)
    with pytest.raises(ValueError):
        leanvm.leanvm_work_inflation(33)
