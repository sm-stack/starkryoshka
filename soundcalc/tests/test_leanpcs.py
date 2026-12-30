"""Pin both Rust schedules and their proven-regime error budgets."""

import ast
import re
from fractions import Fraction
from pathlib import Path

import pytest

from soundcalc_wrapper import leanpcs as pcs


def test_rust_tables_match_model():
    src = (Path(__file__).resolve().parents[2]/"crates/leanpcs/src/tables.rs").read_text()
    for name, b in (("RATE16", 4), ("RATE4", 2), ("SHAKE", 1)):
        table = src.split(f"const {name}:")[1].split("];")[0]
        rows = re.findall(r"\(&([\d\[\], ]+), &([\d\[\], ]+)\)", table)
        assert len(rows) == 17
        for n, row in enumerate(rows, 16):
            if b != 1 or n in (16, 17, 18, 19, 20, 24, 26, 28):
                assert tuple(map(ast.literal_eval, row)) == pcs.TABLES[b, n][:2]


@pytest.mark.parametrize("b", [pcs.RATE16, pcs.RATE4])
@pytest.mark.parametrize("n", range(16, 33))
def test_openings(n, b):
    terms = pcs.opening_terms(n, b)
    assert all(isinstance(v, Fraction) and v > 0 for v in terms.values())
    # Square for the exact half-bit threshold.
    assert sum(terms.values())**2 <= Fraction(1, 1 << (269 if b == 4 else 270))
    assert "OOD 0" not in terms
    levels = pcs.geometry(n, b)
    # Closed form of derive_config_with for the leanPCS shape. The first
    # fold removes six variables and shrinks the domain by four bits.
    # Each subsequent fold removes five variables and shrinks it by one.
    expected = [(b, n - 6 + b)] + [
        (b + 2 + 4*i, n - 9 + b - i) for i in range(len(pcs.TABLES[b, n][0]) - 1)
    ]
    assert [(rate, depth) for _, _, rate, depth in levels] == expected
    d, k, _, depth = levels[0]
    block, dimension = 1 << depth, 1 << (d-k)
    radius = (block-dimension)//2
    assert 2*radius < block-dimension+1
    assert 1-Fraction(radius, block) == pcs.unique_miss(b)
    assert terms["fold 0.0"] == Fraction(block+2, pcs.E)
    assert 1 <= levels[-1][0]-levels[-1][1] <= 5
    assert max(pcs.TABLES[b, n][1]) <= 16


@pytest.mark.parametrize("b,wrapper,e2e", [(4, 12910, 12902), (2, 12908, 12900)])
def test_route(b, wrapper, e2e):
    outer, inner, total = pcs.compose(b)
    assert outer + inner == total
    assert outer**100 <= Fraction(1, 1 << wrapper)
    # Avoid raising every large rational denominator to the 100th power.
    assert total**50 <= Fraction(1, 1 << (e2e//2))


@pytest.mark.parametrize("n", [24, 26, 28])
def test_upstream(n):
    terms = pcs.opening_terms(n, pcs.SHAKE)
    assert pcs.unique_miss(1) == Fraction(3, 4)
    assert all(v <= Fraction(1, 1 << 156) for k, v in terms.items() if k.startswith("queries"))
    assert max(pcs.upstream_messages(n).values()) <= Fraction(1, 1 << 160)


@pytest.mark.parametrize("rate,profile", [(pcs.RATE16, pcs.track2.N25), (pcs.RATE4, pcs.track2.N26)])
def test_registered_membership_profile(rate, profile):
    # Tie the per-rate budgets to the deployed AIR selector and common tail.
    source = (Path(__file__).resolve().parents[2] / "crates/rvm/src/leanpcs.rs").read_text()
    assert f"RateProfile::Rate{1 << rate} => N{profile.log_degree}," in source
    tail = pcs.vmless_core.compose()
    for log_rows in (18, 22):
        wrapper, inner, total = pcs.compose(rate, log_rows)
        assert wrapper == pcs.dedicated(profile) + sum(
            value for name, value in tail.items() if not name.startswith("leanVM")
        )
        assert inner > sum(sum(pcs.opening_terms(log_rows + k, rate).values()) for k in (4, 2, 6))
        assert total <= Fraction(1, 1 << 129)
