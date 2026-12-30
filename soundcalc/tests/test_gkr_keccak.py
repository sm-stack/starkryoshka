"""Pin V2's arithmetic dimensions, one WHIR opening and both wrapper profiles."""
from fractions import Fraction
from pathlib import Path
import re

import pytest

from soundcalc_wrapper import gkr_keccak as gkr, leanpcs, track2


@pytest.mark.parametrize("rate,profile,bits", [
    (leanpcs.RATE4, track2.N25, 129.08892641588793),
    (leanpcs.RATE4, track2.N26, 129.06190915768923),
    (leanpcs.RATE16, track2.N25, 129.0846184886532),
    (leanpcs.RATE16, track2.N26, 129.05768103703497),
])
def test_budget(rate, profile, bits):
    for depth in range(33):
        b, n = gkr.dimensions(depth)
        assert 1 << b >= depth + 2
        assert b == 2 or 1 << (b - 1) < depth + 2
        assert n == 16
        terms = gkr.compose(rate, depth, profile)
        assert set(terms) == {"combined", "wrapper", "piop"}
        assert all(isinstance(v, Fraction) and v > 0 for v in terms.values())
        assert terms["combined"] == sum(leanpcs.opening_terms(16, rate).values())
        assert terms["piop"] == Fraction(1475 - (6-b)*77, 1 << 192)
        assert sum(terms.values()) <= Fraction(1, 1 << 129)
        if depth == 32 and profile == track2.N25:
            continue  # Measured separately below.
        assert leanpcs.bits(sum(terms.values())) == pytest.approx(bits, rel=0, abs=1e-12)


def test_rust_dimensions():
    src = Path(__file__).resolve().parents[2] / "crates" / "gkr-keccak" / "src"
    binding = (src / "binding.rs").read_text()
    reduction = (src / "reduction.rs").read_text()
    size = int(re.search(r"const SIZE: usize = (\d+);", binding)[1])
    assert 4 * (2*size + 3*2*size) == 1 << 16
    assert "self.draw(8)" in binding
    assert "target + beta * v," in binding
    assert "powers::<5>" in reduction and "powers::<73>" in reduction
    assert "packed.ilog2() as usize" in reduction
    ring = (src.parents[1] / "leanvm-verifier" / "src" / "ring_switch.rs").read_text()
    assert "const RING_MAP_WIDTH: usize = 8;" in ring
    assert "challenges: &[E; 2 * RING_MAP_WIDTH]" in ring


def test_shapes():
    assert gkr.dimensions(0) == (2, 16)
    assert gkr.dimensions(30) == (5, 16)
    assert gkr.dimensions(32) == (6, 16)
    for bad in (-1, 33):
        with pytest.raises(ValueError):
            gkr.dimensions(bad)
    with pytest.raises(ValueError):
        gkr.compose(leanpcs.SHAKE)


@pytest.mark.parametrize("rate,rows,checks,bits", [
    (leanpcs.RATE16, 306_810, 91, 129.08461848931813),
    (leanpcs.RATE4, 334_014, 112, 129.0889264164714),
])
def test_materialized_n25(rate, rows, checks, bits):
    assert gkr.MATERIALIZED[rate] == (rows, checks)
    assert (1 << 18) < rows <= 1 << 19
    total = sum(gkr.compose(rate).values())
    assert leanpcs.bits(total) == pytest.approx(bits, rel=0, abs=1e-12)
    assert total <= Fraction(1, 1 << 129)


@pytest.mark.parametrize("suite", [leanpcs.RATE16, leanpcs.RATE4, leanpcs.SHAKE])
@pytest.mark.parametrize("batch,n", [
    (64, 16), (128, 17), (256, 17), (512, 18),
    (1024, 18), (2048, 19), (4096, 20),
])
@pytest.mark.parametrize("profile", [track2.N25, track2.N26])
def test_blueprint(suite, batch, n, profile):
    terms = gkr.blueprint(suite, profile, batch)
    assert gkr.blueprint_dimensions(batch)[2] == n
    assert terms["piop"] == Fraction(sum(gkr.blueprint_terms(batch).values()), 1 << 192)
    assert terms["combined"] == sum(leanpcs.opening_terms(n, suite).values())
    assert sum(terms.values()) <= Fraction(1, 1 << 129)
