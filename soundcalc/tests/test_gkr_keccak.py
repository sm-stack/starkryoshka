"""Pin arithmetic dimensions, WHIR openings and wrapper profiles."""
from fractions import Fraction
import json
from math import ceil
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
    src = Path(__file__).resolve().parents[2] / "core" / "gkr-keccak" / "src"
    binding = (src / "binding.rs").read_text()
    reduction = (src / "reduction.rs").read_text()
    size = int(re.search(r"const SIZE: usize = (\d+);", binding)[1])
    assert 4 * (2*size + 3*2*size) == 1 << 16
    assert "const PRODUCT_ROUNDS: usize = 8;" in binding
    assert "self.draw(PRODUCT_ROUNDS)" in binding
    assert "target + beta * v," in binding
    assert "powers::<5>" in reduction and "powers::<73>" in reduction
    assert "packed.ilog2() as usize" in reduction
    ring = (src.parents[2] / "adapters" / "leanvm-verifier" / "src" / "ring_switch.rs").read_text()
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
    (1024, 18), (2048, 19), (4096, 20), (8192, 21), (16384, 22), (32768, 23), (65536, 24),
])
@pytest.mark.parametrize("profile", [track2.N25, track2.N26])
def test_blueprint(suite, batch, n, profile):
    terms = gkr.blueprint(suite, profile, batch)
    assert gkr.blueprint_dimensions(batch)[2] == n
    assert terms["piop"] == Fraction(sum(gkr.blueprint_terms(batch).values()), 1 << 192)
    assert terms["combined"] == sum(leanpcs.opening_terms(n, suite).values())
    assert sum(terms.values()) <= Fraction(1, 1 << 129)


@pytest.mark.parametrize("rate,shape,rows,checks,bits", [
    (leanpcs.RATE16, gkr.INDEXED_N25, 399_269, 101, 129.07931391148347),
    (leanpcs.RATE4, gkr.INDEXED_N25_RATE4, 445_517, 108, 129.09215946110854),
])
def test_indexed_materialized_n25(rate, shape, rows, checks, bits):
    # Match both indexed_blueprint_n25 tests in core/rvm.
    assert shape == (2048, 17, rows, checks)
    assert rows < 1 << 19
    terms = gkr.indexed(*shape, rate=rate)
    assert set(terms) == {"wrapper", "piop", "paired"}
    assert terms["paired"] == sum(gkr.paired_opening(19, rate).values())
    assert terms["wrapper"] > leanpcs.dedicated(track2.N25, active_rows=rows,
                                                equalities=checks)
    degrees = gkr.indexed_terms(2048, 17)
    assert degrees["constraint powers"] == 143 * 2048 - 1
    assert degrees["incidence sumcheck"] == 11 * 17
    assert degrees["factor powers"] == 22
    assert degrees["address sumcheck"] == 8 * 17
    assert degrees["index ring sumcheck"] == 2 * 17
    assert terms["piop"] == Fraction(sum(degrees.values()), 1 << 192)
    total = sum(terms.values())
    assert total <= Fraction(1, 1 << 129)
    assert leanpcs.bits(total) == pytest.approx(bits, rel=0, abs=1e-12)


@pytest.mark.parametrize("batch", [1 << log for log in range(6, 17)])
@pytest.mark.parametrize("index_n", range(16, 27))
@pytest.mark.parametrize("rate", [leanpcs.RATE16, leanpcs.RATE4, leanpcs.SHAKE])
def test_indexed_full_height(batch, index_n, rate):
    # Budget the full N25 table at the pinned equality count. This checks
    # the error model independently of whether a specific circuit fits.
    n = max(gkr.blueprint_dimensions(batch)[2], index_n + 1)
    terms = gkr.indexed(batch, index_n, 1 << 19, 160, rate)
    degrees = gkr.indexed_terms(batch, index_n)
    assert degrees["incidence sumcheck"] == (12 if batch > 4096 else 11) * index_n
    assert degrees["address sumcheck"] == (9 if batch > 4096 else 8) * index_n
    opening = gkr.paired_opening(n, rate)
    original = leanpcs.opening_terms(n, rate)
    assert opening["gamma"] == Fraction((1 << (n - 6 + rate)) + 1, leanpcs.E)
    assert opening["eta"] == Fraction(1, leanpcs.E)
    assert opening["paired queries"] == original["queries 0"]
    assert terms["paired"] == sum(original.values()) + opening["gamma"] + opening["eta"]
    assert leanpcs.TABLES[rate, n][0][0] + 3 <= 1 << (n - 7)
    assert sum(terms.values()) <= Fraction(1, 1 << 129)


def test_bad_indexed_shape():
    for bad in (32, 8193, 65537, 131072):
        with pytest.raises(ValueError):
            gkr.blueprint_dimensions(bad)
    for bad in (15, 27):
        with pytest.raises(ValueError):
            gkr.indexed(2048, bad, 1 << 19, 124)
    with pytest.raises(ValueError):
        gkr.indexed(2048, 17, 1 << 19, 0)
    with pytest.raises(ValueError):
        gkr.indexed(2048, 17, (1 << 19) + 1, 124)


def test_lean_degree_grid_and_pinned_budgets():
    """Lean checks these same lists by kernel reduction, even in a separate CI job."""
    path = Path(__file__).resolve().parents[2] / "formal/gkr-keccak/GkrKeccak/PiopSoundness.lean"
    source = path.read_text()
    grid = source.split("theorem degree_grid :", 1)[1].split(":= by", 1)[0]
    depths, blueprints, indexed = [
        json.loads(equation.rsplit("=", 1)[1]) for equation in grid.split("∧")
    ]
    batches = [1 << b for b in range(6, 17)]
    assert depths == [sum(gkr.piop_terms(d).values()) for d in range(33)]
    assert blueprints == [sum(gkr.blueprint_terms(b).values()) for b in batches]
    # The two constant roots move from gamma and eta to the Lean PIOP budget.
    assert indexed == [
        [sum(gkr.indexed_terms(b, i).values()) + 2 for i in range(16, 27)]
        for b in batches
    ]

    pins = source.split("def pinned :", 1)[1].split("theorem pinned_l1_bound", 1)[0]
    rows = re.findall(r"⟨(\d+), (\d+), ([^⟩]+)⟩", pins)
    expected = []
    for rate in (leanpcs.RATE16, leanpcs.RATE4):
        terms = gkr.compose(rate)
        expected.append((str(ceil(terms["wrapper"] * leanpcs.E)),
                         str(ceil(terms["combined"] * leanpcs.E)),
                         "depth32_piop_degree 32"))
    for rate, shape in [(leanpcs.RATE16, gkr.INDEXED_N25), (leanpcs.RATE4, gkr.INDEXED_N25_RATE4)]:
        terms = gkr.indexed(*shape, rate=rate)
        expected.append((str(ceil(terms["wrapper"] * leanpcs.E)),
                         str(ceil(terms["paired"] * leanpcs.E) - 2),
                         f"indexed_piop_degree {shape[0].bit_length()-1} {shape[1]}"))
    assert rows == expected
