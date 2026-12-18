from dataclasses import replace
from fractions import Fraction

import pytest

from soundcalc_wrapper.field import P

from soundcalc_wrapper import poseidon2 as p2, stages
from soundcalc_wrapper.profiles import LIMIT

MODES, B = stages.profiles()


def test_poseidon2():
    assert p2.round_bound() == p2.RP == 57
    assert not all(p2.attacks(6, 52).values())
    assert all(p2.attacks(6, 53).values())
    assert 190 < p2.verify() < 191
    assert p2.internal_ok(p2.DIAG)
    assert "".join(f"{x:048x}" for x in p2.permute(range(8))) == (
        "327666d02b7cf10d4fc27d7cad687ff3164c7e17f57f0d66"
        "22e93a629a0f0522a3e103b343fea929b3dd30fb359f8bf9"
        "56550c42e770a24e0953472fb06eb955cfffd91118570822"
        "19c756405e3a77439661f2e55e0e39c003766bf6b26682ff"
        "5f8281542d532e13e6f529c3a73ad738a72ad7515d98d70f"
        "21749fac976bb65167d68582ee9b98f1145a9976d0310e54"
        "3b34c4b211128c49b189a555de5b5e9648ff03741e18be57"
        "4eade4fef668d61cf771587afed621ba13881b7781f3d2e4"
    )


@pytest.mark.parametrize(
    "change",
    [
        {"partial": 56},
        {"digest": 1},
        {"diag": [1] * 8},
        {"diag": list(range(8))},
    ],
)
def test_invalid_poseidon(change):
    with pytest.raises(ValueError):
        p2.verify(**change)


@pytest.mark.parametrize(
    "mode,counts",
    [
        ("NonZk", (183, 144, 323)),
        ("Zk", (235, 150, 328)),
    ],
)
def test_composition(mode, counts):
    private = mode == "Zk"
    inner = stages.stage_a(MODES[mode], private)
    outer = stages.stage_b(B)
    assert stages.search(private, outer) == MODES[mode]
    assert stages.permutations(inner, private) == counts
    duplicate = [[0] * q for q in MODES[mode].num_queries]
    assert stages.permutations(inner, private, duplicate) == (
        counts[0],
        9,
        24 if private else 23,
    )
    lower = stages.permutation_floor(private)
    assert lower == (611 if private else 564)
    assert sum(counts) * (64 + p2.RP) >= lower * (64 + p2.RP) > 65536
    assert inner.piop["Terminal"] == Fraction(30 if private else 29, P)
    layout = stages.circuit(inner.whir, private)
    assert (layout.cells, layout.rows, layout.permutations, layout.products, layout.bits) == (
        (112674, 108994, 769, 13592, 1415) if private else (101552, 98080, 708, 10096, 1415)
    )
    assert 2**16 < layout.fifth < max(layout.cells, layout.rows) < 2**17
    assert set(outer.piop) == {"Zerocheck"}
    assert outer.whir.config.batch_size == inner.whir.config.batch_size == 1
    result = stages.compose(inner, outer)
    assert result.union == inner.union + outer.union <= LIMIT
    assert min(result.bits, result.hash_bits, inner.bits, outer.bits) == 128
    with pytest.raises(ValueError, match="union"):
        stages.compose(replace(inner, union=LIMIT), outer)
    with pytest.raises(ValueError):
        stages.stage_a(replace(MODES[mode], num_queries=[17, 14]), private)
    with pytest.raises(ValueError):
        stages.stage_a(replace(MODES[mode], hash_size_bits=191), private)


def test_outer():
    outer = stages.stage_b(B)
    assert stages.transport(outer) == (54264, 54436, 2198440, 3504904)
    assert stages.transport(outer, True) == (52775, 52964, 2139560, 3410696)
    with pytest.raises(ValueError):
        stages.stage_b(replace(B, hash_size_bits=224))
    with pytest.raises(ValueError):
        stages.stage_b(replace(B, num_queries=[22, 18, 16]))
    with pytest.raises(ValueError):
        stages.stage_b(replace(B, log_degree=16))


def test_compression():
    children = [(1, 2), (3, 4), (5, 6), (7, 8)]
    assert p2.compress(children, 7, 3) == (
        0x15A4D1B6FAF1C42B919CBCA2A851D0181751EF30C49CE749,
        0x534341D37EB7F125EC82C7B18EC1F73664523E1B74B415B4,
    )
    with pytest.raises(ValueError):
        p2.compress(children[:3], 7, 3)


@pytest.mark.parametrize(
    "change",
    [
        {"log_inv_rate": 11},
        {"domain_shrink": [2, 1]},
        {"insecure_test_only": True},
        {"grinding_bits_queries": [25, 24]},
        {"num_queries": [33, 16]},
    ],
)
def test_invalid_inner(change):
    with pytest.raises(ValueError):
        stages.stage_a(replace(MODES["NonZk"], **change), False)


def test_first_tree_capacity():
    assert stages.first_tree_floor() == 147
    assert stages.first_tree_floor() * (p2.WIDTH * p2.RF + p2.RP) > 2**14
