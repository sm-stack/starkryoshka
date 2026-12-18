from dataclasses import replace
from fractions import Fraction
from pathlib import Path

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

# Transcript draws recorded during production replay. The verifier derives
# its own indices. These only exercise the independent transport model.
DRAWS = {
    "nonzk": [
        [
            3598992, 1695348, 1343811, 2621980, 1667135, 2750752, 3489111, 835022,
            3438335, 3707268, 1012682, 4085023, 1940238, 305691, 23915, 1123874,
            1491045, 1823741, 2776864, 2556810, 3671562, 919908, 3965852, 2846181,
        ],
        [
            2524544, 1864932, 1714515, 1075367, 1611154, 2819026, 3220348, 656477,
            172583, 2860579, 2467393, 3164523, 3743487, 3215079, 2851779, 1990932,
            672913, 473093,
        ],
        [
            944635, 162734, 1589921, 1491077, 1888089, 1408046, 1536175, 940227,
            270648, 1222156, 847079, 884926, 18018, 1491482, 196247, 1485074,
        ],
    ],
    "zk": [
        [
            3040558, 39542, 2041128, 2826889, 2474230, 2562242, 3132607, 2035697,
            2774713, 3105259, 2787325, 2286241, 2474418, 232932, 4042309, 1178867,
            376079, 799101, 12115, 179759, 2361392, 274284, 47132, 4008091,
        ],
        [
            120092, 586415, 232446, 3831254, 1921659, 2161132, 4112884, 3007512,
            2246475, 127210, 3125080, 2711011, 1365787, 628920, 3427380, 2941920,
            2190634, 2880368,
        ],
        [
            1233182, 1450790, 1611060, 1130821, 44865, 360157, 671331, 1348211,
            1612106, 794605, 1119590, 1668089, 229330, 782009, 1341891, 890928,
        ],
    ],
}


@pytest.mark.parametrize(
    "mode, size, gas",
    [
        ("nonzk", 52600, (52772, 836756, 2112890, 2131880, 3398408)),
        ("zk", 52184, (52356, 832644, 2102610, 2115240, 3371784)),
    ],
)
def test_production_transport(mode, size, gas):
    vectors = Path(__file__).resolve().parents[2] / "crates/wrapper-core/tests/stage_b_vectors"
    proof = (vectors / f"{mode}.bin").read_bytes()
    key = b"".join(i.to_bytes(8, "big") for i in range(1, 5))
    output = bytes.fromhex("c1c07d98f51843ad98d5c7645fbf80ebd5c65f041929a8ee74f3fa5931d8a9cf")
    outer = stages.stage_b(B)
    assert stages.exact_size(outer, DRAWS[mode]) == len(proof) == size
    assert stages.calldata(proof, key, output) == gas
    assert size <= stages.transport(outer)[0]
    with pytest.raises(ValueError):
        stages.exact_size(outer, DRAWS[mode][1:])
