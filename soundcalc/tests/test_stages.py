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
        (112740, 109060, 769, 13658, 1415) if private else (101618, 98146, 708, 10162, 1415)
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
    assert stages.transport(outer, "NonZk")[0] == 48224
    assert stages.transport(outer, "Zk", True)[0] == 47758
    assert outer.whir.log_domain_sizes[:2] == [29, 28]
    assert outer.whir.log_degrees == [17, 13, 8]
    assert B.folding_factors == [4, 5] and B.num_queries == [18, 15]
    assert B.explicit_m == 3
    with pytest.raises(ValueError):
        stages.stage_b(replace(B, hash_size_bits=224))
    with pytest.raises(ValueError):
        stages.stage_b(replace(B, num_queries=[17, 15]))
    with pytest.raises(ValueError):
        stages.stage_b(replace(B, log_degree=16))


@pytest.mark.parametrize(
    "profile, rate, m, queries, bits, expected, maximum",
    [
        (B, 12, 3, [18, 15], (128.602930, 128.204018), 47926, 48776),
        (stages.gpu_profiles()[0], 13, 3, [16, 14], (128.346802, 128.005725), 45623, 46408),
        (stages.gpu_profiles()[1], 14, 5, [14, 12], (128.766198, 128.326120), 41808, 42448),
    ],
)
def test_schedules(profile, rate, m, queries, bits, expected, maximum):
    assert (profile.log_inv_rate, profile.explicit_m, profile.num_queries) == (rate, m, queries)
    outer = stages.stage_b(profile, gpu=rate > 12)
    assert sum(w > 0 for w in outer.whir.grinding) == (11 if rate == 14 else 2)
    draws = [[0] * q for q in queries]
    for mode, target, saved in zip(("NonZk", "Zk"), bits, (552, 168), strict=True):
        inner = stages.stage_a(MODES[mode], mode == "Zk")
        result = stages.compose(inner, outer)
        assert result.union <= LIMIT and round(result.bits, 6) == target
        assert stages.transport(outer, mode, True)[0] == expected - saved
        assert stages.transport(outer, mode)[0] == maximum - saved
        # One path per tree, including all nonzero query and folding nonces.
        fixed = 24 * (106 + 18 + 1 + 256 + 16 + 32) + 32 * (2 + 25 + 23 + 2 * (rate - 12))
        assert stages.exact_size(outer, mode, draws) == fixed + (88 if rate == 14 else 16) - saved
    if rate > 12:
        with pytest.raises(ValueError):
            stages.stage_b(profile)


def test_folding_work_policy():
    _, gpu = stages.gpu_profiles()
    for work in (None, [[12] * 4], [[12] * 4, [0] * 5]):
        with pytest.raises(ValueError):
            stages.stage_b(replace(gpu, grinding_bits_folding=work), gpu=True)
    with pytest.raises(ValueError):
        stages.stage_b(replace(B, grinding_bits_folding=gpu.grinding_bits_folding))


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
    "NonZk": [
        [
            32121328, 29964751, 7225890, 24526354, 4027895, 2636666, 3152950, 832893,
            27131192, 3356662, 25873268, 16452679, 10774528, 2030526, 26538230,
            14287161, 14648049, 6409132,
        ],
        [
            2525211, 1375430, 2219096, 5239376, 3838501, 5671065, 3764033, 1255114,
            597616, 7080333, 4803581, 5651116, 7771743, 6873985, 1545345,
        ],
    ],
    "Zk": [
        [
            4789203, 4645602, 10801120, 951894, 28140687, 11113603, 21163516, 17105559,
            2991570, 26606144, 12185470, 16900592, 14419520, 6952889, 27243365,
            1518940, 12328702, 28275531,
        ],
        [
            5935150, 1562547, 2040760, 4247361, 7563701, 2259711, 6389100, 6705177,
            3822189, 6297588, 7796107, 4444551, 8380570, 5168473, 7462068,
        ],
    ],
}


@pytest.mark.parametrize(
    "mode, size, gas",
    [
        ("NonZk", 47360, (47524, 753880, 1905700, 1921960, 3062536)),
        ("Zk", 47744, (47908, 761848, 1925620, 1937320, 3087112)),
    ],
)
def test_production_transport(mode, size, gas):
    vectors = Path(__file__).resolve().parents[2] / "crates/wrapper-core/tests/stage_b_vectors"
    proof = (vectors / f"{mode.lower()}.bin").read_bytes()
    key = b"".join(i.to_bytes(8, "big") for i in range(1, 5))
    output = bytes.fromhex("c1c07d98f51843ad98d5c7645fbf80ebd5c65f041929a8ee74f3fa5931d8a9cf")
    outer = stages.stage_b(B)
    assert stages.exact_size(outer, mode, DRAWS[mode]) == len(proof) == size
    assert stages.calldata(proof, key, output) == gas
    assert size <= stages.transport(outer, mode)[0]
    with pytest.raises(ValueError):
        stages.exact_size(outer, mode, DRAWS[mode][1:])


@pytest.mark.parametrize("log_slots, extra", [(7, 2832), (9, 4248), (10, 5064)])
def test_scalar_bus_budget(log_slots, extra):
    outer = stages.stage_b(B)
    bus, cost = stages.bus_estimate(outer, log_slots)
    assert cost == extra
    assert bus.union == outer.union + bus.piop["Bus"] > outer.union
    for mode, profile in MODES.items():
        inner = stages.stage_a(profile, mode == "Zk")
        assert stages.compose(inner, bus).union <= LIMIT
        assert stages.transport(outer, mode)[0] <= 51_712
        assert (stages.transport(bus, mode)[0] + cost <= 51_712) == (log_slots == 7)
