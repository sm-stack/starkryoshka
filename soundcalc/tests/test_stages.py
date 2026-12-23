"""Goldilocks³ composition and wire accounting, independent of G2 proof files."""

from dataclasses import replace
from fractions import Fraction

import pytest
from soundcalc_wrapper import poseidon2 as p2
from soundcalc_wrapper import stages
from soundcalc_wrapper.field import GOLDILOCKS3, P
from soundcalc_wrapper.profiles import LIMIT

MODES, B = stages.profiles()


def test_poseidon2():
    assert (p2.RF, p2.RP, p2.RATE, p2.DIGEST) == (8, 22, 12, 4)
    assert 127.99999999 < p2.verify() < 128
    assert len(p2.constants(12)) == 118
    assert len(p2.constants(16)) == 150
    # Plonky3 0.8.0 default Goldilocks permutation.
    assert p2.permute(range(12)) == [
        0xF292AB67C0F14B03,
        0x0A32F1B37656544C,
        0x053C61AB895498DE,
        0x02FF92E55B196FFB,
        0x58176E8F6F58CAB2,
        0xB0AA1206E7AEC0F8,
        0xE90C13F3DCE83CA4,
        0xF4DA15333EDF39C2,
        0x23B701C053C2CA6C,
        0xD233D593DCDFBF58,
        0x4EFFA5F9516FB52E,
        0x0AAF4489F1F40166,
    ]
    children = [range(i, i + 4) for i in (1, 5, 9, 13)]
    # crates/merkle quaternary::tests::compression_vector.
    assert p2.compress(children) == (
        8769091603514847693,
        11842836860628180383,
        5708462732517125918,
        7831541499436414714,
    )
    with pytest.raises(ValueError):
        p2.compress(children[:3])
    with pytest.raises(ValueError):
        p2.compress([[P] * 4] * 4)


@pytest.mark.parametrize("change", [{"partial": 21}, {"digest": 3}, {"diag": [1] * 16}])
def test_invalid_poseidon(change):
    with pytest.raises(ValueError):
        p2.verify(**change)


@pytest.mark.parametrize(
    "mode,counts,air",
    [
        # The native verifier also hashes its 12-block description each run.
        ("NonZk", (103, 120, 321), (103, 608, 1898, 1591)),
        ("Zk", (137, 110, 328), (137, 631, 1961, 1470)),
    ],
)
def test_composition(mode, counts, air):
    private = mode == "Zk"
    inner = stages.stage_a(MODES[mode], private)
    outer = stages.stage_b(B)
    assert stages.permutations(inner, private) == counts
    duplicate = [[0] * q for q in MODES[mode].num_queries]
    assert stages.permutations(inner, private, duplicate) == (
        counts[0],
        7,
        24 if private else 22,
    )
    assert set(inner.piop) == {"GKR", "Terminal", "Work"}
    assert inner.piop["Terminal"] == Fraction(30 if private else 29, GOLDILOCKS3.F)
    assert inner.piop["Work"] < inner.union * Fraction(1, 2**37)
    layout = stages.layout(inner.whir, private)
    assert (
        layout.transcript,
        layout.permutations,
        layout.rows,
        layout.claims,
    ) == air
    assert layout.rows <= 2**stages.ROW_LOG
    assert set(outer.piop) == {"Zerocheck", "Functional"}
    assert outer.piop["Functional"] == Fraction(
        stages.OPENINGS + 1591, GOLDILOCKS3.F
    )
    assert outer.whir.config.batch_size == inner.whir.config.batch_size == 1
    result = stages.compose(inner, outer)
    assert result.union == inner.union + outer.union <= LIMIT
    with pytest.raises(ValueError, match="union"):
        stages.compose(replace(inner, union=LIMIT), outer)
    with pytest.raises(ValueError):
        stages.stage_a(replace(MODES[mode], num_queries=[17, 14]), private)


@pytest.mark.parametrize(
    "profile,rate,m,queries,bits,expected,maximum",
    [
        (B, 12, 3, [18, 14], (129.151634, 128.445877), 41924, 42736),
        (
            stages.gpu_profiles()[0],
            13,
            2,
            [16, 12],
            (129.210463, 128.481660),
            39265,
            39984,
        ),
        (
            stages.gpu_profiles()[1],
            14,
            1,
            [15, 12],
            (129.446879, 128.619632),
            39274,
            39952,
        ),
    ],
)
def test_schedules(profile, rate, m, queries, bits, expected, maximum):
    assert (profile.log_inv_rate, profile.explicit_m, profile.num_queries) == (
        rate,
        m,
        queries,
    )
    outer = stages.stage_b(profile, gpu=rate > 12)
    assert outer.whir.log_degrees == [17, 12, 8]
    assert sum(w > 0 for w in outer.whir.grinding) == 2
    for mode, target in zip(("NonZk", "Zk"), bits, strict=True):
        inner = stages.stage_a(MODES[mode], mode == "Zk")
        result = stages.compose(inner, outer)
        assert result.union <= LIMIT and round(result.bits, 6) == target
        # Two private coins and one more WHIR coin.
        extra = 72 if mode == "Zk" else 0
        assert stages.transport(outer, mode, True)[0] == expected + extra
        assert stages.transport(outer, mode)[0] == maximum + extra
        # One distinct opening per tree. Each path has height n+b-5.
        draws = [[0] * q for q in queries]
        fixed = stages.piop_bytes(mode) + 24 * (18 + 1 + 256) + 16 + 32 * 2
        assert stages.exact_size(
            outer, mode, draws
        ) == fixed + 32 * 8 + 16 * 24 + 64 * (rate + 12)
        with pytest.raises(ValueError):
            stages.exact_size(outer, mode, draws[:1])
        spread = [
            [int(f"{i:0{rate + 12}b}"[::-1], 2) for i in range(q)] for q in queries
        ]
        assert stages.exact_size(outer, mode, spread) == maximum + extra
    if rate > 12:
        with pytest.raises(ValueError):
            stages.stage_b(profile)


@pytest.mark.parametrize(
    "change",
    [
        {"log_inv_rate": 12},
        {"domain_shrink": [2, 1]},
        {"insecure_test_only": True},
        {"grinding_bits_queries": [25, 24]},
        {"num_queries": [33, 16]},
        {"hash_size_bits": 224},
    ],
)
def test_invalid_inner(change):
    with pytest.raises(ValueError):
        stages.stage_a(replace(MODES["NonZk"], **change), False)


@pytest.mark.parametrize(
    "change",
    [
        {"log_degree": 16},
        {"num_queries": [17, 14]},
        {"hash_size_bits": 224},
        {"grinding_bits_folding": [[12] * 5, [12] * 4]},
        {"grinding_bits_queries": [34, 32]},
    ],
)
def test_invalid_outer(change):
    with pytest.raises(ValueError):
        stages.stage_b(replace(B, **change))


def test_abi_transport():
    proof = bytes([1]) * stages.transport(stages.stage_b(B), "Zk")[0]
    size, gas, pectra, floor, future = stages.calldata(proof, bytes(32), bytes(32))
    assert size == 164 + 32 * ((len(proof) + 31) // 32)
    assert pectra == 21000 + gas * 10 // 4 < floor == 21000 + 40 * size
    assert future == 21000 + 64 * size


@pytest.mark.parametrize("mode", MODES)
def test_path_model(mode):
    from soundcalc_wrapper.sizes import trees

    private = mode == "Zk"
    inner = stages.stage_a(MODES[mode], private)
    # A maximally spread quaternary opening uses 4 parent slots per
    # visited node, minus every child already computed along a path.
    _, _, parents = stages.permutations(inner, private)
    q0, q1 = inner.whir.config.num_queries
    siblings = 3 * parents + len(list(trees(inner.whir))) - q0 - q1
    maximum = q0 * 32 * 8 + q1 * 16 * 24 + 32 * siblings
    assert (
        stages.stage_a_opening_bytes(inner, True)
        < stages.stage_a_opening_bytes(inner, False)
        == maximum
    )


@pytest.mark.parametrize("mode", MODES)
def test_stage_a_bytes(mode):
    from soundcalc_wrapper.sizes import proof_size

    private = mode == "Zk"
    inner = stages.stage_a(MODES[mode], private)
    proof = proof_size(inner.whir, False)
    n = 16 + private
    terminal = 1 << (n - 9)
    messages = 12 * 8 + 16 + 2 * private + 2 * n + 1 + terminal
    assert (
        proof.total
        == stages.stage_a_opening_bytes(inner, False) + 2 * 32 + 2 * 8 + messages * 24
    )
