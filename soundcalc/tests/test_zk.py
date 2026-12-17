import pytest

from soundcalc_wrapper.field import P
from soundcalc_wrapper.profiles import load_profiles, verify
from soundcalc_wrapper.zk import check_mask_rank, zk_dof_requirement


@pytest.mark.parametrize("n,expected", [(14, 607), (16, 740), (18, 1056), (20, 1093)])
def test_zk_minimum(n, expected):
    whir = verify(load_profiles()[f"n{n}_128bit_jbr.json"]).whir
    assert zk_dof_requirement(whir, blinding_dof=expected) == expected
    assert zk_dof_requirement(whir, c_piop=65) == expected + 1
    with pytest.raises(ValueError, match="insufficient"):
        zk_dof_requirement(whir, blinding_dof=expected - 1)


def test_joint_rank_over_proth191():
    assert check_mask_rank([[5], [9]], [[1, 0], [0, 1]]) == 0
    assert check_mask_rank([[5], [10 + P]], [[1, 1], [2, 2]]) == 1
    with pytest.raises(ValueError, match="span"):
        check_mask_rank([[5], [11]], [[1, 1], [2, 2]])
    with pytest.raises(ValueError, match="rectangular"):
        check_mask_rank([[1], [1]], [[1], [0, 1]])


def test_shifted_lagrange_openings():
    # Four table entries. Only the last two coordinates are random.
    omega = pow(5, 1 << 187, P)
    points = [pow(omega, j, P) for j in range(4)]

    def row(x):
        return [
            (pow(x, 4, P) - 1) * h * pow(4 * (x - h), -1, P) % P
            for h in points
        ]

    rows = [row(2 * h) for h in points[:2]]
    a, b = [r[:2] for r in rows], [r[2:] for r in rows]
    assert check_mask_rank(a, b) == 0
    # A live table opening leaks even with three independent mask seeds.
    with pytest.raises(ValueError, match="span"):
        check_mask_rank([[1]], [[0, 0, 0]])


@pytest.mark.parametrize("n,minimum", [(14, 735), (16, 868), (18, 1184), (20, 1221)])
def test_expanded_whir(n, minimum):
    profile = load_profiles()[f"n{n}_128bit_jbr.json"]
    private = verify(profile, expanded=True)
    assert private.whir.log_degrees[0] == n + 1
    assert private.whir.log_domain_sizes[0] == n + 1 + profile.log_inv_rate
    assert private.bits >= 128 and private.minimum >= 128 and private.oods_bits >= 128
    assert zk_dof_requirement(private.whir, blinding_dof=2**n) == minimum
    with pytest.raises(ValueError, match="insufficient"):
        zk_dof_requirement(private.whir, blinding_dof=minimum - 1)


@pytest.mark.parametrize("n", [14, 16, 18, 20])
@pytest.mark.parametrize("batch", [1, 2])
@pytest.mark.parametrize("private", [False, True])
def test_unified_union(n, batch, private):
    from dataclasses import replace
    from soundcalc_wrapper.profiles import LIMIT, analyze

    profile = load_profiles()[f"n{n}_128bit_jbr.json"]
    for rows in ({n, 12} if n == 16 else {n}):
        result = verify(profile, expanded=private, batch_size=batch, row_log=rows)
        physical = replace(profile, log_degree=n + int(private))
        assert result.union == analyze(physical, batch_size=batch, row_log=rows).union
        assert result.union <= LIMIT
        assert ("batching" in result.errors) == (batch == 2)
        assert result.whir.config.hash_size_bits == 256
        assert result.piop == verify(profile, row_log=rows).piop
