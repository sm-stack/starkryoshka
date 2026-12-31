"""Exact admission of the two-child aggregate, against the compiled relation."""
from dataclasses import asdict, replace
from fractions import Fraction
from itertools import combinations_with_replacement
from pathlib import Path
import re

import pytest

from soundcalc_wrapper import aggregate as agg, rvm, vmless_core
from soundcalc_wrapper.profiles import LIMIT

RVM = Path(__file__).resolve().parents[2] / "core/rvm/src"


@pytest.fixture(scope="module")
def admitted():
    return agg.profiles()


def test_schedules_match_rust():
    source = (RVM / "proof.rs").read_text()
    work = dict(re.findall(r"\(true, (14|16)\) => &\[([\d, ]+)\],\n", source))
    for spec, base in ((agg.AGG_BRIDGE_N22, rvm.BRIDGE_N22), (agg.AGG_SHRINK_N20, rvm.SHRINK_N20)):
        assert [int(x) for x in work[str(spec.row_log)].split(",")] == \
            spec.profile.grinding_bits_queries
        # Same queries and geometry, so the same verifier.
        assert replace(spec.profile, explicit_m=0, grinding_bits_queries=[]) == \
            replace(base.profile, explicit_m=0, grinding_bits_queries=[])
        assert rvm.verifier_permutations(spec) == rvm.verifier_permutations(base)
        # m is the best integer for the schedule.
        def union(m):
            profile = replace(spec.profile, explicit_m=m)
            return rvm.analyze_rvm_layer(replace(spec, profile=profile)).union
        best = union(spec.profile.explicit_m)
        assert best < min(union(spec.profile.explicit_m - 1), union(spec.profile.explicit_m + 1))


def test_relation_matches_rust():
    key = (RVM / "aggregate.rs").read_text().split("pub const KEY", 1)[1].split("program:", 1)[0]
    fields = {k: int(v.replace("_", "")) for k, v in re.findall(r"(\w+): ([\d_]+),", key)}
    air = agg.AIR
    for name in ("row_log", "transcript", "chain", "restart"):
        assert fields[name] == getattr(air, name)
    permutations = 1 + fields["hash"] + fields["transcript"] + fields["chain"]
    start = 3 * permutations + permutations % 2
    rows = start + 2 * (fields["base_folds"] + fields["ext_folds"]) + sum(
        fields[k] for k in ("digits", "equality", "dots", "sboxes", "gates", "memory"))
    assert (rows, 16 * fields["memory"]) == (air.rows, air.cells)
    # Two standalone transcripts and the terminal block. Two sets of paths,
    # two chain keys and the commitment, two permutations each.
    assert air.restart == rvm.transcript_permutations(agg.AGG_SHRINK_N20)
    assert air.transcript == 2 * air.restart + 1
    assert air.chain == 2 * rvm.merkle_permutations(agg.AGG_SHRINK_N20) + 2 * 3
    # `aggregate_relation_size` measures these on the constraint polynomial.
    measured = (RVM / "aggregate/tests.rs").read_text()
    for pin in ("(CONSTRAINTS, CHIP_CONSTRAINTS), (82, 68)", "assert_eq!(DEGREE, 8)",
                "assert_eq!(TERMS, 24)", "assert_eq!(most.max(), Some(7))"):
        assert pin in measured
    assert (air.constraints, air.degree, air.terms_per_row, air.tuple_degree) == (82, 8, 24, 7)


def test_layer_errors():
    layer = agg.aggregate_layer()
    # The restart adds no constraint, so the generic envelope is exact.
    assert layer == rvm.analyze_rvm_layer(agg.AGG_BRIDGE_N22).union
    assert round(agg.bits(layer), 6) == 137.419651
    assert round(agg.bits(rvm.analyze_rvm_layer(agg.AGG_SHRINK_N20).union), 6) == 137.501087
    larger = replace(agg.AIR, constraints=90)
    assert agg.aggregate_layer(larger) - layer == pytest.approx(
        float(Fraction(8, rvm.GOLDILOCKS3.F)), rel=1e-6)
    for bad in (dict(rows=65537), dict(cells=32769), dict(degree=9), dict(row_log=17)):
        with pytest.raises(ValueError, match="exceeds its machine"):
            agg.aggregate_layer(replace(agg.AIR, **bad))


def test_every_pair_is_admitted(admitted):
    pairs = list(combinations_with_replacement(admitted, 2))
    assert len(admitted) == 15
    totals = {}
    for pair in pairs:
        layers = agg.compose([admitted[name] for name in pair])
        assert all(isinstance(e, (int, Fraction)) for e in layers.values())
        totals[pair] = sum(layers.values())
        assert 2 * totals[pair] <= LIMIT
    worst = max(totals, key=totals.get)
    assert worst == ("gkr-keccak full height Rate16 N26",) * 2
    assert round(agg.bits(totals[worst]), 6) == 129.004265
    # Without client errors: the wrapper envelope alone.
    wrapper = max(first for first, _ in admitted.values())
    total = sum(agg.compose([(wrapper, Fraction(0))] * 2).values())
    assert 2 * total <= LIMIT


def test_frozen_layers_are_charged_once(admitted):
    base = vmless_core.compose()
    layers = agg.compose([admitted["leanVM"], admitted["ZisK"]])
    for name in ("shrink n20", "fixed circuit n19", "Stage B n17"):
        assert layers[name] == base[name]
    assert layers["first proof 0"] == base["leanVM AIR n25 including bytecode opening"]
    assert len(layers) == 12


@pytest.mark.parametrize("bridge,child", [
    # The single-chain schedules, then the lightest candidate considered.
    (([18] * 4, 17), ([20, 18, 16], 6)),
    (([22, 20, 20, 20], 13), ([22, 20, 18], 5)),
])
def test_weaker_schedules_are_refused(monkeypatch, admitted, bridge, child):
    for name, (work, m) in (("AGG_BRIDGE_N22", bridge), ("AGG_SHRINK_N20", child)):
        spec = getattr(agg, name)
        monkeypatch.setattr(agg, name, replace(spec, profile=replace(
            spec.profile, grinding_bits_queries=work, explicit_m=m)))
    with pytest.raises(ValueError, match="below 129 bits"):
        agg.compose([admitted["gkr-keccak full height Rate16 N26"]] * 2)


def test_gates(admitted):
    pair = admitted["leanVM"]
    for wrong in ([], [pair], [pair] * 3, [pair] * 4):
        with pytest.raises(ValueError, match="exactly two"):
            agg.compose(wrong)
    with pytest.raises(ValueError, match="first proof 1 below 131 bits"):
        agg.compose([pair, (LIMIT / 8 + Fraction(1, 2**200), Fraction(0))])
    # The exact cutoff of the sum.
    zero = Fraction(0)
    spare = LIMIT / 2 - sum(agg.compose([(zero, zero)] * 2).values())
    layers = agg.compose([(zero, spare), (zero, zero)])
    assert 2 * sum(layers.values()) == LIMIT
    with pytest.raises(ValueError, match="below 129 bits"):
        agg.compose([(zero, spare + Fraction(1, 2**400)), (zero, zero)])


def test_expected_work():
    assert agg.expected_work() == 157_286_400
    assert asdict(agg.AIR)["rows"] == 16_418
