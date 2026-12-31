"""Exact admission of both aggregates, against the compiled relations."""
from dataclasses import asdict, replace
from fractions import Fraction
from itertools import combinations_with_replacement, product
import os
from pathlib import Path
import re

import pytest

from soundcalc_wrapper import aggregate as agg, gkr_keccak, leanpcs, rvm, track2, vmless_core
from soundcalc_wrapper.field import P
from soundcalc_wrapper.profiles import LIMIT

WORST = "gkr-keccak full height Rate16 N26"
WORST4 = f"{WORST}, more work"
ROOT = Path(__file__).resolve().parents[2]
RVM = ROOT / "core/rvm/src"
LEAN = ROOT / "formal/rvm/Rvm/Compiled"
PINS = ROOT / "tarn/l1-verifier/soundness/BeepVmless/Pins.lean"


@pytest.fixture(scope="module")
def admitted():
    return agg.profiles()


@pytest.fixture(scope="module")
def admitted4():
    return agg.profiles4()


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


def test_public_terms_match_rust():
    """LogUp has one public term for each public word of either aggregate."""
    words = re.findall(r"^pub const PUBLIC_WORDS: usize = (\d+);$",
                       (RVM / "air.rs").read_text(), flags=re.M)
    assert words == ["9"]
    assert agg.AIR.public_terms == agg.AIR4.public_terms == rvm.RVM_PUBLIC_TERMS == 9


def test_layer_errors():
    layer = agg.aggregate_layer()
    # The restart adds no constraint, so the generic envelope is exact.
    assert layer == rvm.analyze_rvm_layer(agg.AGG_BRIDGE_N22).union
    assert round(agg.bits(layer), 6) == 137.419651
    assert round(agg.bits(rvm.analyze_rvm_layer(agg.AGG_SHRINK_N20).union), 6) == 137.501087
    larger = replace(agg.AIR, constraints=90)
    # Eight more constraints, with the inflation by 24 bits of work.
    work = 1 + Fraction((1 << 24) - 1, P)
    assert agg.aggregate_layer(larger) - layer == Fraction(8, rvm.GOLDILOCKS3.F) * work
    for bad in (dict(rows=65537), dict(cells=32769), dict(degree=9), dict(row_log=17)):
        with pytest.raises(ValueError, match="exceeds its machine"):
            agg.aggregate_layer(replace(agg.AIR, **bad))


def test_every_pair_is_admitted(admitted):
    pairs = list(combinations_with_replacement(admitted, 2))
    assert len(admitted) == 15
    totals = {}
    for pair in pairs:
        layers = agg.compose([admitted[name] for name in pair])
        assert all(type(e) is Fraction for e in layers.values())
        totals[pair] = sum(layers.values())
        assert 2 * totals[pair] <= LIMIT
    worst = max(totals, key=totals.get)
    assert worst == (WORST,) * 2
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
        agg.compose([admitted[WORST]] * 2)


@pytest.mark.parametrize("name,one,two", [
    (WORST, 128.960545, 128.918111),
    # The largest error among the profiles without a client.
    ("leanPCS Rate4", 129.020506, 128.976298),
])
def test_single_chain_bridges_are_refused(admitted, name, one, two):
    """The key of a child with a `BRIDGE_N22` bridge is the single-chain key."""
    if name != WORST:
        assert admitted[name] == max(p for p in admitted.values() if p[1] == 0)
    pair = [admitted[name]] * 2
    strong = agg.compose(pair)
    weak = agg.layer_errors(pair, bridge=rvm.BRIDGE_N22)
    changed = {k for k in weak if weak[k] != strong[k]}
    assert changed == {"bridge n22 0", "bridge n22 1"}
    assert round(agg.bits(sum(weak.values())), 6) == two
    mixed = strong | {"bridge n22 1": weak["bridge n22 1"]}
    assert round(agg.bits(sum(mixed.values())), 6) == one
    with pytest.raises(ValueError, match="below 129 bits"):
        agg.compose(pair, bridge=rvm.BRIDGE_N22)


def test_pairs_that_fit_above_single_chain_bridges(admitted, admitted4):
    """Two `BRIDGE_N22` bridges refuse all pairs of equal children but three.

    Lean proves this and the pairs within each group. The mixed pairs, which have
    no theorem, are the reason why the policy has no exceptions.
    """
    def total(*names):
        return sum(agg.layer_errors([admitted[n] for n in names], bridge=rvm.BRIDGE_N22).values())
    fits = {n: round(agg.bits(total(n, n)), 6) for n in admitted if 2 * total(n, n) <= LIMIT}
    assert fits == {"leanVM": 129.019383, "ZisK": 129.027798, "leanPCS Rate16": 129.027649}
    assert set(fits) == set(admitted) & set(admitted4)
    mixed = [2 * total(a, b) <= LIMIT for a in fits for b in admitted if b not in fits]
    assert (mixed.count(True), mixed.count(False)) == (15, 21)


def test_leanpcs_clients_are_not_admitted(admitted):
    """The admitted leanPCS profiles cover the wrapper alone."""
    full = agg.leanpcs_end_to_end()
    for name, (first, client) in full.items():
        assert admitted[name] == (first, 0) and client > 0

    def total(*pair):
        return round(agg.bits(sum(agg.layer_errors(pair).values())), 6)
    rate16, rate4 = full["leanPCS Rate16"], full["leanPCS Rate4"]
    worst = admitted[WORST]
    refused = {
        (rate16, rate16): 128.946266, (rate4, rate4): 128.948039,
        (rate16, rate4): 128.947152,
        (rate16, worst): 128.974974, (rate4, worst): 128.975878,
    }
    for pair, bits in refused.items():
        assert total(*pair) == bits
        with pytest.raises(ValueError, match="below 129 bits"):
            agg.compose(pair)
    # Next to a gkr-keccak child, the size of its first proof decides.
    for client in full.values():
        for name, child in admitted.items():
            if name.startswith("gkr-keccak"):
                fits = 2 * sum(agg.layer_errors((client, child)).values()) <= LIMIT
                assert fits == name.endswith("N25"), name


def test_equality_cap(admitted):
    """The cap is asserted by a Rust test. The bound does not depend on it."""
    source = (RVM / "gkr_keccak/tests.rs").read_text()
    assert f"assert!(exec.equalities() <= {agg.EQUALITY_CAP}," in source

    def total(checks):
        child = max((agg._split(gkr_keccak.indexed(
            1 << batch, index, 1 << 20, checks, leanpcs.RATE16, track2.N26))
            for batch in range(6, 17) for index in range(16, 27)), key=sum)
        return child, agg.bits(sum(agg.compose([child] * 2).values()))
    child, capped = total(agg.EQUALITY_CAP)
    assert child == admitted[WORST]
    more, bits = total(10**6)
    assert sum(more) > sum(child)
    assert round(bits, 9) == round(capped, 9)


@pytest.mark.parametrize("slot,name", [(0, "first proof 1"), (1, "client 1")])
def test_contributions_are_exact(admitted, slot, name):
    good = admitted["leanVM"]
    def child(value):
        return tuple(value if i == slot else x for i, x in enumerate(good))
    for wrong in (0.0, 2.0**-140, float("nan"), True, False, None, "0"):
        with pytest.raises(TypeError, match=f"{name} is not an exact fraction"):
            agg.compose([good, child(wrong)])
    for wrong in (-1, Fraction(-1, 2**200)):
        with pytest.raises(ValueError, match=f"{name} is negative"):
            agg.compose([good, child(wrong)])
    layers = agg.compose([good, child(0)])
    assert type(layers[name]) is Fraction and layers[name] == 0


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


def total4(*children):
    return round(agg.bits(sum(agg.layer_errors4(children).values())), 6)


def test_relation4_matches_rust():
    source = (RVM / "aggregate.rs").read_text()
    source = source.split("impl Aggregate4 {", 1)[1].split("pub const SHRINK_PROGRAM", 1)[0]
    assert "policy: Policy::AGG_BRIDGE_N22," in source
    fields = {k: int(v.replace("_", "")) for k, v in re.findall(r"(\w+): ([\d_]+),", source)}
    restarts = re.search(r"restarts: \[([\d, ]+)\],", source)
    air = agg.AIR4
    for name in ("row_log", "transcript", "chain"):
        assert fields[name] == getattr(air, name)
    assert tuple(int(x) for x in restarts[1].split(",")) == air.restarts == (201, 402, 603)
    permutations = 1 + fields["hash"] + fields["transcript"] + fields["chain"]
    start = 3 * permutations + permutations % 2
    rows = start + 2 * (fields["base_folds"] + fields["ext_folds"]) + sum(
        fields[k] for k in ("digits", "equality", "dots", "sboxes", "gates", "memory"))
    assert (rows, 16 * fields["memory"]) == (air.rows, air.cells) == (32_751, 24_672)
    # Four standalone transcripts and the terminal block. Four sets of paths,
    # four chain keys and two commitment steps, two permutations each.
    one = rvm.transcript_permutations(agg.AGG_SHRINK_N20)
    assert air.restarts == (one, 2 * one, 3 * one)
    assert air.transcript == 4 * one + 1
    assert air.chain == 4 * rvm.merkle_permutations(agg.AGG_SHRINK_N20) + 2 * (4 + 2)
    # Both relations are measured by the same function, with the same result.
    four = (RVM / "aggregate/tests/four.rs").read_text()
    assert "relation_size(&Aggregate4::KEY);" in four
    assert "(32_751, 24_672)" in four and "[201, 402, 603]" in four
    size = ("row_log", "constraints", "degree", "terms_per_row", "public_terms", "tuple_degree")
    assert [getattr(air, k) for k in size] == [getattr(agg.AIR, k) for k in size]
    assert agg.aggregate_layer(air) == agg.aggregate_layer()
    for bad in (dict(rows=65537), dict(cells=32769), dict(degree=9), dict(row_log=17)):
        with pytest.raises(ValueError, match="exceeds its machine"):
            agg.aggregate_layer(replace(air, **bad))


def test_first_proof_schedules_match_rust():
    source = (RVM.parents[1] / "whir/src/lib.rs").read_text()
    for name, spec, base in (("DUAL_N25_WORK18", track2.AGG4_N25, track2.N25),
                             ("DUAL_N26_WORK22", track2.AGG4_N26, track2.N26)):
        body = source.split(f"pub const {name}: ", 1)[1].split("};", 1)[0]
        work, count = re.search(r"grinding_bits_queries: &\[(\d+); (\d+)\],", body).groups()
        assert spec.grinding_bits_queries == [int(work)] * int(count)
        assert f"..DUAL_N{spec.log_degree}\n" in body and body.count(":") == 1
        # Same queries and geometry, so the same bridge.
        assert replace(spec, explicit_m=0, grinding_bits_queries=[]) == \
            replace(base, explicit_m=0, grinding_bits_queries=[])
        def union(m):
            return leanpcs.dedicated(replace(spec, explicit_m=m))
        best = union(spec.explicit_m)
        assert best < min(union(spec.explicit_m - 1), union(spec.explicit_m + 1))
    alias = (RVM / "proof/late.rs").read_text()
    assert "DUAL_N25_WORK18 as AGG4_N25" in alias and "DUAL_N26_WORK22 as AGG4_N26" in alias


def test_every_batch_of_four_is_admitted(admitted, admitted4):
    assert len(admitted4) == 17
    single = {"leanVM", "ZisK", "leanPCS Rate16"}
    assert {n for n in admitted4 if not n.endswith(", more work")} == single
    assert all(admitted4[name] == admitted[name] for name in single)
    # Four equal children of every profile, through the whole admission.
    equal = {}
    for name, child in admitted4.items():
        layers = agg.compose4([child] * 4)
        assert all(type(e) is Fraction for e in layers.values())
        assert len(layers) == 4 * 4 + 4
        equal[name] = sum(layers.values())
        assert 2 * equal[name] <= LIMIT
    worst = max(equal, key=equal.get)
    assert worst == WORST4
    assert round(agg.bits(equal[worst]), 6) == 129.004061
    # The sum is linear, so every batch is a mean of batches of equal children.
    batches = list(combinations_with_replacement(admitted4, 4))
    assert len(batches) == 4845
    for batch in batches:
        assert 2 * sum(equal[name] for name in batch) <= 4 * LIMIT
    for batch in batches[::97] + [(worst, "leanVM", worst, "ZisK")]:
        layers = agg.compose4([admitted4[name] for name in batch])
        assert 4 * sum(layers.values()) == sum(equal[name] for name in batch)


@pytest.mark.parametrize("name,bits", [
    ("leanVM", 129.045313), ("ZisK", 129.062501), ("leanPCS Rate16", 129.062194),
    ("SP1 v2, more work", 129.130505), ("leanPCS Rate4, more work", 129.130505),
    ("gkr-keccak full height Rate16 N25, more work", 129.007359),
    ("gkr-keccak full height Rate4 N25, more work", 129.042030),
    (WORST4, 129.004061),
    ("gkr-keccak full height Rate4 N26, more work", 129.038653),
])
def test_bounds_of_four(admitted4, name, bits):
    assert total4(*[admitted4[name]] * 4) == bits


def test_single_chain_first_proofs_are_refused(admitted, admitted4):
    """A pair admits these children. Four of any of them are below 129 bits."""
    weak = {n: c for n, c in admitted.items() if n not in admitted4}
    assert len(weak) == 12
    assert {n for n in weak if not n.startswith("gkr-keccak")} == {"SP1 v2", "leanPCS Rate4"}
    for name, child in weak.items():
        agg.compose([child] * 2)
        with pytest.raises(ValueError, match="below 129 bits"):
            agg.compose4([child] * 4)
        assert sum(admitted4[f"{name}, more work"]) < sum(child)
    assert total4(*[weak[WORST]] * 4) == 128.846095
    assert total4(*[weak["gkr-keccak full height Rate16 N25"]] * 4) == 128.941360
    assert total4(*[weak["SP1 v2"]] * 4) == 128.958898
    # One weak first proof next to three of the admitted worst case.
    for name in (WORST, "gkr-keccak indexed Rate16 N25"):
        for slot in range(4):
            children = [admitted4[WORST4]] * 4
            children[slot] = weak[name]
            with pytest.raises(ValueError, match="below 129 bits"):
                agg.compose4(children)


@pytest.mark.parametrize("work", [[20] * 5, [22, 20, 20, 20, 20], [22, 22, 20, 20, 20]])
def test_less_work_in_the_large_first_proof_is_refused(work):
    """Full-height Rate16 N26 with 22 bits in none, one or two of its five rounds.

    Each of these three schedules fails with its best Johnson m of 6..=15.
    """
    client = agg.profiles4()[WORST4][1]
    def first(m):
        profile = replace(track2.N26, explicit_m=m, grinding_bits_queries=work)
        return leanpcs.dedicated(profile, active_rows=1 << 20, equalities=agg.EQUALITY_CAP)
    best = min(map(first, range(6, 16)))
    with pytest.raises(ValueError, match="below 129 bits"):
        agg.compose4([(best, client)] * 4)


def test_single_chain_bridges_are_refused_for_four(admitted4):
    child = admitted4[WORST4]
    strong = agg.compose4([child] * 4)
    weak = agg.layer_errors4([child] * 4, bridge=rvm.BRIDGE_N22)
    changed = {k for k in weak if weak[k] != strong[k]}
    assert changed == {f"bridge n22 {i}" for i in range(4)}
    for name in changed:
        # One weak bridge is enough.
        assert 2 * sum((strong | {name: weak[name]}).values()) > LIMIT
    # No kind of child makes up for four weak bridges.
    for child in admitted4.values():
        with pytest.raises(ValueError, match="below 129 bits"):
            agg.compose4([child] * 4, bridge=rvm.BRIDGE_N22)


def test_leanpcs_clients_are_refused_for_four(admitted4):
    """With any work of the first proof. The client error alone is too large."""
    weak = agg.leanpcs_end_to_end()
    strong = agg.leanpcs_end_to_end(track2.AGG4_N25, track2.AGG4_N26)
    for full in (weak, strong):
        for batch in product(full.values(), repeat=4):
            assert 2 * sum(agg.layer_errors4(batch).values()) > LIMIT
        for child in full.values():
            with pytest.raises(ValueError, match="below 129 bits"):
                agg.compose4([child] * 4)
    assert [total4(*[c] * 4) for c in weak.values()] == [128.743742, 128.746827]
    assert [total4(*[c] * 4) for c in strong.values()] == [128.801122, 128.893735]
    free = [(Fraction(0), client) for _, client in strong.values()]
    for child in free:
        with pytest.raises(ValueError, match="below 129 bits"):
            agg.compose4([child] * 4)
    # One such child next to the worst gkr-keccak children does not fit either.
    for child in strong.values():
        with pytest.raises(ValueError, match="below 129 bits"):
            agg.compose4([child] + [admitted4[WORST4]] * 3)


def test_gates_of_four(admitted, admitted4):
    child = admitted4["leanVM"]
    for wrong in ([], [child] * 2, [child] * 3, [child] * 5, [child] * 8):
        with pytest.raises(ValueError, match="exactly four"):
            agg.compose4(wrong)
    with pytest.raises(ValueError, match="exactly two"):
        agg.compose([child] * 4)
    zero = Fraction(0)
    for slot in range(4):
        def batch(value, good=child):
            children = [good] * 4
            children[slot] = value
            return children
        with pytest.raises(TypeError, match=f"first proof {slot} is not an exact"):
            agg.compose4(batch((2.0**-140, zero)))
        with pytest.raises(TypeError, match=f"client {slot} is not an exact"):
            agg.compose4(batch((zero, False)))
        with pytest.raises(ValueError, match=f"client {slot} is negative"):
            agg.compose4(batch((zero, Fraction(-1, 2**200))))
        with pytest.raises(ValueError, match=f"first proof {slot} below 131 bits"):
            agg.compose4(batch((LIMIT / 8 + Fraction(1, 2**200), zero)))
        # The exact cutoff of the sum.
        spare = LIMIT / 2 - sum(agg.compose4([(zero, zero)] * 4).values())
        layers = agg.compose4(batch((zero, spare), (zero, zero)))
        assert 2 * sum(layers.values()) == LIMIT
        with pytest.raises(ValueError, match="below 129 bits"):
            agg.compose4(batch((zero, spare + Fraction(1, 2**400)), (zero, zero)))


def test_frozen_layers_are_charged_once_for_four(admitted4):
    base = vmless_core.compose()
    layers = agg.compose4([admitted4["leanVM"]] * 4)
    names = ("shrink n20", "fixed circuit n19", "Stage B n17")
    for name in names:
        assert layers[name] == base[name]
    # The share of the budget that is spent before the first child.
    share = 2 * sum(base[name] for name in names) / LIMIT
    assert round(float(share), 4) == 0.8786
    assert agg.expected_work(agg.ARITY4) == 285_212_672


def lean_budget(admitted, admitted4):
    """`Rvm/Compiled/Budget.lean`: the exact inputs of the Lean budget."""
    bridge = rvm.analyze_rvm_layer(agg.AGG_BRIDGE_N22)
    base = vmless_core.compose()
    work = max(agg.AGG_BRIDGE_N22.profile.grinding_bits_queries)
    pcs = bridge.union - sum(bridge.piop[k] for k in ("Work", "RVM-Zerocheck", "RVM-LogUp"))
    relations = [[getattr(air, k) for k in (
        "row_log", "rows", "cells", "constraints", "degree", "terms_per_row", "public_terms",
        "tuple_degree")] for air in (agg.AIR, agg.AIR4)]
    groups = {
        "admitted2": ("Every admitted child of an aggregate of two.", admitted),
        "admitted4": ("Every admitted child of an aggregate of four.", admitted4),
        "admittedBoth": ("The part of `admitted2` that is in `admitted4` as well.",
                         {n: c for n, c in admitted.items() if n in admitted4}),
        "refusedWeak4": ("The rest of `admitted2`. Batches of four need more work for these.",
                         {n: c for n, c in admitted.items() if n not in admitted4}),
        "leanpcsClient": ("leanPCS with the error of its client.", agg.leanpcs_end_to_end()),
        "leanpcsClientMoreWork": ("The same with the first proof work of `admitted4`.", {
            f"{name}, more work": child for name, child in
            agg.leanpcs_end_to_end(track2.AGG4_N25, track2.AGG4_N26).items()}),
    }

    def fraction(name, doc, x):
        assert type(x) is Fraction and x > 0
        return (f"/-- {doc} -/\ndef {name} : Q := ⟨\n"
                f"  {x.numerator},\n  {x.denominator},\n  by decide⟩\n")

    # Profiles share most of their errors. Each distinct value has one definition.
    names, values = {("client", Fraction(0)): "0"}, []
    for _, children in groups.values():
        for name, pair in children.items():
            for kind, x in zip(("first", "client"), pair):
                if (kind, x) not in names:
                    count = sum(k == kind for k, _ in names)
                    names[kind, x] = f"{kind}{count + (kind == 'first')}"
                    what = "First proof" if kind == "first" else "Client"
                    values.append(fraction(names[kind, x], f"{what} of {name}.", x))

    def child(name, pair):
        first, client = pair
        return f'⟨"{name}", {names["first", first]}, {names["client", client]}⟩'

    out = [
        "-- Generated by soundcalc/tests/test_aggregate.py. Do not edit.\n"
        "import Rvm.Rat\n\nnamespace Rvm.Compiled.Budget\n",
        "/-- Errors of the first proof of a child and of its client. A zero client error\n"
        "means that the profile covers the wrapper alone. -/\n"
        "structure Profile where\n  name : String\n  first : Q\n  client : Q\n",
        fraction("shrinkN20", "Shrink n20 of the frozen tail.", base["shrink n20"]),
        fraction("fixedN19", "Fixed circuit n19.", base["fixed circuit n19"]),
        fraction("stageBN17", "L1 verifier n17.", base["Stage B n17"]),
        fraction("aggBridgeN22", "Bridge of an aggregate leaf, `AGG_BRIDGE_N22`.", bridge.union),
        fraction("aggShrinkN20", "Child of an aggregate, `AGG_SHRINK_N20`.",
                 rvm.analyze_rvm_layer(agg.AGG_SHRINK_N20).union),
        fraction("singleBridgeN22", "Bridge of a single chain, `BRIDGE_N22`.",
                 rvm.analyze_rvm_layer(rvm.BRIDGE_N22).union),
        fraction("aggBridgePcs", "`AGG_BRIDGE_N22` without zerocheck, LogUp and work.", pcs),
        f"/-- Most bits of work of a round of `AGG_BRIDGE_N22`. -/\ndef work : Nat := {work}\n",
        "/-- Row bits, rows, cells, constraints, degree, terms per row, public terms and\n"
        "tuple degree of the aggregate of two, then of four. -/\n"
        + "".join(f"def relation{k} : List Nat := {r}\n" for k, r in zip((2, 4), relations)),
        fraction("aggregateLayer2", "`aggregate_layer(AIR)`.", agg.aggregate_layer(agg.AIR)),
        fraction("aggregateLayer4", "`aggregate_layer(AIR4)`.", agg.aggregate_layer(agg.AIR4)),
        *values,
    ]
    for name, (doc, children) in groups.items():
        items = {n: child(n, pair) for n, pair in children.items()}
        label = {"admitted2": "worst2", "admitted4": "worst4"}.get(name)
        if label:
            worst = max(children, key=lambda n: sum(children[n]))
            out.append(f"/-- The largest error in `{name}`. -/\n"
                       f"def {label} : Profile := {items[worst]}\n")
            items[worst] = label
        out.append(f"/-- {doc} -/\ndef {name} : List Profile := [\n  "
                   + ",\n  ".join(items.values()) + "]\n")
    return "\n".join(out) + "\nend Rvm.Compiled.Budget\n"


def test_lean_budget_in_sync(admitted, admitted4):
    """`formal/rvm` proves its bounds from these fractions.

    Set UPDATE_LEAN_EXPORTS=1 to regenerate the module.
    """
    path = LEAN / "Budget.lean"
    text = lean_budget(admitted, admitted4)
    if os.environ.get("UPDATE_LEAN_EXPORTS") == "1":
        path.write_text(text, encoding="utf-8")
    assert path.read_bytes() == text.encode(), "regenerate with UPDATE_LEAN_EXPORTS=1"


def test_lean_budget_matches_the_l1_pins():
    """Both Lean packages use the same frozen tail. S-28 proves its last two layers."""
    def fractions(path, pattern):
        text = path.read_text(encoding="utf-8")
        return {name: Fraction(int(n), int(d)) for name, n, d in re.findall(pattern, text)}
    pins = fractions(PINS, r"def (\w+) : ℚ :=\n  (\d+) /\n  (\d+)\n")
    budget = fractions(LEAN / "Budget.lean", r"def (\w+) : Q := ⟨\n  (\d+),\n  (\d+),\n")
    base = vmless_core.compose()
    for name, pin, layer in (
        ("shrinkN20", "shrink", "shrink n20"), ("fixedN19", "core", "fixed circuit n19"),
        ("stageBN17", "outer", "Stage B n17"), ("singleBridgeN22", "bridge", "bridge n22"),
    ):
        assert budget[name] == pins[pin] == base[layer], name


def test_relations_match_the_lean_machines():
    """The keys that `lean_export_in_sync` writes, in the order of `Layout::sizes`."""
    source = (LEAN / "Machines.lean").read_text(encoding="utf-8")
    machines = re.findall(r"def machine : (\w+) := ⟨⟨([\d, ]+)⟩, ([\d, ]+)⟩\n", source)
    assert [kind for kind, _, _ in machines] == ["Aggregate", "Aggregate4"]
    for (_, layout, restarts), air in zip(machines, (agg.AIR, agg.AIR4)):
        (row_log, program_hash, transcript, chain, base_folds, ext_folds, digits, equality, dots,
         sboxes, gates, constants, memory) = map(int, layout.split(","))
        assert (row_log, transcript, chain) == (air.row_log, air.transcript, air.chain)
        expected = air.restarts if air is agg.AIR4 else (air.restart,)
        assert tuple(map(int, restarts.split(","))) == expected
        permutations = 1 + program_hash + transcript + chain
        start = 3 * permutations + permutations % 2
        rows = start + 2 * (base_folds + ext_folds) + digits + equality + dots + sboxes + gates
        assert 3 * program_hash == rows - start + 4 * constants
        assert (rows + memory, 16 * memory) == (air.rows, air.cells)
