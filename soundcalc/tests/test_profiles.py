import json
import math
from dataclasses import replace
from fractions import Fraction
from itertools import product

import pytest
from soundcalc_wrapper import cli, codegen
from soundcalc_wrapper.field import GOLDILOCKS3, Field, P, verify_field
from soundcalc_wrapper.gas_model import FRONTIER_BYTES, estimate, keccak, memory_cost
from soundcalc_wrapper.profiles import LIMIT, PARAMS, analyze, load_profiles, verify
from soundcalc_wrapper.sizes import multiproof_bits, piop_bytes, piop_rounds, proof_size
from soundcalc_wrapper.whir_jbr import WHIR, JohnsonBoundRegime

PROFILES = load_profiles()
N14 = PROFILES["n14_128bit_jbr.json"]
N16 = PROFILES["n16_128bit_jbr.json"]
FAST = PROFILES["fast_test_only.json"]


@pytest.mark.parametrize(
    "profile", [p for p in PROFILES.values() if not p.insecure_test_only]
)
def test_production(profile):
    a = verify(profile)
    assert profile.hash_size_bits == 256
    assert a.minimum >= 128 and a.oods_bits >= 128 and a.bits >= 128
    assert max(a.errors.values()) <= LIMIT
    assert isinstance(a.union, Fraction) and a.union <= LIMIT
    assert set(a.piop) == {"GKR", "LogUp-GKR"}
    assert math.isclose(
        a.union,
        math.fsum([*a.errors.values(), *a.piop.values()]),
        rel_tol=1e-12,
        abs_tol=0,
    )
    for i in range(1, len(profile.folding_factors)):
        n = 2 ** a.whir.log_degrees[i]
        domain = 2 ** a.whir.log_domain_sizes[i]
        ell2 = Fraction((2 * profile.explicit_m + 1) ** 2 * domain, 4 * n)
        assert a.oods[f"OOD(i={i})"] == ell2 * n / (2 * (P**3 - n - domain))
    expected, worst = proof_size(a.whir, True), proof_size(a.whir, False)
    assert expected.single < expected.dual <= worst.dual
    assert 0 < expected.saved and 0 < worst.saved
    assert (
        worst.dual
        == worst.base_fields * 8
        + worst.fields * 24
        + worst.digests * 32
        + worst.nonces * 8
    )
    assert worst.dual - worst.whir_bytes == piop_bytes(profile.log_degree)
    g = estimate(a.whir)
    assert g.total_bytes == 164 + 32 * math.ceil(worst.dual / 32)
    assert g.standard_tx_gas == 21_000 + 16 * g.total_bytes + g.execution
    assert g.l1_gas == max(g.standard_tx_gas, g.eip7623_floor)
    assert g.eip7623_floor == 21_000 + 40 * g.total_bytes
    assert g.safety_margin == 24 * g.total_bytes - g.execution
    assert g.eip7623_absorbed == (g.safety_margin >= 0)
    assert all(cost > 0 for cost in vars(g).values())


def test_gas_formulas_and_choice():
    assert FRONTIER_BYTES == 16384
    assert FRONTIER_BYTES <= 24576
    assert memory_cost(1024) == 5120
    assert keccak(1, 4, 32, 32) == 30 + 6 * 3
    assert keccak(1, 8, 8 * 24) == 30 + 6 * 7
    chosen = estimate(verify(N14).whir)
    alternative = estimate(verify(PROFILES["comparison/n14_b10.json"]).whir)
    assert chosen.l1_gas < alternative.l1_gas
    fast = estimate(analyze(FAST).whir)
    assert not fast.eip7623_absorbed and fast.l1_gas == fast.standard_tx_gas


def test_small_frontier_exhaustive():
    # Enumerate every query tuple. Rebuild only siblings below depth one.
    for q in (1, 2, 3):
        totals = []
        for positions in product(range(8), repeat=q):
            active = set(positions)
            siblings = 0
            for _ in range(2):
                siblings += sum((i ^ 1) not in active for i in active)
                active = {i // 2 for i in active}
            totals.append(q * 384 + siblings * 256)
        assert multiproof_bits(3, q, 384, True, 1) == math.ceil(
            sum(totals) / len(totals)
        )
        assert multiproof_bits(3, q, 384, False, 1) == max(totals)


def test_field_and_proth160_failure():
    verify_field()
    small = Field(1031 * 2**149 + 1, 149)
    assert (
        small.F.bit_length() == 160
        and pow(5, (small.F - 1) // 2, small.F) == small.F - 1
    )
    a = analyze(N16, small)
    assert a.errors["batching"] > LIMIT and a.minimum < 128 and a.bits < 128


def test_shrink_schedule():
    w = WHIR(replace(N16.config(), domain_shrink=[2, 1]))
    assert w.log_degrees == [16, 11, 7]
    assert w.log_inv_rates == [8, 11, 14]
    assert w.log_domain_sizes == [24, 22, 21]
    assert (
        w.errors(JohnsonBoundRegime(GOLDILOCKS3, explicit_m=15)) != analyze(N16).errors
    )


@pytest.mark.parametrize(
    "change",
    [
        {"domain_shrink": [2]},
        {"domain_shrink": [1, 3]},
        {"domain_shrink": [0, 1]},
        {"folding_factors": [5, 12]},
        {"grinding_bits_folding": [[0] * 5, [0]]},
        {"num_queries": [26, 0]},
        {"num_queries": [26, True]},
        {"num_ood_samples": [0]},
        {"grinding_bits_ood": [-1]},
        {"field": Field(P, 23)},
        {"field": Field(2**24 + 1, 24)},
        {"constraint_degree": 2},
        {"log_inv_rate": 0},
        {"batch_size": 0},
    ],
)
def test_invalid_rounds(change):
    with pytest.raises(ValueError):
        WHIR(replace(N16.config(), **change))


@pytest.mark.parametrize(
    "profile,reason",
    [
        (FAST, "test profile"),
        (replace(N16, hash_size_bits=25 * 8), "256"),
        (replace(N16, num_queries=[25, 18]), "Shift.*below 128"),
        (replace(N16, explicit_m=10), "union below 128"),
        (replace(N16, grinding_bits_queries=[25, 24]), "26/24"),
    ],
)
def test_verifier_and_codegen_fail_closed(profile, reason):
    with pytest.raises(ValueError, match=reason):
        verify(profile)
    with pytest.raises(ValueError, match=reason):
        codegen.render([N14, profile])


def test_union_is_independent_gate():
    a = analyze(replace(N16, explicit_m=10))
    assert a.minimum == 128 and a.union > LIMIT


def test_cli_rejects_bad_profile(monkeypatch, capsys):
    weak = replace(N16, num_queries=[25, 18])
    monkeypatch.setattr(cli, "load_profiles", lambda: {"weak.json": weak})
    monkeypatch.setattr("sys.argv", ["soundcalc_wrapper"])
    with pytest.raises(SystemExit) as exc:
        cli.main()
    assert "weak.json" in str(exc.value) and "128" in str(exc.value)
    assert not capsys.readouterr().out


def test_codegen_roundtrip(tmp_path, monkeypatch):
    codegen.generate(check=True)
    outputs = codegen.render(
        [PROFILES[f"n{n}_128bit_jbr.json"] for n in (14, 16, 18, 20)], test_only=FAST
    )
    rust, sol = outputs[codegen.RUST], outputs[codegen.SOLIDITY]
    assert rust.count("pub mod n") == 4
    assert "#[cfg(test)]\npub mod fast {" in rust
    assert "FAST" not in sol and "080808" not in sol
    for path in PARAMS.glob("n*_128bit_jbr.json"):
        data = json.loads(path.read_text())
        n = data["log_degree"]
        module = rust.split(f"pub mod n{n} {{")[1].split("}")[0]
        for field, value in data.items():
            if field == "insecure_test_only":
                assert value is False
                continue
            key = "JBR_M" if field == "explicit_m" else field.upper()
            literal = (
                f'hex"{bytes(value).hex()}"' if isinstance(value, list) else str(value)
            )
            assert f"N{n}_{key} = {literal};" in sol
            assert (
                f" = {value};" in module.split(f"pub const {key}:")[1].splitlines()[0]
            )
    stale = tmp_path / "crates/field/src/poseidon2_keys.rs"
    stale.parent.mkdir(parents=True)
    stale.write_text("stale")
    monkeypatch.setattr(codegen, "ROOT", tmp_path)
    with pytest.raises(ValueError, match="stale"):
        codegen.generate(check=True)
    assert stale.read_text() == "stale"


def test_one_stage_search():
    from soundcalc_wrapper.search import one_stage

    for p in PROFILES.values():
        if not p.insecure_test_only:
            assert one_stage(p.log_degree, p.log_inv_rate) == p


def test_gkr_wire_budget():
    assert piop_rounds(16) == 152
    assert piop_bytes(16) == 14616
    assert piop_bytes(16, private=True) == 15432
    assert piop_bytes(12, width=5) == 24 * (8 * 12 + 5) + 6912
    with pytest.raises(ValueError):
        piop_bytes(21)

    assert piop_bytes(12, width=16, private=True) == 10224
    assert piop_bytes(12, width=16) == 9600


@pytest.mark.parametrize("batch", [1, 2])
@pytest.mark.parametrize("private", [False, True])
def test_wide_gas_and_sizes(batch, private):
    w = verify(N16, expanded=private, batch_size=batch, row_log=12).whir
    opts = {"private": private, "row_log": 12, "width": 16}
    proof = proof_size(w, False, **opts)
    assert proof.total == (proof.single if batch == 1 else proof.dual)
    assert (
        proof.total
        == proof.base_fields * 8
        + proof.fields * 24
        + proof.digests * 32
        + 8 * proof.nonces
    )
    sparse = proof_size(w, False, linear=True, **opts)
    assert sparse.single == proof.single
    assert sparse.dual == proof.dual + (0 if private else 24)
    assert sparse.fields == proof.fields + int(batch == 2 and not private)
    assert proof.nonces == 2
    assert proof.piop == piop_bytes(12, width=16, private=private)
    g = estimate(w, **opts)
    assert (g.frontier == 0) == (batch == 1)
    assert g.total_bytes == 164 + 32 * math.ceil(proof.total / 32)
    assert g.eip7976_floor == 21_000 + 64 * g.total_bytes
    assert g.eip7976_margin == g.safety_margin + 24 * g.total_bytes
    assert g.eip7976_absorbed == (g.execution <= 48 * g.total_bytes)
    assert g.glamsterdam_gas == max(g.standard_tx_gas, g.eip7976_floor)
    expensive = replace(g, overhead=g.overhead + g.eip7976_margin + 1)
    assert not expensive.eip7976_absorbed and expensive.eip7976_margin == -1
    assert expensive.glamsterdam_gas == expensive.standard_tx_gas


def test_report(capsys):
    cli.report({"n16": N16})
    output = capsys.readouterr().out
    for setup in ("DirectEval", "CommittedTree"):
        for mode in ("NonZk", "Zk"):
            assert f"n16 wide | {mode} | {setup} | 12 | 16 | 90" in output
    assert "Pectra EIP-7623" in output and "Glamsterdam EIP-7976" in output
