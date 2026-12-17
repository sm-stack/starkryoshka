"""Offline golden vectors and optional live comparison at aa654545cf8c."""

import sys
from dataclasses import replace
from pathlib import Path

import pytest
from soundcalc_wrapper.field import PROTH191, P
from soundcalc_wrapper.profiles import load_profiles, verify
from soundcalc_wrapper.sizes import multiproof_bits, reference_bits
from soundcalc_wrapper.whir_jbr import WHIR, JohnsonBoundRegime

REF = Path(__file__).resolve().parents[2] / ".context/tmp/soundcalc-ref"
PROFILES = load_profiles()
N14 = PROFILES["n14_128bit_jbr.json"]


def close(actual, expected):
    # pytest.approx's default absolute tolerance would accept zero for every error.
    assert abs(actual / expected - 1) < 1e-12


@pytest.mark.parametrize(
    "m,expected",
    [
        (
            5,
            [
                2.5075623082633424e-41,
                1.2537811541317235e-41,
                6.268905770658917e-42,
                3.134452885329757e-42,
                2.156030199474371e-49,
                2.5529888254098825e-40,
                5.015123141410112e-41,
                2.5075615707051156e-41,
                1.2537807853526177e-41,
                6.268903926763686e-42,
                5.274770300433083e-41,
            ],
        ),
        (
            None,
            [
                1.8049877557015555e-36,
                9.024938778507781e-37,
                4.512469389253891e-37,
                2.256234694626947e-37,
                2.919371800673715e-43,
                5.492439845390485e-41,
                3.272841709368107e-36,
                1.6364208546840538e-36,
                8.182104273420274e-37,
                4.091052136710142e-37,
                1.3460542705105199e-41,
            ],
        ),
    ],
)
def test_offline_whir_vectors(m, expected):
    regime = JohnsonBoundRegime(PROTH191, explicit_m=m)
    assert regime.get_m(2**-12, 2**14) == (m or 51)
    for actual, golden in zip(WHIR(N14.config()).errors(regime).values(), expected, strict=True):
        close(actual, golden)


def test_offline_multiproof_vectors():
    vectors = {
        "n14_128bit_jbr.json": (280757, 287889),
        "comparison/n14_b10.json": (296117, 303937),
        "n16_128bit_jbr.json": (419485, 432780),
        "n18_128bit_jbr.json": (505536, 518984),
        "n20_128bit_jbr.json": (647064, 666059),
        "fast_test_only.json": (90252, 91652),
    }
    for name, p in PROFILES.items():
        w = WHIR(p.config())
        assert (reference_bits(w, True), reference_bits(w, False)) == vectors[name]


@pytest.fixture(scope="module")
def reference():
    if not REF.exists():
        pytest.skip("optional ethereum/soundcalc checkout absent")
    with pytest.MonkeyPatch.context() as patch:
        patch.setattr(sys, "dont_write_bytecode", True)
        patch.syspath_prepend(str(REF))
        from soundcalc.common import fields, utils
        from soundcalc.pcs import whir
        from soundcalc.proxgaps import johnson_bound

        assert Path(whir.__file__).resolve().is_relative_to(REF)
        yield whir, johnson_bound, fields.FieldParams("Proth191_3", P, 1, float(P), 189), utils


CONFIGS = {name: p.config() for name, p in PROFILES.items() if set(p.domain_shrink) == {1}}
CONFIGS["linear"] = replace(
    N14.config(),
    power_batching=False,
    batch_size=4,
    grinding_batching_phase=3,
    grinding_bits_ood=[2],
    num_ood_samples=[2],
    grinding_bits_folding=[[1, 2, 3], [4, 3, 2, 1]],
)
CONFIGS["unbatched"] = replace(N14.config(), batch_size=1, domain_shrink=None)


@pytest.mark.parametrize("name", CONFIGS)
@pytest.mark.parametrize("mode", ["explicit", "default", "fixed-gap"])
def test_reference(reference, name, mode):
    whir, johnson, field, _ = reference
    config = CONFIGS[name]
    kwargs = {key: value for key, value in vars(config).items() if key != "domain_shrink"}
    kwargs["field"] = field
    ref = whir.WHIR(whir.WHIRConfig(**kwargs))
    ours = WHIR(config)
    options = {}
    if mode == "explicit":
        options["explicit_m"] = PROFILES.get(name, N14).explicit_m
    elif mode == "fixed-gap":
        options["gap_to_radius"] = 0.001
    j = JohnsonBoundRegime(PROTH191, **options)
    r = johnson.JohnsonBoundRegime(field, **options)
    assert ours.log_degrees == ref.log_degrees
    assert ours.log_inv_rates == ref.log_inv_rates
    assert ours.log_grinding_overhead == ref.log_grinding_overhead
    assert ours.get_pcs_security_levels(j) == ref.get_pcs_security_levels(r)
    assert reference_bits(ours, True) == ref.get_expected_proof_size_bits()
    assert reference_bits(ours, False) == ref.get_proof_size_bits()
    expected = {}
    if config.batch_size > 1:
        expected["batching"] = ref._get_batching_error(r)
    for i, k in enumerate(config.folding_factors):
        if i:
            expected[f"OOD(i={i})"] = ref._epsilon_out(i, r)
            expected[f"Shift(i={i})"] = ref._epsilon_shift(i, r)
        for s in range(k + 1):
            code = ref._get_code_for_iteration_and_round(i, s)
            for method in (
                "get_m",
                "get_proximity_parameter",
                "get_max_list_size",
                "get_error_linear",
            ):
                close(getattr(j, method)(*code), getattr(r, method)(*code))
            for method in ("get_error_multilinear", "get_error_powers"):
                close(getattr(j, method)(*code, 7), getattr(r, method)(*code, 7))
            if s:
                expected[f"fold(i={i},s={s})"] = ref._epsilon_fold(i, s, r)
    expected["fin"] = ref._epsilon_final(r)
    actual = ours.errors(j)
    assert actual.keys() == expected.keys()
    for key, value in expected.items():
        close(actual[key], value)


def test_reference_sibling_widths(reference):
    utils = reference[-1]
    for depth in range(1, 7):
        for q in range(1, 2**depth + 1):
            for width in (24, 191, 384):
                for expected in (True, False):
                    assert multiproof_bits(depth, q, width, expected) == (
                        utils.get_size_of_merkle_multi_proof_bits(
                            2**depth, q, 1, width, 256, expected
                        )
                    )

@pytest.mark.parametrize("n", [14, 16, 18, 20])
@pytest.mark.parametrize("batch", [1, 2])
@pytest.mark.parametrize("private", [False, True])
def test_unified_reference(reference, n, batch, private):
    """Compare the actual one- and two-tree physical schedules to upstream."""
    whir, johnson, field, _ = reference
    p = PROFILES[f"n{n}_128bit_jbr.json"]
    result = verify(p, expanded=private, batch_size=batch)
    params = dict(vars(result.whir.config))
    assert params.pop("domain_shrink") == [1] * params["num_iterations"]
    assert params["log_degree"] == n + int(private)
    assert params["batch_size"] == batch
    params["field"] = field
    ref = whir.WHIR(whir.WHIRConfig(**params))
    regime = johnson.JohnsonBoundRegime(field, explicit_m=p.explicit_m)
    ours = JohnsonBoundRegime(PROTH191, explicit_m=p.explicit_m)
    assert ref.get_pcs_security_levels(regime) == result.whir.get_pcs_security_levels(ours)
    assert ref.get_proof_size_bits() == reference_bits(result.whir, False)
    assert ref.get_expected_proof_size_bits() == reference_bits(result.whir, True)
