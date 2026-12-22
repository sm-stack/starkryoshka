"""Offline golden vectors and optional live comparison at aa654545cf8c."""

import sys
from dataclasses import replace
from pathlib import Path

import pytest
from soundcalc_wrapper import stages
from soundcalc_wrapper.field import GOLDILOCKS3, P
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
            4,
            [
                3.4477227364728846e-42,
                1.723861368236603e-42,
                8.619306841183932e-43,
                4.309653420592884e-43,
                2.1548267102973595e-43,
                1.0774133551495974e-43,
                5.412348541717178e-50,
                3.8258327903363965e-40,
                5.516351845063683e-41,
                2.758175922531878e-41,
                1.3790879612659758e-41,
                5.971121440793278e-41,
            ],
        ),
        (
            None,
            [
                6.768704088608718e-37,
                3.38435204430436e-37,
                1.6921760221521805e-37,
                8.460880110760907e-38,
                4.2304400553804587e-38,
                2.1152200276902343e-38,
                4.379057704081755e-43,
                5.492439845390485e-41,
                1.0829926541254143e-35,
                5.414963270627072e-36,
                2.707481635313537e-36,
                1.319531683668504e-41,
            ],
        ),
    ],
)
def test_offline_whir_vectors(m, expected):
    regime = JohnsonBoundRegime(GOLDILOCKS3, explicit_m=m)
    assert regime.get_m(2**-12, 2**14) == (m or 51)
    for actual, golden in zip(
        WHIR(N14.config()).errors(regime).values(), expected, strict=True
    ):
        close(actual, golden)


def test_offline_multiproof_vectors():
    vectors = {
        "comparison/n14_b10.json": (262667, 270272),
        "fast_test_only.json": (83911, 85056),
        "n14_128bit_jbr.json": (247135, 253632),
        "n16_128bit_jbr.json": (344392, 353344),
        "n18_128bit_jbr.json": (449343, 461696),
        "n20_128bit_jbr.json": (549000, 563200),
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
        yield (
            whir,
            johnson_bound,
            fields.FieldParams("Goldilocks³", P, 3, float(P**3), 32),
            utils,
        )


CONFIGS = {
    name: p.config() for name, p in PROFILES.items() if set(p.domain_shrink) == {1}
}
modes, cpu = stages.profiles()
STAGED = {
    **{name: stages.stage_a(p, name == "Zk") for name, p in modes.items()},
    "cpu": stages.stage_b(cpu),
    **{
        f"gpu{p.log_inv_rate}": stages.stage_b(p, gpu=True)
        for p in stages.gpu_profiles()
    },
}
CONFIGS.update({name: analysis.whir.config for name, analysis in STAGED.items()})
SCHEDULES = {
    **PROFILES,
    **modes,
    "cpu": cpu,
    **{f"gpu{p.log_inv_rate}": p for p in stages.gpu_profiles()},
}
CONFIGS["linear"] = replace(
    N14.config(),
    power_batching=False,
    batch_size=4,
    grinding_batching_phase=3,
    grinding_bits_ood=[2],
    num_ood_samples=[2],
    grinding_bits_folding=[[1, 2, 3, 4, 5], [3, 2, 1]],
)
CONFIGS["unbatched"] = replace(N14.config(), batch_size=1, domain_shrink=None)


@pytest.mark.parametrize("name", CONFIGS)
@pytest.mark.parametrize("mode", ["explicit", "default", "fixed-gap"])
def test_reference(reference, name, mode):
    whir, johnson, field, _ = reference
    config = CONFIGS[name]
    kwargs = {
        key: value for key, value in vars(config).items() if key != "domain_shrink"
    }
    kwargs["field"] = field
    ref = whir.WHIR(whir.WHIRConfig(**kwargs))
    ours = WHIR(config)
    options = {}
    if mode == "explicit":
        options["explicit_m"] = SCHEDULES.get(name, N14).explicit_m
    elif mode == "fixed-gap":
        options["gap_to_radius"] = 0.001
    j = JohnsonBoundRegime(GOLDILOCKS3, **options)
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
            for width in (64, 192, 384):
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
    ours = JohnsonBoundRegime(GOLDILOCKS3, explicit_m=p.explicit_m)
    assert ref.get_pcs_security_levels(regime) == result.whir.get_pcs_security_levels(
        ours
    )
    assert ref.get_proof_size_bits() == reference_bits(result.whir, False)
    assert ref.get_expected_proof_size_bits() == reference_bits(result.whir, True)
