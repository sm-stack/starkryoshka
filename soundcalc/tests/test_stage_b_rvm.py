"""Stage B BEEP n18 for the RVM core machine."""

import pytest
from soundcalc_wrapper import beep, stage_b_rvm
from soundcalc_wrapper.profiles import LIMIT


def test_generalization_reproduces_the_frozen_n17_bound():
    c = beep.params()
    piop = (
        c["airConstraints"] - 1
        + c["airRowLog"]
        + c["airRowLog"] * c["airDegree"]
        + c["functionalDegree"] + 1
    )
    assert stage_b_rvm.beep_terms(c["fold0"], piop) == beep.stage_b().terms


def test_stage_b_rvm_is_128_bit_secure():
    sb = stage_b_rvm.stage_b_rvm()
    assert sb.union <= LIMIT
    assert round(sb.bits, 3) == 129.086
    assert stage_b_rvm.QUERIES == (13, 10) and stage_b_rvm.WORK == (29, 21)


def test_six_round_zero_folds_cost_almost_nothing():
    # At the frozen schedule and PIOP, six round-0 folds cost less than
    # 0.001 bits against the n17 table.
    c = beep.params()
    piop = (
        c["airConstraints"] - 1
        + c["airRowLog"]
        + c["airRowLog"] * c["airDegree"]
        + c["functionalDegree"] + 1
    )
    six = sum(stage_b_rvm.beep_terms(stage_b_rvm.FOLD0, piop).values())
    assert abs(beep.stage_b().union / six - 1) < 0.001


def test_one_query_less_for_eight_bits_of_work():
    piop = stage_b_rvm.piop_numerator(
        stage_b_rvm.AIR_CONSTRAINTS,
        stage_b_rvm.ROW_LOG,
        stage_b_rvm.AIR_DEGREE,
        stage_b_rvm.FUNCTIONAL_DEGREE,
    )
    frozen = sum(stage_b_rvm.beep_terms(stage_b_rvm.FOLD0, piop).values())
    traded = sum(
        stage_b_rvm.beep_terms(
            stage_b_rvm.FOLD0, piop, stage_b_rvm.QUERIES, stage_b_rvm.WORK
        ).values()
    )
    assert traded < frozen
    # 28 bits of work would not cover the dropped query end to end.
    weaker = sum(
        stage_b_rvm.beep_terms(stage_b_rvm.FOLD0, piop, (13, 10), (28, 21)).values()
    )
    assert weaker > frozen


def test_chain_with_stage_b_rvm_is_128_bit_secure():
    chain = stage_b_rvm.compose()
    assert len(chain.layers) == 3
    total = sum(a.union for a in chain.layers) + chain.stage_b.union
    assert chain.wrapper_union == total <= LIMIT
    assert round(chain.wrapper_bits, 3) == 128.813
    # Without an explicit inner proof nothing is claimed beyond the wrapper.
    assert chain.inner_union is None and chain.total_bits is None
    assert "kernel-checked" in chain.stage_b_proof
    assert chain.stage_b.union < stage_b_rvm.LEAN_BOUND


def test_inner_proof_is_reported_separately():
    # A 130-bit inner proof, as an explicit assumption.
    chain = stage_b_rvm.compose(inner_bits=130)
    assert chain.wrapper_union < chain.total_union <= LIMIT
    assert round(chain.total_bits, 3) == 128.287
    # A 128-bit inner proof cannot give 128 bits end to end.
    weak = stage_b_rvm.compose(inner_bits=128)
    assert weak.total_bits < 128
    for bad in (0, -1, 128.5):
        with pytest.raises(ValueError):
            stage_b_rvm.compose(inner_bits=bad)


def test_report_cites_the_kernel_checked_stage_b(capsys):
    stage_b_rvm.report()
    out = capsys.readouterr().out
    assert "Wrapper" in out and "128.813" in out
    assert "not assessed" in out and "kernel-checked" in out
    assert "conditional" not in out


def test_parameters_match_the_lean_instance():
    """The kernel-checked instance reads `tarn/stage-b-rvm/src/RvmParams.lean`."""
    import pathlib
    import re

    src = (pathlib.Path(__file__).resolve().parents[2] / "tarn/stage-b-rvm/src/RvmParams.lean").read_text()
    lean = {k: v for k, v in re.findall(r"^def (\w+) : Nat := (.+)$", src, re.M)}
    assert lean["fold0"] == str(stage_b_rvm.FOLD0)
    assert (lean["queries0"], lean["queries1"]) == tuple(map(str, stage_b_rvm.QUERIES))
    assert (lean["work0"], lean["work1"]) == tuple(map(str, stage_b_rvm.WORK))
    assert lean["airRowLog"] == str(stage_b_rvm.ROW_LOG)
    assert lean["airConstraints"] == str(stage_b_rvm.AIR_CONSTRAINTS)
    assert lean["airDegree"] == str(stage_b_rvm.AIR_DEGREE)
    # `64 + 20 + 6`: literal summands only.
    summands = [t.strip() for t in lean["openings"].split("+")]
    assert all(t.isdigit() for t in summands), lean["openings"]
    assert sum(map(int, summands)) == stage_b_rvm.OPENINGS
    assert lean["functionalDegree"] == str(stage_b_rvm.FUNCTIONAL_DEGREE)
    # The codes are the frozen n17 ones.
    frozen = dict(beep.params())
    for name in ("agree0", "agree1", "deep", "listLog", "invRate0", "invRate1", "collisions"):
        assert lean[name] == str(frozen[name]), name
    assert (lean["logDegree"], lean["fold1"]) == ("18", str(frozen["fold1"]))
