"""Stage B BEEP n18 for the RVM core machine."""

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
    assert chain.wrapper_union == total
    assert chain.wrapper_union < chain.e2e_union_with_130b_inner <= LIMIT
    assert round(chain.wrapper_bits, 3) == 128.813
    assert round(chain.e2e_bits, 3) == 128.287
