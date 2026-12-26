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
    assert round(sb.bits, 3) == 128.828
    # Six round-0 folds cost less than 0.001 bits against the n17 table.
    assert abs(beep.stage_b().bits - sb.bits) < 0.001


def test_chain_with_stage_b_rvm_is_128_bit_secure():
    chain = stage_b_rvm.compose()
    assert len(chain.layers) == 3
    total = sum(a.union for a in chain.layers) + chain.stage_b.union
    assert chain.wrapper_union == total
    assert chain.wrapper_union < chain.e2e_union_with_130b_inner <= LIMIT
    assert round(chain.wrapper_bits, 3) == 128.583
    assert round(chain.e2e_bits, 3) == 128.124
