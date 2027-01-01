"""Check both live BEEP schedules against Rust and the Lean pins."""
import re
from fractions import Fraction

import pytest
from soundcalc_wrapper import beep, vmless_core as fixed
from soundcalc_wrapper.field import GOLDILOCKS3


def test_domain_and_fold_bounds():
    c = beep.params()
    assert c["listLog"] == 96 and c["deep"] == 4
    assert c["rows"] == 1 << c["fold0"] == 1 << c["fold1"]
    assert beep.domain_err(c, c["domain0"]) == Fraction(1, 2**258) + Fraction(1, 2**171)
    assert "h_ld" not in beep.SOUNDNESS.read_text()
    with pytest.raises(ValueError, match="fold-chain"):
        beep.beep_terms(1 << 30, 0)


def test_second_fold_constant_is_checked(monkeypatch):
    fold0 = beep.params()["fold0"]
    e0, e1 = beep.fold_constants()
    # Both frozen constants cover their folds, so only `e1` is wrong below.
    beep.beep_terms(fold0, 0)
    monkeypatch.setattr(beep, "fold_constants", lambda: (e0, e1 // 2))
    with pytest.raises(ValueError, match="fold-chain constant e1 "):
        beep.beep_terms(fold0, 0)


def test_outer_piop():
    c = beep.params()
    assert c["functionalDegree"] == fixed.DEGREE
    assert c["openings"] == 90
    assert c["airConstraints"] == fixed.CONSTRAINTS
    numerator = c["airConstraints"] - 1 + c["airRowLog"] * (1 + c["airDegree"]) + c["functionalDegree"] + 2
    assert fixed.outer_terms()["PIOP"] == Fraction(numerator, GOLDILOCKS3.F)
    assert fixed.core_terms()["Query0"] * 4 == fixed.outer_terms()["Query0"]


def test_schedule_matches_rust():
    c = beep.params()
    rust = (beep.ROOT / "core/l1-verifier/src/lib.rs").read_text()
    production = rust[rust.index("pub const PRODUCTION") :][:200]
    # Act
    found = {
        k: [int(x) for x in re.search(rf"{k}: \[(\d+), (\d+)\]", production).groups()]
        for k in ("domain_log", "queries", "work")
    }
    assert found == {
        "domain_log": [c["domainLog0"], c["domainLog1"]],
        "queries": [c["queries0"], c["queries1"]],
        "work": [c["work0"], c["work1"]],
    }
    assert c["width0"] * 2 ** c["invRate0"] == 2 ** c["domainLog0"]
