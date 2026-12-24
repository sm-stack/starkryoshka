"""The BEEP Stage B error and schedule agree with Lean, Rust and Solidity."""

import math
import re
from fractions import Fraction

from soundcalc_wrapper import beep, stages
from soundcalc_wrapper.profiles import LIMIT

ROOT = beep.ROOT


def test_stage_b_matches_lean_bounds():
    # Arrange
    b = beep.stage_b()
    # Act
    bits = b.bits
    # Assert: `stage_b_bits` and `stage_b_sharp` in BeepSoundness.lean.
    assert b.union < Fraction(1, 2**130)
    assert b.union < Fraction(10, 49 * 2**128)
    assert 130.3 < bits < 130.4
    assert min(b.terms, key=lambda k: -b.terms[k]) == "Query1"


def test_composition_matches_lean_constants():
    # Arrange
    b = beep.stage_b()
    lean = beep.lean_stage_a()
    modes, _ = stages.profiles()
    for mode, profile in modes.items():
        # Act
        inner = stages.stage_a(profile, mode == "Zk")
        union = inner.union + b.union
        # Assert: the Lean constants are soundcalc's exact Stage A unions,
        # and `composed_nonzk` / `composed_zk` hold.
        assert inner.union == lean[mode]
        assert union < Fraction(10, 19 * 2**128) < LIMIT
        assert -math.log2(union) > 128.92


def test_schedule_matches_rust_and_solidity():
    # Arrange
    c = beep.params()
    rust = (ROOT / "crates/beep/src/lib.rs").read_text()
    sol = (ROOT / "contracts/src/StageBWrapperVerifier.sol").read_text()
    production = rust[rust.index("pub const PRODUCTION") :][:200]
    # Act
    found = {
        k: [int(x) for x in re.search(rf"{k}: \[(\d+), (\d+)\]", production).groups()]
        for k in ("domain_log", "queries", "work")
    }
    schedule = (
        f"uint32(16), uint32({c['domainLog0']}), uint32({c['domainLog1']}), "
        f"uint32({c['work0']}), uint32({c['work1']}), uint32(2), "
        f"uint8({c['queries0']}), uint8({c['queries1']})"
    )
    # Assert
    assert found == {
        "domain_log": [c["domainLog0"], c["domainLog1"]],
        "queries": [c["queries0"], c["queries1"]],
        "work": [c["work0"], c["work1"]],
    }
    assert c["width0"] * 2 ** c["invRate0"] == 2 ** c["domainLog0"]
    assert schedule in sol
