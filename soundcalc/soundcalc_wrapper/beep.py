"""Conditional BEEP Stage B error, mirroring `tarn/stage-b/soundness`.

The Lean theorem `BeepSoundness.beep_stage_b_sound` bounds the Stage B error by
`epsB`, given the explicit list-decoding hypothesis `h_ld` (both random RS
codes have at most `L = 2^listLog` codewords at agreement `1.5 rho`). This
module recomputes the same rational from the same `Params.lean` constants, so
codegen and reports cannot drift from the kernel-checked numbers. It proves
nothing by itself: the hypothesis stays a hypothesis.
"""

import math
import re
from dataclasses import dataclass
from fractions import Fraction
from pathlib import Path

from .field import GOLDILOCKS3, P

ROOT = Path(__file__).resolve().parents[2]
PARAMS = ROOT / "tarn/stage-b/src/Params.lean"
SOUNDNESS = ROOT / "tarn/stage-b/soundness/BeepSoundness.lean"


def _eval(expr, env):
    expr = expr.replace("^", "**")
    if not re.fullmatch(r"[\w\s()+\-*/]+", expr):
        raise ValueError(f"unsupported Params expression: {expr}")
    # Lean natural division and subtraction on the values in Params are exact
    # or floor; the tree below keeps both.
    expr = expr.replace("/", "//")
    value = eval(expr, {"__builtins__": {}}, dict(env))  # noqa: S307
    if not isinstance(value, int) or value < 0:
        raise ValueError(f"Params expression is not a natural: {expr}")
    return value


def params():
    """The `def name : Nat := expr` constants of Params.lean, in order."""
    env = {}
    for name, expr in re.findall(
        r"^def (\w+) : Nat := (.+)$", PARAMS.read_text(), flags=re.M
    ):
        env[name] = _eval(expr, env)
    return env


@dataclass(frozen=True)
class Beep:
    params: dict
    terms: dict
    union: Fraction

    @property
    def bits(self):
        return -math.log2(self.union)


def step_count(n_ext, lst, k, m, n, a, e):
    """`Beep.stepCount` of Round.lean."""
    return 2 * (n_ext * (lst * (lst * (k - 1) ** m))) + n_ext**m * (2 + (n - a + 1) + e)


def stage_b():
    """`BeepSoundness.epsStageB`, one named summand per event of `Beep.epsB`."""
    c = params()
    n_ext = c["extSize"]
    if n_ext != GOLDILOCKS3.F or c["goldilocks"] != P:
        raise ValueError("Params field differs from soundcalc")
    lst = 2 ** c["listLog"]
    k0, k1, m, k = c["width0"], c["width1"], c["deep"], c["fold0"]
    if c["fold1"] != k or c["rows"] != 2**k:
        raise ValueError("both BEEP rounds must fold the row bits")
    e0, e1 = lst * (k0 - 1), lst * (k1 - 1)
    n0, n1, a0, a1 = c["domain0"], c["domain1"], c["agree0"], c["agree1"]
    q0, q1, w0, w1 = c["queries0"], c["queries1"], c["work0"], c["work1"]
    nc = c["functionalDegree"] + 2 - c["openings"]
    piop = (
        c["airConstraints"] - 1
        + c["airRowLog"]
        + c["airRowLog"] * c["airDegree"]
        + (c["openings"] + nc - 1)
    )
    terms = {
        "DEEP0": Fraction(lst * (lst * (k0 - 1) ** m), n_ext**m),
        "PIOP": Fraction(piop, n_ext),
        "Fold0": Fraction(k * step_count(n_ext, lst, k0, m, n0, a0, e0), n_ext * n_ext**m),
        "DEEP1": Fraction(lst * (lst * (k1 - 1) ** m), n_ext**m),
        "Query0": Fraction((a0 - 1) ** q0, 2**w0 * n0**q0),
        "Batch1": Fraction(1 + m + q0 - 1, n_ext),
        "Fold1": Fraction(k * step_count(n_ext, lst, k1, m, n1, a1, e1), n_ext * n_ext**m),
        "Query1": Fraction((a1 - 1) ** q1, 2**w1 * n1**q1),
    }
    return Beep(c, terms, sum(terms.values()))


def lean_stage_a():
    """The Stage A rationals that BeepSoundness.lean imports as constants."""
    text = SOUNDNESS.read_text()

    def const(name):
        found = re.search(rf"^def {name} : ℕ := (\d+)$", text, flags=re.M)
        if found is None:
            raise ValueError(f"missing {name} in BeepSoundness.lean")
        return int(found.group(1))

    return {
        "NonZk": Fraction(const("stageANonZkNum"), const("stageANonZkDen")),
        "Zk": Fraction(const("stageAZkNum"), const("stageAZkDen")),
    }


def sol_constants():
    """Solidity constants of the BEEP schedule for WrapperParams."""
    c = params()
    return {
        "BEEP_LOG_DEGREE": ("uint32", str(c["logDegree"])),
        "BEEP_FOLDS": ("bytes", f'hex"{bytes([c["fold0"], c["fold1"]]).hex()}"'),
        "BEEP_DOMAIN_LOG": (
            "bytes",
            f'hex"{bytes([c["domainLog0"], c["domainLog1"]]).hex()}"',
        ),
        "BEEP_QUERIES": ("bytes", f'hex"{bytes([c["queries0"], c["queries1"]]).hex()}"'),
        "BEEP_WORK": ("bytes", f'hex"{bytes([c["work0"], c["work1"]]).hex()}"'),
        "BEEP_DEEP": ("uint32", str(c["deep"])),
        "BEEP_LIST_LOG": ("uint32", str(c["listLog"])),
    }
