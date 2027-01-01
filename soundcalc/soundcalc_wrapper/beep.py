"""BEEP terms shared by the fixed core and the Keccak opening.

Domains.lean certifies both random RS codes using the local Dual-LP
certificates. The live PIOP and folded terminal terms are in vmless_core.
"""

import re
from fractions import Fraction
from pathlib import Path

from .field import GOLDILOCKS3, P

ROOT = Path(__file__).resolve().parents[2]
PARAMS = ROOT / "tarn/l1-verifier/soundness/BeepVmless/Params.lean"
SOUNDNESS = ROOT / "tarn/l1-verifier/soundness/BeepVmless/Domains.lean"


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


def round_term(n_ext, lst, width, folds, m, n, a, e):
    """The per-round fold term of `Beep.epsB` (Union.lean): `k` steps, each
    two pretender events plus the sumcheck, agreement and chain terms."""
    pretend = Fraction(lst * (lst * (width - 1 + folds) ** m), n_ext**m)
    return folds * (2 * pretend + Fraction(2 + (n - a + 1) + e, n_ext))


def fold_constants():
    """`Domains.e0` and `e1`, the fold-chain constants for `m = deep`."""
    text = SOUNDNESS.read_text()
    out = []
    for name in ("e0", "e1"):
        found = re.search(rf"^def {name} : ℕ := 2 \^ (\d+)$", text, flags=re.M)
        if found is None:
            raise ValueError(f"missing {name} in Domains.lean")
        out.append(2 ** int(found.group(1)))
    return tuple(out)


def domain_err(c, n):
    """`Domains.domainErr`: no Dual-LP witness, or too many collisions."""
    t = c["collisions"] + 1
    return Fraction(1, 2**258) + Fraction(n ** (2 * t), 2 ** (c["domainBits"] * t))


def beep_terms(fold0, piop, queries=None, work=None):
    """`Beep.epsB` with `fold0` round-0 folds and the given PIOP numerator,
    at the frozen query and work schedule unless one is given."""
    c = params()
    if c["extSize"] != GOLDILOCKS3.F or c["goldilocks"] != P:
        raise ValueError("Params field differs from soundcalc")
    if queries is not None:
        c["queries0"], c["queries1"] = queries
    if work is not None:
        c["work0"], c["work1"] = work
    n_ext = c["extSize"]
    lst = 2 ** c["listLog"]
    k0, k1, m, k1_folds = c["width0"], c["width1"], c["deep"], c["fold1"]
    e0, e1 = fold_constants()
    # `he0` and `he1` in `BeepVmless/Schedules.lean`.
    for name, e, width, folds in (("e0", e0, k0, fold0), ("e1", e1, k1, k1_folds)):
        if n_ext**3 * lst**3 * (width - 1 + folds) ** m > e**3 * n_ext**m:
            raise ValueError(f"fold-chain constant {name} does not cover its folds")
    n0, n1, a0, a1 = c["domain0"], c["domain1"], c["agree0"], c["agree1"]
    q0, q1, w0, w1 = c["queries0"], c["queries1"], c["work0"], c["work1"]
    return {
        "DEEP0": Fraction(lst * (lst * (k0 - 1 + fold0) ** m), n_ext**m),
        "PIOP": Fraction(piop, n_ext),
        "Fold0": round_term(n_ext, lst, k0, fold0, m, n0, a0, e0),
        "DEEP1": Fraction(lst * (lst * (k1 - 1 + k1_folds) ** m), n_ext**m),
        "Query0": Fraction((a0 - 1) ** q0, 2**w0 * n0**q0),
        "Batch1": Fraction(1 + m + q0 - 1, n_ext),
        "Fold1": round_term(n_ext, lst, k1, k1_folds, m, n1, a1, e1),
        "Query1": Fraction((a1 - 1) ** q1, 2**w1 * n1**q1),
        "Domain0": domain_err(c, n0),
        "Domain1": domain_err(c, n1),
    }


def piop_numerator(constraints, row_log, degree, functional_degree):
    """Zerocheck, constraint batching and the delta-batched functional."""
    return (constraints - 1) + row_log + row_log * degree + (functional_degree + 1)
