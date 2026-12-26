"""Stage B BEEP n18 for the RVM core machine (`crates/stage-b-rvm`).

The table has 2^18 entries: 64 round-0 rows of the same 4,096 coefficients as
the frozen n17 table, so round 0 folds six row bits and round 1 is unchanged.
Both Reed-Solomon codes, their domains and agreements are those of
`tarn/stage-b/src/Params.lean`, and the kernel-checked Dual-LP list bound
(`L = 2^96` for any interleaving, `BeepSoundness.lean`) applies as is.

The error below is `BeepRvm.epsB` of `tarn/stage-b-rvm/soundness`, the BEEP
game with one fold count per round, at (k0, k1) = (6, 5). It is kernel-checked:
`BeepRvmSoundness.beep_stage_b_rvm_sound` bounds the accepting fraction over
random domains and coins by `epsTotal` (this union), and
`BeepRvmSoundness.stage_b_rvm_sharp` proves `epsTotal < 0.48 * 2^-128`, with
axioms `propext`, `Classical.choice` and `Quot.sound` only. The fold-chain
constant `e0 = 2^49` satisfies `|F|^3 L^3 (K0 - 1 + k0)^4 <= e0^3 |F|^4`
(checked here and in the Lean instance).

The table uses its own query schedule (`PRODUCTION` in crates/stage-b-rvm):
13 round-0 queries with 29 bits of work instead of 14 with 21. The list
bound depends on the codes and agreements only, so it is unchanged.

Public values are the RVM challenges that the outer verifier computes with,
openings, roots and the final value `v`. The lookup argument is verified by
constraints of the table. The zerocheck chain and the WHIR chain are linear
claims on it (`FUNCTIONAL_DEGREE` counts their powers of the batching coin).
"""

import math
from dataclasses import dataclass
from fractions import Fraction

from . import beep, leanvm, rvm
from .field import GOLDILOCKS3
from .profiles import LIMIT

ROW_LOG = 12
FOLD0 = 6
AIR_CONSTRAINTS = 260
AIR_DEGREE = 8
OPENINGS = 64 + 20 + 6
FUNCTIONAL_DEGREE = 4903  # `FUNCTIONAL_DEGREE` in crates/stage-b-rvm, pinned by a test
QUERIES = (13, 10)  # `PRODUCTION` in crates/stage-b-rvm
WORK = (29, 21)
USED_ROWS = 3471
PERMUTATIONS = 1105


def beep_terms(fold0, piop, queries=None, work=None):
    """`Beep.epsB` with `fold0` round-0 folds and the given PIOP numerator,
    at the frozen query and work schedule unless one is given."""
    c = dict(beep.params())
    if queries is not None:
        c["queries0"], c["queries1"] = queries
    if work is not None:
        c["work0"], c["work1"] = work
    n_ext = c["extSize"]
    lst = 2 ** c["listLog"]
    k0, k1, m, k1_folds = c["width0"], c["width1"], c["deep"], c["fold1"]
    e0, e1 = beep.fold_constants()
    if n_ext**3 * lst**3 * (k0 - 1 + fold0) ** m > e0**3 * n_ext**4:
        raise ValueError("fold-chain constant e0 does not cover the round-0 folds")
    n0, n1, a0, a1 = c["domain0"], c["domain1"], c["agree0"], c["agree1"]
    q0, q1, w0, w1 = c["queries0"], c["queries1"], c["work0"], c["work1"]
    return {
        "DEEP0": Fraction(lst * (lst * (k0 - 1 + fold0) ** m), n_ext**m),
        "PIOP": Fraction(piop, n_ext),
        "Fold0": beep.round_term(n_ext, lst, k0, fold0, m, n0, a0, e0),
        "DEEP1": Fraction(lst * (lst * (k1 - 1 + k1_folds) ** m), n_ext**m),
        "Query0": Fraction((a0 - 1) ** q0, 2**w0 * n0**q0),
        "Batch1": Fraction(1 + m + q0 - 1, n_ext),
        "Fold1": beep.round_term(n_ext, lst, k1, k1_folds, m, n1, a1, e1),
        "Query1": Fraction((a1 - 1) ** q1, 2**w1 * n1**q1),
        "Domain0": beep.domain_err(c, n0),
        "Domain1": beep.domain_err(c, n1),
    }


def piop_numerator(constraints, row_log, degree, functional_degree):
    """Zerocheck, constraint batching and the delta-batched functional."""
    return (constraints - 1) + row_log + row_log * degree + (functional_degree + 1)


@dataclass(frozen=True)
class StageBRvm:
    terms: dict
    union: Fraction

    @property
    def bits(self):
        return -math.log2(self.union)


def stage_b_rvm():
    """Error of the outer proof for the RVM core machine."""
    piop = piop_numerator(AIR_CONSTRAINTS, ROW_LOG, AIR_DEGREE, FUNCTIONAL_DEGREE)
    terms = beep_terms(FOLD0, piop, QUERIES, WORK)
    union = sum(terms.values())
    if union > LIMIT:
        raise ValueError("Stage B RVM below 128 bits")
    if union >= LEAN_BOUND:
        raise ValueError("Stage B RVM no longer below the kernel-checked bound")
    return StageBRvm(terms, union)


# The bound that `BeepRvmSoundness.stage_b_rvm_sharp` proves for this union.
LEAN_BOUND = Fraction(48, 100 * 2**128)

STAGE_B_PROOF = (
    "Stage B BEEP n18 (k0=6, k1=5) is kernel-checked: "
    "BeepRvmSoundness.beep_stage_b_rvm_sound and stage_b_rvm_sharp "
    "(tarn/stage-b-rvm/soundness, axioms propext, Classical.choice, Quot.sound)"
)


@dataclass(frozen=True)
class Composition:
    """Soundness of the wrapper chain, and optionally of an inner proof.

    The wrapper (adapter, shrink, core, Stage B) is reported on its own. An
    inner proof is only added when its security is given explicitly; its
    bits are an assumption about the inner zkVM, not computed here.
    """

    layers: tuple
    stage_b: StageBRvm
    wrapper_union: Fraction
    inner_bits: int | None
    inner_union: Fraction | None
    stage_b_proof: str = STAGE_B_PROOF

    @property
    def wrapper_bits(self):
        return -math.log2(self.wrapper_union)

    @property
    def total_union(self):
        if self.inner_union is None:
            return None
        return self.wrapper_union + self.inner_union

    @property
    def total_bits(self):
        total = self.total_union
        return None if total is None else -math.log2(total)


def compose(inner_bits=None):
    """Adapter n24 -> shrink n20 -> core n19 -> Stage B BEEP n18, plus an
    inner leanVM Case A proof of `inner_bits` bits if given. Its grinding is
    a Goldilocks lane, so its error is inflated by the Case A work factor."""
    # Three rows per permutation and per query block, one block per work check.
    blocks = sum(rvm.CORE_SHRINK_N19.profile.num_queries) + 2
    if USED_ROWS > 1 << ROW_LOG or 3 * (PERMUTATIONS + blocks) != USED_ROWS:
        raise ValueError("Stage B RVM layout does not match the core verifier")
    if rvm.verifier_permutations(rvm.CORE_SHRINK_N19) != PERMUTATIONS:
        raise ValueError("core verifier permutations changed")
    # Permutations alone must leave rows for the rest of each verifier.
    for inner, outer in zip(rvm.RVM_CHAIN, rvm.RVM_CHAIN[1:]):
        if 3 * rvm.verifier_permutations(inner) >= 1 << outer.row_log:
            raise ValueError(f"{inner.name} does not fit {outer.name}")
    layers = tuple(rvm.analyze_rvm_layer(spec) for spec in rvm.RVM_CHAIN)
    sb = stage_b_rvm()
    wrapper = sum((a.union for a in layers), sb.union)
    if wrapper > LIMIT:
        raise ValueError("RVM chain with Stage B BEEP n18 below 128 bits")
    inner = None
    if inner_bits is not None:
        if not isinstance(inner_bits, int) or inner_bits <= 0:
            raise ValueError("inner_bits must be a positive integer")
        inner = Fraction(1, 1 << inner_bits) * leanvm.case_a_work_inflation()
    return Composition(layers, sb, wrapper, inner_bits, inner)


def report(inner_bits=None):
    """Print the RVM chain as a Markdown table."""
    chain = compose(inner_bits)
    rows = [(spec.name, f"{a.bits:.3f}") for spec, a in zip(rvm.RVM_CHAIN, chain.layers)]
    print("## RVM chain (Stage B BEEP n18 for the core)")
    print()
    print("| Layer | Bits |")
    print("|---|---|")
    for name, bits in rows:
        print(f"| {name} | {bits} |")
    print(f"| Stage B BEEP n18 (kernel-checked) | {chain.stage_b.bits:.3f} |")
    print(f"| **Wrapper (union of the above)** | **{chain.wrapper_bits:.3f}** |")
    if chain.inner_bits is None:
        print("| Inner proof | not assessed (pass --inner-bits) |")
    else:
        print(f"| Inner proof (assumed {chain.inner_bits} b, Case A work factor) "
              f"| {-math.log2(chain.inner_union):.3f} |")
        print(f"| Wrapper and inner (union) | {chain.total_bits:.3f} |")
    print()
    print(f"Note: {chain.stage_b_proof}.")
    print()


if GOLDILOCKS3.F != beep.params()["extSize"]:  # pragma: no cover
    raise ValueError("field mismatch")
