"""Two-stage composition. Algebraic error, generic hash work and capacity are separate."""

import json
import math
from dataclasses import dataclass, replace
from fractions import Fraction

from . import poseidon2
from .field import P, verify_field
from .gas_model import words
from .profiles import (
    LIMIT,
    PARAMS,
    STAGE_A,
    STAGE_B,
    Analysis,
    Profile,
    analyze,
    verify,
)
from .sizes import proof_size, trees
from .whir_jbr import WHIR, integer
from .zk import zk_dof_requirement


def profiles():
    inner = json.loads((PARAMS / STAGE_A).read_text())
    if set(inner) != {"NonZk", "Zk"}:
        raise ValueError("both Stage A modes are required")
    return (
        {k: Profile(**v) for k, v in inner.items()},
        Profile(**json.loads((PARAMS / STAGE_B).read_text())),
    )


def stage_a(p, private):
    verify_field()
    poseidon2.verify()
    integer(p.log_degree, 16, 16)
    if (
        type(private) is not bool
        or p.insecure_test_only is not False
        or p.grinding_bits_queries != [26, 24]
        or p.domain_shrink != [1, 1]
        or p.log_inv_rate > 12
        or max(p.folding_factors) > 5
        or max(p.num_queries) > 32
    ):
        raise ValueError("invalid Stage A policy")
    physical = replace(p, log_degree=16 + int(private))
    a = analyze(physical, batch_size=1, row_log=12, algebraic=True)
    if a.whir.log_degrees[-1] > 8 or any(h % 2 for h, _, _ in trees(a.whir)):
        raise ValueError("unsupported final polynomial or four-way height")
    if private:
        zk_dof_requirement(a.whir, blinding_dof=2**16)
    if a.union > LIMIT:
        raise ValueError("Stage A below 128 bits")
    return a


def stage_b(p):
    if p.log_degree != 14 or p.log_inv_rate != 12 or p.domain_shrink != [1, 1]:
        raise ValueError("expected n14 b0=12")
    a = verify(p, batch_size=1, row_log=10)
    # Replace the Phase 1 gate and lookup budget. Allow a batching polynomial
    # of degree < 2^14, ten equality coordinates, ten sextics and 64 PCS claims.
    piop = {"Zerocheck": Fraction(2**14 + 10 + 6 * 10 + 64, P)}
    return replace(
        a, piop=piop, union=a.union - sum(a.piop.values()) + sum(piop.values())
    )


def transcript_permutations(whir, private):
    """Count header + payload slots between squeezes. No rejection retries."""

    def blocks(n):
        return (n + 5) // 6

    init = blocks(5 + 2 + 4 * 2 + 2 * 3 + 3)
    # Session, shape, 50 terms, beta, row vector, mask, rounds and terminal.
    gate = blocks(5 + 2 + 50 * 3 + 1) + 2 + private + 12 + blocks(29 + 2 * private)
    if private:
        gate += 2  # mask batch and context, five terminal blocks already flushed
    # Gamma, root, 13 lambdas, 78 cubics, terminal/branch, mask sum/rho.
    lookup = blocks(5 + 2 + 1) + 13 + 78 + 13 + 24 * private + 1 + 2 * private
    merge = blocks(5 + 2 + 6 + private) + private
    wiring = 1 + 3 + 1
    pcs = (
        blocks(5 + 3 + 2 + 2 * whir.config.num_iterations + 1)
        + 1
        + sum(whir.config.folding_factors)
    )
    for q in whir.config.num_queries[:-1]:
        pcs += 2 + blocks(q + 2)  # OOD, work, gamma
    pcs += blocks((1 << whir.log_degrees[-1]) + 3)  # final polynomial and work
    for height, q, _ in trees(whir):
        pcs += math.ceil(q / (189 // height))
    return init + gate + lookup + merge + wiring + pcs


def permutations(a, private, draws=None):
    """Exact distinct parent prefixes for supplied draws, or maximal spread."""
    return _counts(a.whir, private, draws)


def _counts(whir, private, draws=None):
    leaves = parents = 0
    if draws is not None and len(draws) != whir.config.num_iterations:
        raise ValueError("missing query round")
    for i, (h, q, width) in enumerate(trees(whir)):
        if draws is None:
            leaves += q * math.ceil(width / 6)
            parents += sum(min(q, 2**j) for j in range(0, h, 2))
        else:
            if len(draws[i]) != q or any(not 0 <= x < 2**h for x in draws[i]):
                raise ValueError("invalid query draws")
            active = set(draws[i])
            leaves += len(active) * math.ceil(width / 6)
            for _ in range(h // 2):
                active = {x // 4 for x in active}
                parents += len(active)
    return transcript_permutations(whir, private), leaves, parents


@dataclass(frozen=True)
class Composition:
    inner: Analysis
    outer: Analysis
    union: Fraction
    hash_bits: float

    @property
    def bits(self):
        return -math.log2(self.union)


def compose(inner, outer):
    union = inner.union + outer.union
    if union > LIMIT:
        raise ValueError("two-stage union below 128 bits")
    if (inner.whir.config.hash_size_bits, outer.whir.config.hash_size_bits) != (
        382,
        256,
    ):
        raise ValueError("unexpected hash suite")
    return Composition(inner, outer, union, min(poseidon2.verify(), 128))


def transport(outer, expected=False):
    """Conditional projection with 60 field messages, no additional terminals."""
    if outer.whir.config.hash_size_bits != 256 or outer.whir.config.batch_size != 1:
        raise ValueError("expected single Keccak tree")
    pcs = proof_size(outer.whir, expected).whir_bytes
    proof = pcs + 10 * 6 * 24
    tx = 164 + 32 * words(proof)
    return proof, tx, 21_000 + 40 * tx, 21_000 + 64 * tx


def first_tree_floor():
    """Lower bound on worst-case first-tree cost throughout the search space."""
    # At b0=12 each query contributes strictly less than six bits.
    draws = (128 - 26) // 6 + 1
    height = (16 + 7 - 5) // 2
    parents = sum(min(draws, 4**level) for level in range(height))
    return draws + parents  # At least one permutation per distinct leaf.


def report(details=False):
    modes, b = profiles()
    outer = stage_b(b)
    print(f"\n## Conditional two-stage estimate, RF={poseidon2.RF} RP={poseidon2.RP}")
    sboxes = poseidon2.WIDTH * poseidon2.RF + poseidon2.RP
    print(
        f"First tree alone requires at least {first_tree_floor()} permutations "
        f"in the worst case. n14 allows {2**14 // sboxes} before other gates."
    )
    for mode, p in modes.items():
        private = mode == "Zk"
        inner = stage_a(p, private)
        c = compose(inner, outer)
        counts = permutations(inner, private)
        cells = sum(counts) * sboxes
        fit = "S-boxes exceed n14" if cells > 2**14 else "S-boxes alone fit n14"
        print(
            f"{mode} A {inner.bits:.6f}, B {outer.bits:.6f}, union {c.bits:.6f} bits, "
            f"generic hash {c.hash_bits:.1f} bits. Transcript/leaves/parents (max spread, "
            f"no retries) {counts}, {sum(counts)} permutations, "
            f"{cells} fifth powers. {fit}."
        )
        if details:
            for label, stage in (("A", inner), ("B", outer)):
                for term, e in {**stage.errors, **stage.oods, **stage.piop}.items():
                    print(f"{label} {term} {float(e):.14e} {-math.log2(e):.6f} bits")
    print(
        "Stage B only (proof B, ABI B, all-nonzero Pectra, Glamsterdam), "
        f"expected-size estimate {transport(outer, True)}, maximum {transport(outer)}"
    )


def search(private, outer):
    """Minimize maximal-spread permutations, then union error, over two or three rounds."""
    from itertools import product

    best = None
    n = 16 + int(private)
    # With b0 <= 6 even 32 queries and zero gap give at most 26+96 bits.
    for rounds, b0 in product((2, 3), range(12, 6, -1)):
        work = [26] + [24] * (rounds - 1)
        for k in product(range(5, 0, -1), repeat=rounds):
            if not 0 <= n - sum(k) <= 8:
                continue
            # Keep the upstream domain halving hypothesis in every round.
            if any((n + b0 - i - f) % 2 for i, f in enumerate(k)):
                continue
            rates = [b0 + sum(k[:i]) - i for i in range(rounds)]
            for m in range(32, 0, -1):
                minimum = tuple(
                    math.ceil((128 - w) / (b / 2 - math.log2(1 + 0.5 / m)))
                    for w, b in zip(work, rates)
                )
                if max(minimum) > 32:
                    break
                pending = [minimum]
                seen = set()
                while pending:
                    q = pending.pop()
                    if q in seen:
                        continue
                    seen.add(q)
                    p = Profile(
                        16, b0, m, list(k), [1] * rounds, list(q), work, 382, False
                    )
                    physical = replace(p, log_degree=n)
                    whir = WHIR(
                        replace(physical.config(), batch_size=1), algebraic=True
                    )
                    cost = sum(_counts(whir, private))
                    # More queries only increase cost. Smaller m cannot lower the minimum.
                    if best and cost > best[0][0]:
                        continue
                    a = analyze(physical, batch_size=1, row_log=12, algebraic=True)
                    if a.union + outer.union <= LIMIT:
                        key = cost, a.union
                        if best is None or key < best[0]:
                            best = key, p
                        continue
                    for i, qi in enumerate(q):
                        if qi < 32:
                            pending.append((*q[:i], qi + 1, *q[i + 1 :]))
                if len(seen) == 1 and best and cost > best[0][0]:
                    break
    if best is None:
        raise ValueError("no feasible Stage A schedule")
    return best[1]


def rust_params():
    """Generate Rust from the same profile checked in the composition."""
    modes, b = profiles()
    outer = stage_b(b)
    lines = [
        "// Generated by soundcalc_wrapper.codegen. Do not edit.",
        "use super::{WhirParams, WrapMode};",
        "",
    ]
    for mode, p in modes.items():
        inner = stage_a(p, mode == "Zk")
        compose(inner, outer)
        lines.extend(
            [
                f"pub(super) const {mode.upper()}: WhirParams<'static> = WhirParams {{",
                f"    log_degree: {p.log_degree},",
                f"    log_inv_rate: {p.log_inv_rate},",
                f"    folding_factors: &{p.folding_factors},",
                f"    domain_shrink: &{p.domain_shrink},",
                f"    num_queries: &{p.num_queries},",
                f"    grinding_bits_queries: &{p.grinding_bits_queries},",
                "    num_ood_samples: &[1],",
                "    batch_size: 1,",
                "    constraint_degree: 3,",
                f"    hash_size_bits: {p.hash_size_bits},",
                f"    wrap_mode: WrapMode::{mode},",
                "    frontier_depth: 0,",
                f"    min_zk_blinding_dof: {zk_dof_requirement(inner.whir)},",
                "};",
                "",
            ]
        )
    return "\n".join(lines)
