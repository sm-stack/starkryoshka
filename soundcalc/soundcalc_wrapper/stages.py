"""Two-stage composition. Algebraic error, generic hash work and capacity are separate."""

import json
import math
from dataclasses import dataclass, replace
from fractions import Fraction

from . import poseidon2
from .field import BASE_BYTES, GOLDILOCKS3, P, verify_field
from .gas_model import words
from .profiles import (
    GPU,
    LIMIT,
    PARAMS,
    STAGE_A,
    STAGE_B,
    Analysis,
    Profile,
    analyze,
)
from .sizes import EXT_BYTES, message_fields, opening_bits, proof_size, trees
from .whir_jbr import integer
from .zk import zk_dof_requirement

MODES = ("NonZk", "Zk")
GATE_DEGREE = 8
# Narrow Stage B AIR: 2^11 rows of 64 columns, one permutation per three rows.
ROW_LOG = 11
COLUMNS = 64
AIR_CONSTRAINTS = 252
AIR_DEGREE = 8
# Current, next-row and three-rows-ahead openings.
OPENINGS = COLUMNS + 20 + 5


def profiles():
    inner = json.loads((PARAMS / STAGE_A).read_text())
    if set(inner) != {"NonZk", "Zk"}:
        raise ValueError("both Stage A modes are required")
    return (
        {k: Profile(**v) for k, v in inner.items()},
        Profile(**json.loads((PARAMS / STAGE_B).read_text())),
    )


def _inner(physical):
    a = analyze(physical, batch_size=1, row_log=12, algebraic=True)
    # Batch the final shifts with the residual inner product, then finish
    # the quadratic sumcheck on the public terminal coefficients.
    extra = Fraction(
        physical.num_queries[-1] + 2 * a.whir.log_degrees[-1], GOLDILOCKS3.F
    )
    # Native Goldilocks gates need no range lookup.
    piop = {"GKR": a.piop["GKR"], "Terminal": extra}
    union = a.union - a.piop["LogUp-GKR"] + extra
    # A work output has its low w bits zero with probability
    # 2^-w (1 + (2^w - 1)/p). Inflate the whole bound by that factor.
    work = union * Fraction(2 ** max(physical.grinding_bits_queries) - 1, P)
    piop["Work"] = work
    return replace(a, piop=piop, union=union + work)


def stage_a(p, private):
    verify_field()
    poseidon2.verify()
    integer(p.log_degree, 16, 16)
    if (
        type(private) is not bool
        or p.insecure_test_only is not False
        or len(p.grinding_bits_queries) != 2
        or any(w <= 0 or w % 2 or w > 26 for w in p.grinding_bits_queries)
        or p.domain_shrink != [1, 1]
        or p.grinding_bits_folding is not None
        or p.log_inv_rate > 12
        or max(p.folding_factors) > 5
        or max(p.num_queries) > 32
    ):
        raise ValueError("invalid Stage A policy")
    physical = replace(p, log_degree=16 + int(private))
    a = _inner(physical)
    if a.whir.log_degrees[-1] > 8 or any(h % 2 for h, _, _ in trees(a.whir)):
        raise ValueError("unsupported final polynomial or four-way height")
    if private:
        zk_dof_requirement(a.whir, blinding_dof=2**16)
    if a.union > LIMIT:
        raise ValueError("Stage A below 128 bits")
    return a


def gpu_profiles():
    return [Profile(**json.loads((PARAMS / path).read_text())) for path in GPU]


def stage_b(p, *, gpu=False):
    """Single tree with one unit claim and one derived linear functional."""
    verify_field()
    if (
        p.log_degree != 17
        or p.log_inv_rate not in ((13, 14) if gpu else (12,))
        or p.folding_factors != [5, 4]
        or p.domain_shrink != [1, 1]
        or p.grinding_bits_queries != ([34, 32] if gpu else [26, 24])
        or p.grinding_bits_folding is not None
        or p.hash_size_bits != 256
        or p.insecure_test_only is not False
        or max(p.num_queries, default=0) > 32
    ):
        raise ValueError("invalid single-tree Stage B schedule")
    a = analyze(p, batch_size=1, row_log=17)
    # Constraint batching, row equality, eleven degree-eight rounds, then the
    # batched openings and linear claims and the WHIR slot-zero claim.
    piop = {
        "Zerocheck": Fraction(
            AIR_CONSTRAINTS - 1 + ROW_LOG + AIR_DEGREE * ROW_LOG, GOLDILOCKS3.F
        ),
        "Functional": Fraction(functional_degree() + 1, GOLDILOCKS3.F),
    }
    union = a.union - sum(a.piop.values()) + sum(piop.values())
    if union > LIMIT:
        raise ValueError("Stage B below 128 bits")
    return replace(a, piop=piop, union=union)


def functional_degree():
    """Largest power of the single opening and claim batching coin."""
    modes, _ = profiles()
    return OPENINGS - 1 + max(
        layout(stage_a(p, m == "Zk").whir, m == "Zk").claims for m, p in modes.items()
    )


def transcript_permutations(whir, private):
    """Overwrite-duplex blocks of the Stage A verifier after its description.

    Each absorption starts a block of twelve lanes. A block yields four
    extension challenges. A new session discards unread outputs.
    """
    q0, q1 = whir.config.num_queries
    final = whir.log_degrees[-1]
    zk = int(private)
    # Public words, root, 13 gate and row coins, rounds, terminals, wiring, batching.
    total = 2 + 4 + zk + 24 + zk + 2 + 1 + 1
    total += 5 + 1 + 1 + q0 // 4 + 1 + math.ceil(q0 / 4)
    total += 4 + 2**final // 4 + q1 // 4 + 1 + math.ceil(q1 / 4) + final
    return total


@dataclass(frozen=True)
class Layout:
    transcript: int
    permutations: int
    rows: int
    claims: int


def layout(whir, private):
    """Rows of the narrow AIR and batching powers of its linear claims."""
    n = whir.config.log_degree
    heights = [h for h, _, _ in trees(whir)]
    if len(set(heights)) != 1 or heights[0] % 2:
        raise ValueError("both trees need one even height")
    levels = heights[0] // 2
    q0, q1 = whir.config.num_queries
    nt = transcript_permutations(whir, private)
    perms = nt + q0 * (3 + levels) + q1 * (4 + levels)
    rows = 3 * perms + 2 * (q0 + q1 + 2)
    draws = 1 + 12 + 12 + 2 + 1 + n + 1 + 2 + 2 * int(private)
    # Words, capacity, roots, draws, terminals, chain boundaries, three chains.
    fixed = 7 + 4 + 8 + draws + 8 + 8 + 2 + 3
    claims = fixed + q0 * (32 + 4) + q1 * (48 + 4) + 4
    return Layout(nt, perms, rows, claims)


def stage_a_opening_bytes(inner, expected):
    """Payload and siblings only, excluding roots and algebraic messages."""
    total = 0
    for i, (h, q, width) in enumerate(trees(inner.whir)):
        bits = 8 * width * (EXT_BYTES if i else BASE_BYTES)
        total += opening_bits(inner.whir, h, q, bits, expected)
    return (total + 7) // 8


def permutations(a, private, draws=None):
    """Exact distinct parent prefixes for supplied draws, or maximal spread."""
    return _counts(a.whir, private, draws)


def _counts(whir, private, draws=None):
    leaves = parents = 0
    if draws is not None and len(draws) != whir.config.num_iterations:
        raise ValueError("missing query round")
    for i, (h, q, width) in enumerate(trees(whir)):
        if draws is None:
            leaves += q * math.ceil(width * (3 if i else 1) / poseidon2.RATE)
            parents += sum(min(q, 2**j) for j in range(0, h, 2))
        else:
            if len(draws[i]) != q or any(not 0 <= x < 2**h for x in draws[i]):
                raise ValueError("invalid query draws")
            active = set(draws[i])
            leaves += len(active) * math.ceil(width * (3 if i else 1) / poseidon2.RATE)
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
        256,
        256,
    ):
        raise ValueError("unexpected hash suite")
    air = layout(inner.whir, inner.whir.config.log_degree == 17)
    if air.rows > 1 << ROW_LOG or COLUMNS << ROW_LOG != 1 << outer.whir.config.log_degree:
        raise ValueError("verifier trace exceeds outer capacity")
    return Composition(inner, outer, union, min(poseidon2.verify(), 128))


def public_fields(mode):
    """Published Stage A challenges and terminal values."""
    if mode not in MODES:
        raise ValueError("unknown inner policy")
    private = mode == "Zk"
    return 40 + 16 + int(private) + 2 * int(private)


def piop_bytes(mode):
    """Public values, roots, zerocheck messages and openings."""
    return EXT_BYTES * (public_fields(mode) + ROW_LOG * AIR_DEGREE + OPENINGS) + 64


def transport(outer, mode, expected=False):
    """Zerocheck, openings and publics. WHIR includes the root."""
    if outer.whir.config.hash_size_bits != 256 or outer.whir.config.batch_size != 1:
        raise ValueError("expected single Keccak tree")
    pcs = proof_size(outer.whir, expected).whir_bytes
    proof = pcs + piop_bytes(mode)
    tx = 164 + 32 * words(proof)
    return proof, tx, 21_000 + 40 * tx, 21_000 + 64 * tx


def exact_size(outer, mode, draws):
    """Compute bytes for actual query paths, sharing leaves and siblings."""
    w = outer.whir
    if w.config.hash_size_bits != 256 or w.config.batch_size != 1:
        raise ValueError("expected single Keccak tree")
    size = piop_bytes(mode) + EXT_BYTES * message_fields(w)
    size += 8 * sum(bits > 0 for bits in w.grinding)
    for i, ((height, q, width), indices) in enumerate(
        zip(trees(w), draws, strict=True)
    ):
        if len(indices) != q or any(not 0 <= i < 1 << height for i in indices):
            raise ValueError("invalid Stage B draws")
        active = set(indices)
        size += 32 + len(active) * width * (EXT_BYTES if i else BASE_BYTES)
        for _ in range(height):
            parents = {i >> 1 for i in active}
            size += 32 * (2 * len(parents) - len(active))
            active = parents
    return size


def calldata(proof, key, output):
    """Actual verify(0,key,output,proof) ABI size, calldata gas and floors."""
    if len(key) != 32 or len(output) != 32:
        raise ValueError("invalid public statement")
    header = bytes.fromhex("dbce17ff") + bytes(32) + key + output
    data = (
        header
        + (128).to_bytes(32, "big")
        + len(proof).to_bytes(32, "big")
        + proof
        + bytes(-len(proof) % 32)
    )
    tokens = 4 * len(data) - 3 * data.count(0)
    return (
        len(data),
        4 * tokens,
        21_000 + 10 * tokens,
        21_000 + 40 * len(data),
        21_000 + 64 * len(data),
    )


def report(details=False):
    from . import beep

    modes, cpu = profiles()
    b = beep.stage_b()
    print(
        f"BEEP Stage B (production) {b.bits:.6f} bits, unconditional "
        f"(certified list size L = 2^{b.params['listLog']}, random domains)"
    )
    if details:
        for term, error in b.terms.items():
            print(f"B {term} {float(error):.14e} {-math.log2(error):.6f} bits")
    for mode, profile in modes.items():
        private = mode == "Zk"
        inner = stage_a(profile, private)
        air = layout(inner.whir, private)
        print(
            f"{mode} Stage A {inner.bits:.6f} bits, AIR {air.rows}/{1 << ROW_LOG} rows, "
            f"{air.permutations} permutations ({air.transcript} transcript), "
            f"{air.claims} claim powers, "
            f"expected inner openings {stage_a_opening_bytes(inner, True)} B"
        )
        print(f"  BEEP union {-math.log2(inner.union + b.union):.6f} bits")
        print("  WHIR Stage B schedules (before BEEP, comparison only):")
        for p in [cpu, *gpu_profiles()]:
            outer = stage_b(p, gpu=p != cpu)
            composed = compose(inner, outer)
            print(
                f"  b0={p.log_inv_rate}, k={p.folding_factors}, m={p.explicit_m}, "
                f"q={p.num_queries}, work={p.grinding_bits_queries}, "
                f"B {outer.bits:.6f}, union {composed.bits:.6f} bits, "
                f"expected {transport(outer, mode, True)[0]} B, "
                f"max {transport(outer, mode)[0]} B"
            )
            if details:
                for label, stage in (("A", inner), ("B", outer)):
                    for term, error in {
                        **stage.errors,
                        **stage.oods,
                        **stage.piop,
                    }.items():
                        print(
                            f"{label} {term} {float(error):.14e} {-math.log2(error):.6f} bits"
                        )


def rust_params():
    """Generate Rust from the same profiles checked in the composition."""
    from . import beep

    modes, _ = profiles()
    outer = beep.stage_b()
    lines = [
        "// Generated by soundcalc_wrapper.codegen. Do not edit.",
        "use super::{WhirParams, WrapMode};",
        "",
    ]
    for mode, p in modes.items():
        private = mode == "Zk"
        inner = stage_a(p, private)
        if inner.union + outer.union > LIMIT:
            raise ValueError("two-stage union below 128 bits")
        dof = zk_dof_requirement(inner.whir)
        lines += [
            f"pub(crate) const {mode.upper()}: WhirParams<'static> = WhirParams {{",
            f"    log_degree: {p.log_degree},",
            f"    log_inv_rate: {p.log_inv_rate},",
            f"    folding_factors: &{p.folding_factors},",
            f"    domain_shrink: &{p.domain_shrink},",
            f"    num_queries: &{p.num_queries},",
            f"    grinding_bits_queries: &{p.grinding_bits_queries},",
            f"    num_ood_samples: &{[1] * (len(p.folding_factors) - 1)},",
            "    batch_size: 1,",
            "    constraint_degree: 3,",
            f"    hash_size_bits: {p.hash_size_bits},",
            f"    wrap_mode: WrapMode::{'Zk' if private else 'NonZk'},",
            "    frontier_depth: 0,",
            f"    min_zk_blinding_dof: {dof},",
            "};",
            "",
        ]
    return "\n".join(lines)
