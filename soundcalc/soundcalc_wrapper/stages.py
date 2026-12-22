"""Two-stage composition. Algebraic error, generic hash work and capacity are separate."""

import json
import math
from dataclasses import dataclass, replace
from fractions import Fraction

from . import poseidon2
from .field import BASE_BYTES, GOLDILOCKS3, verify_field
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
# Terminal coefficients that depend on nonzero witness blocks.
ACTIVE = {"NonZk": 223, "Zk": 256}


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
    return replace(a, piop=piop, union=a.union - a.piop["LogUp-GKR"] + extra)


def stage_a(p, private):
    verify_field()
    poseidon2.verify()
    integer(p.log_degree, 16, 16)
    if (
        type(private) is not bool
        or p.insecure_test_only is not False
        or p.grinding_bits_queries != [26, 24]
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
    # Equality batching, 17 degree-eight rounds, four terminals, and the unit claim.
    piop = {"Zerocheck": Fraction(17 + GATE_DEGREE * 17 + 3 + 1, GOLDILOCKS3.F)}
    union = a.union - sum(a.piop.values()) + sum(piop.values())
    if union > LIMIT:
        raise ValueError("Stage B below 128 bits")
    return replace(a, piop=piop, union=union)


def transcript_permutations(whir, private):
    """G2 planning layout. Count rate blocks between dependent squeezes.

    Use three lanes for short fold labels (at most seven bytes),
    four for other labels (at most fourteen bytes). Each squeeze
    produces four extension challenges or twelve query indices.
    """

    def blocks(lanes):
        return math.ceil(lanes / poseidon2.RATE)

    # Context, statement, witness root, row point, mask and gate reduction.
    init = blocks(5 + 8 + 14 + 8 + 4) + 3 + private
    gates = 12 * blocks(4 + 3 * GATE_DEGREE + 4) + blocks(
        4 + 3 * (16 + 2 * private) + 4
    )
    # Wiring point and batching, then WHIR session and fold messages.
    pcs = (
        4 + blocks(5 + 8 + 8 + 4) + sum(whir.config.folding_factors) * blocks(3 + 6 + 3)
    )
    for i, q in enumerate(whir.config.num_queries):
        if i == 0:
            pcs += blocks(8 + 4) + blocks(7 + 6)  # next root, OOD and work
        else:
            pcs += blocks(4 + 3 * (1 << whir.log_degrees[-1]) + 6)
        pcs += blocks(q) + blocks(4 + 3 * q + 4)
    return init + gates + pcs + whir.log_degrees[-1]


@dataclass(frozen=True)
class Circuit:
    permutations: int
    base_products: int
    extension_products: int
    bits: int
    inputs: int
    assertions: int

    @property
    def products(self):
        return self.base_products + 5 * self.extension_products

    @property
    def seventh(self):
        return self.permutations * (poseidon2.WIDTH * poseidon2.RF + poseidon2.RP)

    @property
    def cells(self):
        return self.seventh + self.products + self.bits + self.inputs

    @property
    def rows(self):
        return self.seventh + self.products + self.bits + self.assertions


def circuit(whir, private):
    """Projected scalar cells for a fixed-path native verifier, before padding.

    One cell per nonlinear output. Linear combinations are free. Five
    evaluation products at 0, ±1, 2 and infinity per Ef multiplication and three for mixed products.
    The wiring reduction and transcript remain G2 layout assumptions.
    """
    n = whir.config.log_degree
    final = 1 << whir.log_degrees[-1]
    # Unit, two roots, gate messages, terminals, quadratic responses, OOD,
    # final polynomial, and two inverse witnesses for excluded OOD sets.
    inputs = 1 + 8 + 3 * (12 * GATE_DEGREE + 16 + 2 * private + 2 * n + 3 + final)
    assertions = 3 * (12 + n + 2 + 1)
    # Horner interpolation, row equality, gate batch and 16 column MLEs.
    extension = 12 * (GATE_DEGREE + 1) + 255 + 15 + 12 * 16
    extension += private * (12 * GATE_DEGREE + 16)
    extension += 3 * n + final - 1 + 1
    products = bits = 0
    perms = transcript_permutations(whir, private)
    for i, (height, q, width) in enumerate(trees(whir)):
        k = whir.config.folding_factors[i]
        residual = whir.log_degrees[i + 1]
        levels = height // 2
        lanes = width * (3 if i else 1)
        # 64 nonce bits, bounded work output and one canonical u64 per draw.
        bits += 64 + 64 - whir.config.grinding_bits_queries[i] + 64 * q
        perms += q * (levels + math.ceil(lanes / poseidon2.RATE))
        # For each work output and index, exclude an all-ones high word
        # with an inverse witness. Work uses the top 32 of its 64-w bits.
        inputs += 1 + q * (lanes + 12 * levels + 1)
        assertions += 4 + q * (4 + 2)
        # Insert the digest among three sibling inputs by conditional
        # swaps (01 for the low bit, 02 and 13 for the high bit), point derivation and
        # one high-word exclusion check per query.
        products += q * (12 * levels + height + 1)
        # Precompute inverse coset powers, then apply a mixed twiddle and
        # challenge multiplication at each butterfly.
        products += q * (k + 3 * (width - 1))
        extension += q * (width - 1)
        extension += (q + int(i == 0)) * (2 + max(3 * residual - 1, 0))
        if i == 0:
            extension += whir.log_domain_sizes[i + 1]
    return Circuit(perms, products, extension, bits, inputs, assertions)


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
    layout = circuit(inner.whir, inner.whir.config.log_degree == 17)
    if max(layout.cells, layout.rows) > 1 << outer.whir.config.log_degree:
        raise ValueError("projected verifier exceeds outer capacity")
    return Composition(inner, outer, union, min(poseidon2.verify(), 128))


def gate_fields(outer, mode):
    """Full terminal polynomial in both modes until a layout proves padding."""
    if mode not in MODES:
        raise ValueError("unknown inner policy")
    return outer.whir.config.log_degree * GATE_DEGREE + 4


def transport(outer, mode, expected=False):
    """One degree-eight polynomial per row variable and four terminal values. WHIR includes the root."""
    if outer.whir.config.hash_size_bits != 256 or outer.whir.config.batch_size != 1:
        raise ValueError("expected single Keccak tree")
    pcs = proof_size(outer.whir, expected).whir_bytes
    proof = pcs + gate_fields(outer, mode) * EXT_BYTES
    tx = 164 + 32 * words(proof)
    return proof, tx, 21_000 + 40 * tx, 21_000 + 64 * tx


def exact_size(outer, mode, draws):
    """Compute bytes for actual query paths, sharing leaves and siblings."""
    w = outer.whir
    if w.config.hash_size_bits != 256 or w.config.batch_size != 1:
        raise ValueError("expected single Keccak tree")
    size = EXT_BYTES * (gate_fields(outer, mode) + message_fields(w))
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
    modes, cpu = profiles()
    for mode, profile in modes.items():
        private = mode == "Zk"
        inner = stage_a(profile, private)
        layout = circuit(inner.whir, private)
        print(
            f"{mode} Stage A {inner.bits:.6f} bits, projected {layout.cells} cells, "
            f"{layout.rows} rows, {layout.permutations} permutations, "
            f"expected inner openings {stage_a_opening_bytes(inner, True)} B"
        )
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
    modes, b = profiles()
    outer = stage_b(b)
    lines = [
        "// Generated by soundcalc_wrapper.codegen. Do not edit.",
        "use super::{WhirParams, WrapMode};",
        "",
    ]
    for mode, p in [*modes.items(), ("Outer", b)]:
        private = mode == "Zk"
        dof = 0
        if mode != "Outer":
            inner = stage_a(p, private)
            compose(inner, outer)
            dof = zk_dof_requirement(inner.whir)
            lines.append(
                f"pub(crate) const {mode.upper()}_BLOCKS: usize = {ACTIVE[mode]};"
            )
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
