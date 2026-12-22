"""Two-stage composition. Algebraic error, generic hash work and capacity are separate."""

import json
import math
from dataclasses import dataclass, replace
from fractions import Fraction

from . import poseidon2
from .field import P, PROTH191, verify_field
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
    piop_errors,
)
from .sizes import FIELD_BYTES, message_fields, piop_bytes, proof_size, trees
from .whir_jbr import WHIR, integer
from .zk import zk_dof_requirement


# 224 control tiles, followed by four 128-slot permutations per block.
ACTIVE = {"NonZk": 233, "Zk": 249}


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
    extra = Fraction(physical.num_queries[-1] + 2 * a.whir.log_degrees[-1], P)
    return replace(a, piop={**a.piop, "Terminal": extra}, union=a.union + extra)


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
        or p.folding_factors != [4, 5]
        or p.domain_shrink != [1, 1]
        or p.grinding_bits_queries != ([34, 32] if gpu else [26, 24])
        or p.grinding_bits_folding != ([[12] * 4, [12] * 5] if p.log_inv_rate == 14 else None)
        or p.hash_size_bits != 256
        or p.insecure_test_only is not False
        or max(p.num_queries, default=0) > 32
    ):
        raise ValueError("invalid single-tree Stage B schedule")
    a = analyze(p, batch_size=1, row_log=17)
    # Equality batching, 17 sextics, four terminals, and the unit claim.
    piop = {"Zerocheck": Fraction(17 + 6 * 17 + 3 + 1, P)}
    union = a.union - sum(a.piop.values()) + sum(piop.values())
    if union > LIMIT:
        raise ValueError("Stage B below 128 bits")
    return replace(a, piop=piop, union=union)


def bus_estimate(outer, log_slots):
    """Counterfactual S3-A using the existing scalar public lookup codec.

    One tagged table and one query vector, sharing the witness root.
    Reuse the conservative lookup collision allowance and budget six
    extra degrees for batching the two terminals with the four columns.
    This estimate does not authorize a different production verifier.
    """
    integer(log_slots, 7, 10)
    lookup = piop_errors(log_slots, PROTH191)["LogUp-GKR"] + Fraction(6, P)
    # Remove the redundant cubic Zerocheck and its single terminal.
    extra = piop_bytes(log_slots, width=1) - FIELD_BYTES * (3 * log_slots + 1)
    return replace(outer, piop={**outer.piop, "Bus": lookup}, union=outer.union + lookup), extra


def transcript_permutations(whir, private):
    """Count header + payload slots between squeezes. No rejection retries."""

    def blocks(n):
        return (n + 5) // 6

    init = blocks(5 + 2 + 4 * 2 + 2 * 3 + 3)
    # Session, shape, fixed gate digest, beta, row vector, mask, rounds and terminal.
    gate = blocks(5 + 2 + 3 + 1) + 2 + private + 12 + blocks(29 + 2 * private)
    if private:
        gate += 1  # private digest follows mask batching
    # Gamma, root, first lambda, 78 cubics, terminal/branch, mask sum/rho.
    lookup = blocks(5 + 2 + 1) + 1 + 78 + 13 + 24 * private + 1 + private
    merge = blocks(5 + 2 + 6 + private) + private
    wiring = 1 + 3 + 1
    pcs = (
        blocks(5 + 3 + 2 + 2 * whir.config.num_iterations + 1)
        + sum(whir.config.folding_factors)
    )
    for q in whir.config.num_queries[:-1]:
        pcs += 2 + blocks(q + 2)  # OOD, work, gamma
    pcs += blocks((1 << whir.log_degrees[-1]) + 3)  # final polynomial and work
    for height, q, _ in trees(whir):
        pcs += math.ceil(q / (189 // height))
    pcs += blocks(whir.config.num_queries[-1] + 2) + whir.log_degrees[-1]
    return init + gate + lookup + merge + wiring + pcs


@dataclass(frozen=True)
class Circuit:
    permutations: int
    products: int
    bits: int
    inputs: int
    assertions: int

    @property
    def fifth(self):
        return self.permutations * (poseidon2.WIDTH * poseidon2.RF + poseidon2.RP)

    @property
    def cells(self):
        return self.fifth + self.products + self.bits + self.inputs

    @property
    def rows(self):
        return self.fifth + self.products + self.bits + self.assertions


def circuit(whir, private):
    """Fixed expanded paths. Count every wire allocated by stage_b, before padding."""
    n = whir.config.log_degree
    final = 1 << whir.log_degrees[-1]
    # Unit, root, reduction messages, inverse witnesses and quadratic responses.
    inputs = 3 + 352 + 26 * private + 2 + 16 * private + 2 * n + final
    assertions = 3 + 2 + 13 + 2 + 1 + 16 * private + 1
    # Gate batch, lookup tree, wiring, private masks and merge.
    products = 12 * 4 + 24 + 63 + 1 + 255
    products += 13 * 6 + 78 * 6 + 24 + 688
    products += 22 * 3  # materialized inactive lanes in the mini wiring transpose
    products += private * (2 * 13 + 4 * 13 + 270 + 246 + 1)
    # Sparse functional, grouped point prefixes, suffixes and beta batching.
    products += 255 + (1536 + 283 * private) * (1 + private) + 9 * (6 + 2 * private)
    suffix = 17 + 8 + 27 * 8 + (sum(16 - x for x in (11, 10, 9, 7, 6, 5, 2, 0)) if private else 4)
    claims = 34 + 7 * private
    products += (2 * (12 + 15 + 12 + 8) + suffix + claims) * (1 + private) + claims
    products += 3 * n + final - 1 + 1  # quadratic steps, MLE and terminal
    bits = 0
    perms = transcript_permutations(whir, private)
    for i, (height, q, width) in enumerate(trees(whir)):
        k = whir.config.folding_factors[i]
        residual = whir.log_degrees[i + 1]
        samples = math.ceil(q / (189 // height))
        bits += 64 + 191 - whir.config.grinding_bits_queries[i] + 191 * samples
        perms += q * (height // 2 + math.ceil(width / 6))
        inputs += 1 + q * (width + 8 * (height // 2) + 1) + private * 2 * k
        assertions += 3 + 2 * samples + q * (height + 3) + private * 2 * k
        # Select children, derive coset points, fold and reduce shift terms.
        products += q * (3 * height + height + 3 * k + 2 * (width - 1))
        ood = i + 1 < whir.config.num_iterations
        products += (q + ood) * (2 + max(3 * residual - 1, 0))
        if ood:
            inputs += 5  # root, OOD answer, two exclusions
            assertions += 2
            products += whir.log_domain_sizes[i + 1]
    return Circuit(perms, products, bits, inputs, assertions)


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


def omitted_bytes(mode):
    """The terminal remains length 256 algebraically in every profile."""
    if mode not in ACTIVE:
        raise ValueError("unknown inner policy")
    return 24 * (256 - ACTIVE[mode])


def transport(outer, mode, expected=False):
    """One sextic per row variable and four terminal values. WHIR includes the root."""
    if outer.whir.config.hash_size_bits != 256 or outer.whir.config.batch_size != 1:
        raise ValueError("expected single Keccak tree")
    pcs = proof_size(outer.whir, expected).whir_bytes
    proof = pcs + (17 * 6 + 4) * 24 - omitted_bytes(mode)
    tx = 164 + 32 * words(proof)
    return proof, tx, 21_000 + 40 * tx, 21_000 + 64 * tx


def exact_size(outer, mode, draws):
    """Compute bytes for actual query paths, sharing leaves and siblings."""
    w = outer.whir
    if w.config.hash_size_bits != 256 or w.config.batch_size != 1:
        raise ValueError("expected single Keccak tree")
    size = 24 * (17 * 6 + 4 + message_fields(w)) - omitted_bytes(mode)
    size += 8 * sum(bits > 0 for bits in w.grinding)
    for (height, q, width), indices in zip(trees(w), draws, strict=True):
        if len(indices) != q or any(not 0 <= i < 1 << height for i in indices):
            raise ValueError("invalid Stage B draws")
        active = set(indices)
        size += 32 + len(active) * width * 24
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
    data = (header + (128).to_bytes(32, "big") + len(proof).to_bytes(32, "big")
            + proof + bytes(-len(proof) % 32))
    tokens = 4 * len(data) - 3 * data.count(0)
    return (len(data), 4 * tokens, 21_000 + 10 * tokens,
            21_000 + 40 * len(data), 21_000 + 64 * len(data))


def first_tree_floor():
    """Lower bound on worst-case first-tree cost throughout the search space."""
    # At b0=12 each query contributes strictly less than six bits.
    draws = (128 - 26) // 6 + 1
    height = (16 + 7 - 5) // 2
    parents = sum(min(draws, 4**level) for level in range(height))
    return draws + parents  # At least one permutation per distinct leaf.


def permutation_floor(private):
    """Lower bound on worst-case permutations, independent of the outer schedule.

    Relax the final polynomial cap and even allow four iterations. At rate
    2^-b each draw contributes strictly less than b/2 bits under strict JBR.
    Count only dependent GKR coins, final fields and compact openings.
    """
    from itertools import product

    n = 16 + int(private)
    bounds = []
    for rounds, b0 in product((2, 3, 4), range(7, 13)):
        for folds in product(range(1, 6), repeat=rounds):
            remaining = n - sum(folds)
            if remaining < 0:
                continue
            cost = 12 + 78 + math.ceil(2**remaining / 6)
            for i, k in enumerate(folds):
                height = n + b0 - i - k
                rate_log = b0 + sum(folds[:i]) - i
                work = 26 if i == 0 else 24
                q = 2 * (128 - work) // rate_log + 1
                if q > 32 or height % 2:
                    break
                cost += q * math.ceil(2**k / 6)
                cost += sum(min(q, 4**d) for d in range(height // 2))
            else:
                bounds.append(cost)
    return min(bounds)


def report(details=False):
    modes, b = profiles()
    outer = stage_b(b)
    print(f"\n## Two-stage estimate, RF={poseidon2.RF} RP={poseidon2.RP}")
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
        fit = "S-boxes exceed n16" if cells > 2**16 else "S-boxes alone fit n16"
        print(
            f"{mode} A {inner.bits:.6f}, B {outer.bits:.6f}, union {c.bits:.6f} bits, "
            f"generic hash {c.hash_bits:.1f} bits. Transcript/leaves/parents (max spread, "
            f"no retries) {counts}, {sum(counts)} permutations, "
            f"{cells} fifth powers. {fit}."
        )
        print(f"Even with relaxed final size, worst-case lower bound "
              f"{permutation_floor(private) * sboxes} fifth powers")
        layout = circuit(inner.whir, private)
        print(f"Fixed expanded paths {layout}, {layout.cells} cells, {layout.rows} rows")
        if details:
            for label, stage in (("A", inner), ("B", outer)):
                for term, e in {**stage.errors, **stage.oods, **stage.piop}.items():
                    print(f"{label} {term} {float(e):.14e} {-math.log2(e):.6f} bits")
    print("Stage B (proof B, ABI B, all-nonzero Pectra, Glamsterdam)")
    for profile in [b, *gpu_profiles()]:
        gpu = profile != b
        result = stage_b(profile, gpu=gpu)
        print(
            f"{'GPU estimate' if gpu else 'CPU'} b0={profile.log_inv_rate}, "
            f"m={profile.explicit_m}, q={profile.num_queries}, "
            f"work={profile.grinding_bits_queries}, folds={result.whir.config.grinding_bits_folding}, "
            f"outer {result.bits:.6f} bits"
        )
        for mode, p in modes.items():
            composed = compose(stage_a(p, mode == "Zk"), result)
            print(
                f"{mode} union {composed.bits:.6f} bits, prefix {ACTIVE[mode]}, "
                f"expected {transport(result, mode, True)}, maximum {transport(result, mode)}"
            )


def search(private, outer):
    """Minimize fixed witness cells, then union error, over two or three rounds."""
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
                    cost = circuit(whir, private).cells
                    # More queries only increase cost. Smaller m cannot lower the minimum.
                    if best and cost > best[0][0]:
                        continue
                    a = _inner(physical)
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
    for mode, p in [*modes.items(), ("Outer", b)]:
        if mode != "Outer":
            inner = stage_a(p, mode == "Zk")
            compose(inner, outer)
            layout = circuit(inner.whir, mode == "Zk")
            if (224 + layout.permutations + 3) // 4 != ACTIVE[mode]:
                raise ValueError("terminal prefix disagrees with circuit")
            lines.append(f"pub(crate) const {mode.upper()}_BLOCKS: usize = {ACTIVE[mode]};")
            if max(layout.cells, layout.rows) > 1 << b.log_degree:
                raise ValueError("inner verifier exceeds outer capacity")
        private = mode == "Zk"
        lines.extend(
            [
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
                f"    min_zk_blinding_dof: {0 if mode == 'Outer' else zk_dof_requirement(inner.whir)},",
                "};",
                "",
            ]
        )
    return "\n".join(lines)
