"""Step 0 for the fixed n20 verifier. All security arithmetic uses fractions.

The costs below are substitutions into measured optimized Osaka executions.
They are a screening model, never a new receipt or a universal lower bound.
"""
from fractions import Fraction
from math import log2
from pathlib import Path

from . import rvm, stage_b_rvm as sb, track2
from .field import GOLDILOCKS3
from .profiles import LIMIT

# Inputs to the arithmetic and hash schedule, counted with repetitions.
DRAWS = (29, 23, 20)
LEVELS = (12, 11, 10)
PATHS = sum(n * (2 if i == 0 else 1) * (h + (2 if i == 0 else 4))
            for i, (n, h) in enumerate(zip(DRAWS, LEVELS, strict=True)))
TRANSCRIPT = 200
FOLDS = sum(DRAWS) + 1  # also the two-block I-5 leaf
DIGITS = sum(DRAWS) + 3
EQUALITY = 128
CIRCUIT = (
    ("tape pairs", TRANSCRIPT // 2),
    ("fold inputs", FOLDS),
    ("index pairs", DIGITS),
    ("power inputs", EQUALITY),
    ("dot", 481),
    ("seventh", 38),
    ("multiply-add", 484),
    ("public", 1),
    ("constants", 16),
    ("I-5", 1),
)
WIRED = sum(n for _, n in CIRCUIT)
# Sixteen cycle successors, four per base word. Constants are full base words.
IMAGE = 4 * WIRED + 16 * 16
HASH = IMAGE // 12
BLOCKS = (
    ("permutations", 3 * (1 + HASH + TRANSCRIPT + PATHS + 2)),
    ("folds", 2 * FOLDS),
    ("digits", DIGITS),
    ("powers", EQUALITY),
    *CIRCUIT,
)
CORE_ROWS = sum(n for _, n in BLOCKS)
# One cubic pin per extension-field element, with 223 copy constraints in
# a separate group multiplied by an independent coin after all openings.
PINS = 24 + 107
# Nine nodes with eight children fields, three draws and two inputs,
# eight outputs, 72 inter-layer coordinates and two pins per zero round.
COPY_COUNT = 9 * (8 + 3 + 2) + 8 + 8 * 9 + 2 * 13
POWERS = 90 + PINS + 16 + 1 + 1 + 24 + 56 + 2
DEGREE = max(POWERS, COPY_COUNT) - 1
CORE_CONSTRAINTS = 69
TERM_DEGREE = 18  # tag, position, at most sixteen extension values
TERMS = 2 * 16 + 8  # paired copy fractions and the fixed block links

# n17 Stage B schedule and folded terminal wire.
CLOSING_BYTES = 7 * 2 * 24
QUERIES = (14, 10)
CORE_WORK = (24, 21)
OUTER_WORK = (22, 21)
HEIGHT = 11  # pad the high half of tree 1, still sample exactly 21 bits
LEAF = (128, 3 * 32)
MERKLE = sum(q * (HEIGHT + (n + 11) // 12) for q, n in zip(QUERIES, LEAF, strict=True))
OUTER_TRANSCRIPT = 6 + 90 + 2 * 13 + 21 + 128 // 4
ROWS = 3 * (MERKLE + OUTER_TRANSCRIPT + 9)
PUBLIC = 3 * 32 + 2 * 96 + (107 + 12 * 6 + 2 + 7 * 2 + 1) * 24 + 2 * 8
CONSTRAINTS = 68 + 58 + 32 + 4 + 16 + 8 + 8 + 2 + 1 + 3


def max_proof():
    """Worst case for independent outer binary multiproofs, all distinct."""
    def siblings(log, q):
        return 2 + sum(min(1 << i, q) for i in range(1, log)) - q

    return (PUBLIC + 32 + 96 + (11 * 8 + 90) * 24
            + CLOSING_BYTES + 10 * 144 + 32 + 96 + 16 + 128 * 24
            + sum(q * payload + 32 * siblings(log, q)
                  for q, log, payload in zip(QUERIES, (22, 21), (256, 768), strict=True)))


MAX_PROOF = max_proof()
GAS_LIMIT = 4_200_000
CORE_LIMIT = 900_000


def offsets():
    i = 0
    for name, length in BLOCKS:
        yield name, i, i + length
        i += length


def terminal_terms():
    """A degree-14 batch and seven quadratic rounds, in both commitments."""
    return {
        "final batch": Fraction(4 + QUERIES[1], GOLDILOCKS3.F),
        "final sumcheck": Fraction(2 * 7, GOLDILOCKS3.F),
    }


def core_terms():
    order = GOLDILOCKS3.F
    piop = (CORE_CONSTRAINTS - 1 + 9 * 13 + 84
            + rvm.gkr_error(rvm.CORE_SHRINK_N19) * order
            + 2 * TERM_DEGREE * (TERMS << 13))
    core = sb.beep_terms(7, piop, QUERIES, CORE_WORK)
    core.update(terminal_terms())
    return core


def outer_terms():
    # Charge delta and an extra degree for the independent group coin.
    piop = sb.piop_numerator(CONSTRAINTS, 11, 8, DEGREE + 1)
    outer = sb.beep_terms(5, piop, QUERIES, OUTER_WORK)
    outer.update(terminal_terms())
    return outer


def compose():
    if (IMAGE % 12 or WIRED * 16 >= 1 << 15 or CORE_ROWS > 8192
            or ROWS > 2048 or DEGREE > 350 or MAX_PROOF >= 40000):
        raise ValueError("trace, batching or wire budget exceeded")
    layers = {k: v for k, v in track2.compose().items() if k in (
        "leanVM AIR n26 including bytecode opening", "bridge n24", "shrink n20"
    )}
    layers["fixed circuit n19"] = sum(core_terms().values())
    layers["Stage B n17"] = sum(outer_terms().values())
    if len(layers) != 5 or sum(layers.values()) > LIMIT:
        raise ValueError("wrapper under 128 bits")
    return layers


# Inclusive entry costs from profiling the two optimized Case A contracts.
# Main in B2 includes its final check. Its two satellite calls are separate.
B2_EXEC = 2_696_546
B2_FUNCTIONAL = 838_226
B2_MACHINE = 239_959
B2_QUERIES = 423_397
B2_FINAL = 606_119
B2_PERM = 306_316
B1_INNER = 451_141
B1_PROJECTION = 29_796
B1_LOOKUP = 273_559
B1_REGISTRY = {"production": 33_354, "counter": 33_881, "case_a": 32_893}


# Measured cost of the common extension multiplication frame. The
# estimates for new arithmetic omit loop overhead and memory traffic.
MUL = 268


def core_projection():
    """Include the full second Poseidon2 and all the fixed-circuit work."""
    return {
        "inner PCS including projection": B1_INNER + B1_PROJECTION,
        "one more Poseidon2 AIR (B2)": B2_PERM,
        "fixed arithmetic (B1, without dispatch)": 230_884,
        "block selectors (optimistic B2 proxy)": 57_298,
        "copy, packet and image terms (B1 analogue)": 55_377 + 17_956 + 22_958 + 10_034 + 38_557,
    }


def projection():
    """Screening substitutions. Passing this model would still need receipts."""
    # Separate each leaf into groups of four. The low tables cost 3+3
    # products, the high tables 31+7. For each half we contract 12+4
    # columns then weight 32+8 groups. Keep B1's entire path-sum loop.
    columns = (3 + 3 + 31 + 7 + 2 * (12 + 4 + 32 + 8)) * MUL
    # B1 inner suffix kernels and closing rounds, B2 polynomial loading,
    # plus 127 products for folding the transmitted polynomial locally.
    terminal = 220_806 + 23_749 + 27_970 + 127 * MUL
    overhead = max(intrinsic + B1_REGISTRY[name]
                   for name, _, _, intrinsic, _ in wire_costs())
    return {
        "largest fixture intrinsic plus B1 registry": overhead,
        "B2 outside functional and terminal": B2_EXEC - B2_FUNCTIONAL - B2_FINAL,
        "folded outer terminal": terminal,
        "opening kernels and tables": B2_FUNCTIONAL - B2_MACHINE - B2_QUERIES,
        "factored leaf and query functional": 591_672 - 298_510 + columns,
        "transcript, zerocheck and closing (B1)": 60_047 + 60_555 + 43_222,
        "quaternary copy projection (B1)": B1_LOOKUP,
        **core_projection(),
    }


def wire_costs():
    """Actual verifyFor ABI lengths and data charges, without executing L1."""
    crates = Path(__file__).resolve().parents[2] / "crates"
    proofs = crates / "stage-b-core-pcs/fixtures/vmless"
    statements = crates / "stage-b-rvm/fixtures"
    keys = (
        ("production", bytes.fromhex("0000000000000001000000000000000200000000000000030000000000000004")),
        ("counter", bytes([7]) * 32),
        ("case_a", bytes.fromhex("1959e63eca1e4db4d6eae324e25d0e1b36e69a98c8f0f53e2d21c857d93dd089")),
    )

    def word(x):
        return x.to_bytes(32, "big")

    for i, (name, key) in enumerate(keys):
        proof = (proofs / f"{name}.bin").read_bytes()
        raw = (statements / f"{name}.statement").read_bytes()
        if len(raw) != 65 or raw[0] != 3 or not 0 < len(proof) <= MAX_PROOF:
            raise ValueError("invalid fixture")
        header = (bytes.fromhex("acc1ad91") + word(3) + word(i) + key
                  + raw[33:] + word(160) + word(len(proof)))
        call = header + proof + bytes(-len(proof) % 32)
        tokens = 4 * len(call) - 3 * call.count(0)
        yield name, len(proof), len(call), 21000 + 4 * tokens, 21000 + 10 * tokens


def passes_gate():
    compose()
    return (sum(projection().values()) <= GAS_LIMIT
            and sum(core_projection().values()) <= CORE_LIMIT)


if __name__ == "__main__":
    for name, lo, hi in offsets():
        print(f"{name:30} [{lo:4}, {hi:4})")
    print(f"core {CORE_ROWS}, outer {ROWS}, max B {MAX_PROOF}")
    print(f"delta degree {DEGREE}, independent group degree 1, copies {COPY_COUNT}")
    layers = compose()
    execution = sum(track2.execution_terms().values())
    for name, err in {**layers, "wrapper": sum(layers.values()), "execution": execution,
                      "combined": sum(layers.values()) + execution}.items():
        print(f"{name:48} {-log2(err):.6f} bits")
    gas = projection()
    for name, cost in gas.items():
        print(f"{name:48} {cost:9,}")
    print(f"Projected core {sum(core_projection().values()):,} / {CORE_LIMIT:,}")
    print(f"Projected total {sum(gas.values()):,} / {GAS_LIMIT:,}")
    print("Original screening gate passed" if passes_gate() else "Original screening gate failed")
    print("Fixture, proof, calldata, intrinsic, floor")
    for row in wire_costs():
        print(*row)
