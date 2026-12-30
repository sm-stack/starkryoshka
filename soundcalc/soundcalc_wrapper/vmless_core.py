"""Exact I-4 error budgets, trace dimensions and wire costs for the fixed verifier."""
import json
from fractions import Fraction
from math import log2
from pathlib import Path

from . import beep, rvm, track2
from .field import GOLDILOCKS3
from .profiles import LIMIT

# Inputs to the arithmetic and hash schedule, counted with repetitions.
DRAWS = (30, 24, 21)
LEVELS = (12, 11, 10)
PATHS = sum(n * (2 if i == 0 else 1) * (h + (1 if i == 0 else 4))
            for i, (n, h) in enumerate(zip(DRAWS, LEVELS, strict=True)))
TRANSCRIPT = 202
FOLDS = sum(DRAWS) + 1  # also the two-block I-5 leaf
DIGITS = sum(DRAWS) + 3
EQUALITY = 133
CIRCUIT = (
    ("tape pairs", TRANSCRIPT // 2),
    ("fold inputs", FOLDS),
    ("index pairs", DIGITS),
    ("power inputs", EQUALITY),
    ("dot", 494),
    ("seventh", 38),
    ("multiply-add", 447),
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
    core = beep.beep_terms(7, piop, QUERIES, CORE_WORK)
    core.update(terminal_terms())
    return core


def outer_terms():
    # Charge delta and an extra degree for the independent group coin.
    piop = beep.piop_numerator(CONSTRAINTS, 11, 8, DEGREE + 1)
    outer = beep.beep_terms(5, piop, QUERIES, OUTER_WORK)
    outer.update(terminal_terms())
    return outer


def compose():
    if (IMAGE % 12 or WIRED * 16 >= 1 << 15 or CORE_ROWS > 8192
            or ROWS > 2048 or DEGREE > 350 or MAX_PROOF > 39424):
        raise ValueError("trace, batching or wire budget exceeded")
    layers = track2.prefix()
    layers["fixed circuit n19"] = sum(core_terms().values())
    # I-4 charges each chain layer at most 2^-131. Stage B is shared
    # across chains and has its own standalone 128-bit requirement.
    for name, error in layers.items():
        if error > LIMIT / 8:
            raise ValueError(f"{name} below 131 bits")
    outer = sum(outer_terms().values())
    if outer > LIMIT:
        raise ValueError("Stage B n17 below 128 bits")
    layers["Stage B n17"] = outer
    union = sum(layers.values())
    if 2 * union > LIMIT:
        raise ValueError("wrapper below 129 bits")
    return layers


def wire_costs():
    """Actual verifyFor ABI lengths and data charges, without executing L1."""
    root = Path(__file__).resolve().parents[2]
    base = root / "core" / "stage-b-core-pcs/fixtures"
    registry = json.loads((base / "registry.json").read_text())

    def routes():
        # Match registration order in scripts/track_osaka.py. All three
        # dedicated programs are first within their respective VM IDs.
        for name, vm in (("leanvm", 3), ("zisk", 0), ("sp1", 1)):
            directory = base if name == "leanvm" else root / "adapters" / f"{name}-verifier/fixtures"
            info = json.loads((directory / f"{name}.json").read_text())
            proofs = base / "vmless" if name == "leanvm" else directory
            yield name, vm, 0, info["vk"], bytes.fromhex(info["pvh"][2:]), proofs
        for i, (name, key) in enumerate((("production", "vk"), ("counter", "counterVk")), 1):
            raw = (base / f"{name}.statement").read_bytes()
            if len(raw) != 65 or raw[0] != 3:
                raise ValueError("invalid statement")
            yield name, 3, i, registry[key], raw[33:], base / "vmless"
        info = json.loads((base / "leanpcs.json").read_text())
        yield "leanpcs", 3, 3, info["vk"], bytes.fromhex(info["pvh"][2:]), base / "vmless"

        info = json.loads((base / "gkr_keccak.json").read_text())
        yield "gkr-keccak", 3, 4, info["vk"], bytes.fromhex(info["pvh"][2:]), base / "vmless"

    def word(x):
        return x.to_bytes(32, "big")

    for name, vm, index, vk, pvh, proofs in routes():
        proof = (proofs / f"{name.replace('-', '_')}.bin").read_bytes()
        key = bytes.fromhex(vk[2:])
        if len(key) != 32 or len(pvh) != 32 or not 0 < len(proof) <= MAX_PROOF:
            raise ValueError("invalid fixture")
        header = (bytes.fromhex("acc1ad91") + word(vm) + word(index) + key
                  + pvh + word(160) + word(len(proof)))
        call = header + proof + bytes(-len(proof) % 32)
        tokens = 4 * len(call) - 3 * call.count(0)
        yield name, len(proof), len(call), 21000 + 4 * tokens, 21000 + 10 * tokens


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
    print("Fixture, proof, calldata, intrinsic, floor")
    for row in wire_costs():
        print(*row)
