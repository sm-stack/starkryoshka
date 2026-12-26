#!/usr/bin/env python3
"""Row count of the Track 2 dedicated leanVM AIR, from the measured Case A counts.

The counts come from `cargo test -p starkryoshka-leanvm-verifier --release
--features count,test-vectors --test count -- --nocapture`, which pins them.
The cell costs are the model of `docs/track2-leanvm-air-design.md`. Stdlib only.
"""

from fractions import Fraction as F

COLS, TERMS = 64, 24  # cells and lookup terms per row

# Measured: one Case A reduction (statement digest, execution, raised claim).
EXECUTION = dict(
    e_nodes=40_062, k_nodes=3_975,
    e_mul=77_613, e_mul_k=4_852, k_mul=4_450, k_square=2_098, e_square=2_651, k_inv=48,
    poseidon2=1_909 + 886 + 1_276, merkle_nodes=1_909, keccak=13,
    observe=2_246, squeeze=574, leaf_words=7_088,
)
# The batched opening of the raised and the deferred claim on the fixed 2^23-word
# bytecode at rate 2^-4 has the shape of the measured stacked opening (23
# variables, 2^23 words, 64 lanes, queries 56/32/23/18), so it is charged that
# phase. Every K node is in that phase.
OPENING = dict(
    e_nodes=13_512 - 3_975, k_nodes=3_975,
    e_mul=11_636, e_mul_k=2_151, k_mul=4_450, k_square=2_098, e_square=1_152, k_inv=48,
    poseidon2=1_909 + 886 + 77, merkle_nodes=1_909, keccak=0,
    observe=87, squeeze=82, leaf_words=7_088,
)

E_NODE = max(F(192 + 192, COLS), F(192, TERMS))  # bits and carries; carries range-checked
K_NODE = max(F(64 + 64, COLS), F(64, TERMS))
E_INPUT = F(192, COLS)  # bits only
CHALLENGE = E_INPUT + F(6 * 32, COLS)  # bits, then the high halves of six lanes
K_INPUT = F(64, COLS)
LINKS = F(3, TERMS)  # two operands and the product, on the bus
POSEIDON2 = 3  # the RVM chip
KECCAK_F = F(24 * (320 + 1600 + 1600), COLS)  # parities, theta output, chi output
MUX = F(8, COLS)  # ordered children of a Merkle node
RANGE_TABLE = 1 << 10


def rows(c):
    products = c["e_mul"] + c["e_mul_k"] + c["k_mul"] + c["k_square"] + c["e_square"] + c["k_inv"]
    return {
        "E nodes": c["e_nodes"] * E_NODE,
        "K nodes": c["k_nodes"] * K_NODE,
        "inputs": c["observe"] * E_INPUT + c["squeeze"] * CHALLENGE + c["leaf_words"] * K_INPUT,
        "operand links": products * LINKS,
        "Poseidon2": c["poseidon2"] * POSEIDON2,
        "Keccak-f": c["keccak"] * KECCAK_F,
        "Merkle muxes": c["merkle_nodes"] * MUX,
    }


def main():
    parts = [("execution", rows(EXECUTION)), ("bytecode opening", rows(OPENING))]
    blocks = list(parts[0][1])
    print(f"| Block | {' | '.join(name for name, _ in parts)} | Total |")
    print("|---|" + "---:|" * (len(parts) + 1))
    total = F(0)
    for b in blocks:
        values = [p[b] for _, p in parts]
        total += sum(values)
        print(f"| {b} | " + " | ".join(f"{float(v):,.0f}" for v in values) + f" | {float(sum(values)):,.0f} |")
    total += RANGE_TABLE
    print(f"| range table | | | {RANGE_TABLE:,} |")
    print(f"| **total** | | | **{float(total):,.0f}** |")
    for n, log in [("n24", 18), ("n25", 19)]:
        print(f"{n}: {float(total) / (1 << log):.3f} of 2^{log} = {1 << log:,} rows")


if __name__ == "__main__":
    main()
