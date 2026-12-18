"""Proth191 Poseidon2 parameters. See HorizenLabs/poseidon2, poseidon2_rust_params.sage."""

from functools import cache
from itertools import combinations
from math import comb, gcd, log2

from .field import P

RF, RP, WIDTH, RATE, DIGEST = 8, 57, 8, 6, 2
M4 = ((5, 7, 1, 3), (4, 6, 1, 1), (1, 3, 5, 7), (1, 1, 4, 6))
DIAG = (1, 2, 3, 4, 5, 6, 8, 16)


def attacks(full, partial):
    """Exact integer forms of sat_inequiv_alpha for M=128, t=8, alpha=5."""
    # M < log2(p), M/9 < log2(p)/2. Compare powers to avoid rounding logs.
    total = full + partial
    r = WIDTH // 3
    under = r * (full // 2) + partial + 5
    over = (full - 1) * WIDTH + partial + r + under
    return {
        "statistical": full >= (6 if 128 <= (P.bit_length() - 3) * 9 else 10),
        "interpolation": 5 ** (total - 1 - 2) >= 2**128,  # ceil(log_5 8) = 2
        "groebner1": 5**total >= 2**128,
        "groebner2": 5 ** (9 * (total - 7)) >= 2**128,
        "groebner3": 5 ** (2 * (7 * full + partial - 6)) >= 2**128,
        # 2023/537, ceil(2 log2 binomial) >= 128
        "groebner4": comb(over, under) ** 2 > 2**127,
    }


def round_bound():
    raw = next(r for r in range(1, 500) if all(attacks(RF - 2, r).values()))
    return (raw * 1075 + 999) // 1000


def det(matrix):
    if not matrix:
        return 1
    return (
        sum(
            (-1) ** j * x * det([r[:j] + r[j + 1 :] for r in matrix[1:]])
            for j, x in enumerate(matrix[0])
        )
        % P
    )


def remainder(a, b):
    a = list(a)
    inv = pow(b[-1], -1, P)
    while len(a) >= len(b):
        scale = a.pop() * inv % P
        start = len(a) - len(b) + 1
        for i, x in enumerate(b[:-1]):
            a[start + i] = (a[start + i] - scale * x) % P
    while a and not a[-1]:
        a.pop()
    return a


def mul(a, b, mod):
    c = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i + j] += x * y
    return remainder(c, mod)


@cache
def internal_ok(diag):
    """Rabin irreducibility and degree-eight minimal polynomials for M^1..M^16."""
    if (
        len(diag) != WIDTH
        or len(set(diag)) != WIDTH
        or any(not 0 < d < P - 1 for d in diag)
    ):
        return False
    # det(xI - diag(d) - J) = f - f' by the determinant lemma.
    f = [1]
    for d in diag:
        f = [(x - d * y) % P for x, y in zip([0] + f, f + [0])]
    mod = [(x - (i + 1) * y) % P for i, (x, y) in enumerate(zip(f, f[1:] + [0]))]
    x = [0, 1]
    y = x
    for i in range(8):
        z = [1]
        for bit in bin(P)[2:]:
            z = mul(z, z, mod)
            if bit == "1":
                z = mul(z, y, mod)
        y = z
        if i == 3:
            fourth = y
    if y != x or not mod[0]:
        return False
    # No root in F_(p^4) implies no proper factor since every degree divides 8.
    a, b = mod, fourth.copy()
    if len(b) < 2:
        return False
    b[1] = (b[1] - 1) % P
    while b and not b[-1]:
        b.pop()
    while b:
        a, b = b, remainder(a, b)
    if len(a) != 1:
        return False
    u = v = [1]
    for _ in range(16):
        u, v = mul(u, x, mod), mul(v, fourth, mod)
        if u == v:
            return False
    return True


def verify(digest=DIGEST, partial=RP, diag=DIAG):
    if (
        type(digest) is not int
        or gcd(5, P - 1) != 1
        or digest != 2
        or WIDTH - RATE != digest
        or 4 * digest != WIDTH
    ):
        raise ValueError("invalid Poseidon2 exponent, rate or digest")
    if (
        RF != 8
        or type(partial) is not int
        or partial < round_bound()
        or not all(attacks(RF, partial).values())
    ):
        raise ValueError("insufficient Poseidon2 rounds")
    # The block matrix [[2M,M],[M,2M]] has determinant 3^4 det(M)^2.
    for n in range(1, 5):
        for rows in combinations(range(4), n):
            for cols in combinations(range(4), n):
                if not det([[M4[i][j] for j in cols] for i in rows]):
                    raise ValueError("non-MDS M4")
    if not 3**4 * det(M4) ** 2 % P or not internal_ok(tuple(diag)):
        raise ValueError("invalid diffusion matrix")
    return digest * log2(P) / 2


@cache
def constants():
    """Self-shrinking Grain, prime field / power S-box, MSB first."""
    bits = [
        int(b) for b in f"010000{191:012b}{WIDTH:012b}{RF:010b}{RP:010b}" + "1" * 30
    ]

    def step():
        bit = bits[62] ^ bits[51] ^ bits[38] ^ bits[23] ^ bits[13] ^ bits[0]
        bits.pop(0)
        bits.append(bit)
        return bit

    for _ in range(160):
        step()
    out = []
    while len(out) < WIDTH * RF + RP:
        x = 0
        for _ in range(191):
            while not step():
                step()
            x = x * 2 + step()
        if x < P:
            out.append(x)
    return tuple(out)


def permute(state):
    def external(v):
        m = [
            sum(x * y for x, y in zip(row, v[i : i + 4])) for i in (0, 4) for row in M4
        ]
        return [(2 * x + m[i ^ 4]) % P for i, x in enumerate(m)]

    keys = iter(constants())
    v = external(state)
    for i in range(RF + RP):
        if 4 <= i < 4 + RP:
            v[0] = pow(v[0] + next(keys), 5, P)
            total = sum(v)
            v = [(total + d * x) % P for d, x in zip(DIAG, v)]
        else:
            v = external([pow(x + next(keys), 5, P) for x in v])
    return v


def compress(children, tree_id, depth):
    """Four ordered digest pairs with a parent-depth tweak in the last lane."""
    if not (0 <= tree_id < 256 and 0 <= depth < 2**32):
        raise ValueError("invalid node address")
    if len(children) != 4 or any(len(child) != DIGEST for child in children):
        raise ValueError("expected four digest pairs")
    lanes = [x for pair in children for x in pair]
    if any(not 0 <= x < P for x in lanes):
        raise ValueError("noncanonical digest")
    lanes[-1] = (lanes[-1] + (0x4E4F440000000000 | tree_id << 32 | depth)) % P
    return tuple((x + y) % P for x, y in zip(permute(lanes), children[0]))


def rust_keys():
    """Private field representation, checked by codegen and independent permutation vectors."""
    verify()
    lines = [
        "// Generated by soundcalc_wrapper.codegen. Do not edit.",
        "use super::Fp;",
        "",
        "/// Grain round constants in Montgomery form for Stage A.",
        f"pub const ROUND_KEYS: [Fp; {len(constants())}] = [",
    ]
    for x in constants():
        h = f"{(x << 192) % P:048x}"
        words = [
            "0x" + "_".join(h[j : j + 4] for j in range(i, i + 16, 4))
            for i in (32, 16, 0)
        ]
        lines.extend(
            ["    super::Proth191([", *(f"        {w}," for w in words), "    ]),"]
        )
    return "\n".join(lines + ["];", ""])
