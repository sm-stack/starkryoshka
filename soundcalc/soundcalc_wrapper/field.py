"""Deterministic Proth191_3 certificate and representation checks."""

from dataclasses import dataclass
from math import gcd

P = 3 * 2**189 + 1
R = 0x3FFFFFFFFFFFFFFF_FFFFFFFFFFFFFFFF_FFFFFFFFFFFFFFFE
R2 = 0x3555555555555555_5555555555555555_555555555555555D
NEG_INV = 0xFFFFFFFFFFFFFFFF
OMEGA_32 = 0x34B45CED50A7B281_40953A30A7C61CEA_9DE7916551145354


@dataclass(frozen=True)
class Field:
    F: int
    two_adicity: int


PROTH191 = Field(P, 189)


def verify_field() -> None:
    def order(a, n, primes):
        return pow(a, n, P) == 1 and all(pow(a, n // q, P) != 1 for q in primes)

    checks = {
        "three limbs": P == 0x6000000000000000_0000000000000000_0000000000000001,
        "Proth certificate": P == 3 * 2**189 + 1 and pow(5, (P - 1) // 2, P) == P - 1,
        "primitive root": order(10, P - 1, (2, 3))
        and not any(order(a, P - 1, (2, 3)) for a in range(2, 10)),
        "subgroup": order(5, 2**189, (2,)),
        "coset": order(2, 3 * 2**188, (2, 3)),
        "quintic": gcd(5, P - 1) == 1,
        "Montgomery": (2**192 % P, 2**384 % P, -pow(P, -1, 2**64) % 2**64) == (R, R2, NEG_INV),
        "omega_32": OMEGA_32 == pow(5, 2**157, P) and order(OMEGA_32, 2**32, (2,)),
    }
    for name, passed in checks.items():
        if not passed:
            raise ValueError(f"Proth191_3 failed {name}")
