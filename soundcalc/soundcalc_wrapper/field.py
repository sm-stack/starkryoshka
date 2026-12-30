"""Goldilocks base and cubic challenge field."""

from dataclasses import dataclass
from math import gcd

P = 2**64 - 2**32 + 1
BASE_BYTES = 8
EXT_BYTES = 24


@dataclass(frozen=True)
class Field:
    F: int
    two_adicity: int


GOLDILOCKS3 = Field(P**3, two_adicity=32)


def verify_field():
    # Lucas certificate with the full prime factorization of p-1.
    factors = (2, 3, 5, 17, 257, 65537)
    if (
        P != 0xFFFFFFFF00000001
        or gcd(7, P - 1) != 1
        or pow(7, P - 1, P) != 1
        or any(gcd(pow(7, (P - 1) // q, P) - 1, P) != 1 for q in factors)
    ):
        raise ValueError("invalid Goldilocks generator")

    # A cubic dividing X^(p^3)-X with no linear splitting is irreducible.
    def times_u(v):
        a, b, c = v
        return c, (a + c) % P, b

    def power(n):
        a, b, c = 1, 0, 0
        for bit in bin(n)[2:]:
            v = (
                (a * a + 2 * b * c) % P,
                (2 * a * b + 2 * b * c + c * c) % P,
                (2 * a * c + b * b + c * c) % P,
            )
            a, b, c = times_u(v) if bit == "1" else v
        return a, b, c

    if power(P**3) != (0, 1, 0) or power(P) == (0, 1, 0):
        raise ValueError("reducible Goldilocks cubic")
