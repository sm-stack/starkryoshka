"""Exact I-4 wrapper union for the Poseidon2 vadcop_final leaf."""

from dataclasses import replace
from fractions import Fraction
from math import log2

from . import rvm, vmless_core
from .field import GOLDILOCKS3, P
from .profiles import LIMIT, analyze
from .whir_jbr import ExplicitBounds

N22 = replace(rvm.BRIDGE_N22.profile, log_inv_rate=2, explicit_m=24,
              num_queries=[128, 62, 41, 31], grinding_bits_queries=[16] * 4)
ROWS = (64, 4595, 18530, 6156, 1, 3882, 3882, 3882, 3882)


def air_terms():
    """Both dual openings, one fixed-multiplicity bus, one degree-eight zerocheck."""
    height = N22.log_degree - 6
    pair = analyze(N22, batch_size=2, row_log=height, algebraic=True)
    if (N22.insecure_test_only or sum(ROWS) > (1 << height)
            or any((d - k) % 2 for d, k in zip(pair.whir.log_domain_sizes, N22.folding_factors))):
        raise ValueError("invalid ZisK schedule or rows")
    pcs = pair.union - sum(pair.piop.values())
    size = GOLDILOCKS3.F
    # The largest operation checks four full width-16 rounds. Disjoint
    # selectors share powers. Bus adds start, twelve pairs and transition.
    checks = 64 + 14
    ports = 24 << height
    terminal = N22.num_queries[-1] + 2 * pair.whir.log_degrees[-1] + 128
    terms = {
        "fixed and main WHIR": pcs,
        "late pair WHIR": pcs,
        "address/value LogUp": Fraction(2 * 2 * ports, size),
        "zerocheck": Fraction(checks - 1 + height * (1 + rvm.RVM_DEGREE), size),
        "opening batch": Fraction(4 * 84, size),
        "terminal checks": Fraction(2 * terminal, size),
    }
    work = max(N22.grinding_bits_queries)
    terms["Goldilocks work inflation"] = sum(terms.values()) * Fraction((1 << work) - 1, P)
    return terms


def compose():
    base = vmless_core.compose()
    layers = {"ZisK AIR n22": sum(air_terms().values())}
    for name in ("bridge n22", "shrink n20", "fixed circuit n19", "Stage B n17"):
        layers[name] = base[name]
    for name, error in layers.items():
        if error > (LIMIT if name == "Stage B n17" else LIMIT / 8):
            raise ValueError(f"{name} outside I-4 layer budget")
    if 2 * sum(layers.values()) ** 2 > LIMIT**2:
        raise ValueError("wrapper below 128.5 bits")
    return layers


def query_event():
    """Conditional single-trial query miss AND work, not an execution bound.

    Given agreement at most 13/48, take 54 independent 20-bit positions
    from 18 low-63-bit lanes. Each lane has point density at most 2/p.
    The independent grinding lane has 2^42 acceptable canonical words.
    """
    regime = ExplicitBounds(GOLDILOCKS3, 6)
    agreement = 1 - regime.get_proximity_parameter(Fraction(1, 16), 1 << 16)
    return agreement**54 * Fraction(1 << 64, P)**18 * Fraction(1 << 42, P)


if __name__ == "__main__":
    layers = compose()
    for label, error in {**layers, "wrapper": sum(layers.values())}.items():
        print(f"{label:28} {-log2(error):.6f} bits")
    print(f"Conditional query + work event only: {-log2(query_event()):.6f} bits")
    print("Full upstream execution bound unavailable. No inner bits credited to I-4.")
