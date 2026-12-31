"""I-4 admission for the fixed SP1 shrink verifier, independent of the inner proof."""

from fractions import Fraction
from math import log2

from . import rvm, track2, vmless_core
from .field import GOLDILOCKS3, P
from .profiles import LIMIT, analyze

PROFILE = track2.N26
KOALA = 2**31 - 2**24 + 1
QUERIES = 94
GRINDING = 22
TERMS = 24 + 16 + 16 + 43 + 13 + 12 + 1


def air_terms(profile=PROFILE):
    """One bus after late-1, two independently opened pairs."""
    h = profile.log_degree - rvm.RVM_COL_LOG
    pair = analyze(profile, batch_size=2, row_log=h, algebraic=True)
    if (profile.insecure_test_only or h != 20
            or any((d - k) % 2 for d, k in zip(pair.whir.log_domain_sizes[:-1],
                                              profile.folding_factors, strict=True))):
        raise ValueError("invalid SP1 schedule")
    pcs = pair.union - sum(pair.piop.values())
    size = GOLDILOCKS3.F
    terminal = profile.num_queries[-1] + 2 * pair.whir.log_degrees[-1] + 128
    # At most 64 gated checks (disjoint fixed selectors), 16 canonical
    # boundaries, one start, 18 groups of up to seven terms and one end.
    checks = 64 + 16 + 2 + (TERMS + 6) // 7
    terms = {
        "fixed and main WHIR": pcs,
        "late pair WHIR": pcs,
        "wiring and range LogUp": Fraction(2 * 2 * (TERMS << h), size),
        "zerocheck": Fraction(checks - 1 + h * (1 + rvm.RVM_DEGREE), size),
        "opening batch": Fraction(4 * 84, size),
        "terminal checks": Fraction(2 * terminal, size),
    }
    work = max(profile.grinding_bits_queries)
    terms["Goldilocks work inflation"] = sum(terms.values()) * Fraction((1 << work) - 1, P)
    return terms


def compose():
    base = vmless_core.compose()
    layers = {"SP1 AIR n26": sum(air_terms().values())}
    for name in ("bridge n22", "shrink n20", "fixed circuit n19", "Stage B n17"):
        layers[name] = base[name]
    for name, error in layers.items():
        if error > (LIMIT if name == "Stage B n17" else LIMIT / 8):
            raise ValueError(f"{name} outside I-4 layer budget")
    if 2 * sum(layers.values()) > LIMIT:
        raise ValueError("wrapper below 129 bits")
    return layers


def query_event():
    """A single conditional Basefold query and work event, outside I-4.

    The longest query uses 21 low bits. Each position has at most
    ceil(K/2^21) preimages. Smaller domains have no larger bias.
    """
    domain = 1 << 21
    density = Fraction(-(-KOALA // domain) * domain, KOALA)
    work = Fraction(-(-KOALA // (1 << GRINDING)), KOALA)
    return (Fraction(9, 16) * density)**QUERIES * work


if __name__ == "__main__":
    layers = compose()
    for label, error in {**layers, "wrapper": sum(layers.values())}.items():
        print(f"{label:28} {-log2(error):.6f} bits")
    print(f"Single conditional query + work event only: {-log2(query_event()):.6f} bits")
    print("SP1 targets 100 bits. No full execution bound or inner credit to I-4.")
