"""I-4 admission of a flat aggregate of two normalized n20 proofs.

    first proof -> bridge n22 -> n20 \\
                                      aggregate n22 -> n20 -> fixed n19 -> n17
    first proof -> bridge n22 -> n20 /

The bridges, the children and the aggregate use the stronger schedules
`AGG_BRIDGE_N22` and `AGG_SHRINK_N20`. The last three layers are the frozen ones
and occur once. The union bound charges every proof once.

This is conditional interactive soundness, like the single chains. It is not a
bound for Fiat-Shamir or for knowledge extraction through the recursion.
"""

from dataclasses import dataclass, replace
from fractions import Fraction
from math import log2

from . import gkr_keccak, leanpcs, rvm, track2, track3, track4, vmless_core
from .field import GOLDILOCKS3, P
from .profiles import LIMIT

ARITY = 2

# Queries and geometry of the single chain. More work and a smaller Johnson m.
AGG_BRIDGE_N22 = replace(
    rvm.BRIDGE_N22,
    name="rvm_aggregate_bridge_n22",
    profile=replace(
        rvm.BRIDGE_N22.profile, explicit_m=11, grinding_bits_queries=[24, 22, 22, 22]
    ),
)
AGG_SHRINK_N20 = replace(
    rvm.SHRINK_N20,
    name="rvm_aggregate_shrink_n20",
    profile=replace(
        rvm.SHRINK_N20.profile, explicit_m=4, grinding_bits_queries=[24, 24, 20]
    ),
)


@dataclass(frozen=True)
class Air:
    """Compiled `Aggregate::KEY`, pinned by `aggregate_machine_is_fixed` and
    `aggregate_relation_size` in core/rvm/src/aggregate/tests.rs."""

    row_log: int = 16
    rows: int = 16_418
    cells: int = 12_480
    transcript: int = 403
    chain: int = 2_874
    restart: int = 201
    constraints: int = 82
    degree: int = 8
    terms_per_row: int = 24
    public_terms: int = 9
    tuple_degree: int = 7


AIR = Air()


def aggregate_layer(air=AIR):
    """Error of the aggregate proof, with the measured size of its relation."""
    if (air.row_log != AGG_BRIDGE_N22.row_log or air.rows > 1 << air.row_log
            or air.cells > 1 << 15 or air.degree > rvm.RVM_DEGREE):
        raise ValueError("aggregate relation exceeds its machine")
    generic = rvm.analyze_rvm_layer(AGG_BRIDGE_N22)
    size = GOLDILOCKS3.F
    zerocheck = Fraction(air.constraints - 1 + air.row_log * (1 + air.degree), size)
    terms = (air.terms_per_row << air.row_log) + air.public_terms
    logup = Fraction(2 * air.tuple_degree * terms, size)
    # The commitment part is the same. Work inflates every term.
    pcs = (generic.union - generic.piop["Work"] - generic.piop["RVM-Zerocheck"]
           - generic.piop["RVM-LogUp"])
    work = max(AGG_BRIDGE_N22.profile.grinding_bits_queries)
    return (pcs + zerocheck + logup) * (1 + Fraction((1 << work) - 1, P))


def _split(terms):
    """Layers of the first proof, and client error, without the fixed tail."""
    fixed = sum(v for k, v in vmless_core.compose().items() if not k.startswith("leanVM"))
    return terms["wrapper"] - fixed, sum(v for k, v in terms.items() if k != "wrapper")


def profiles():
    """(first proof, client) errors of every admitted child.

    The gkr-keccak entries include the client's own interactive error. Those at
    full height bound every admitted batch, index and active row count.
    """
    zero = Fraction(0)
    out = {
        "leanVM": (sum(track2.link_terms().values()), zero),
        "ZisK": (sum(track3.air_terms().values()), zero),
        "SP1 v2": (sum(track4.air_terms().values()), zero),
        "leanPCS Rate16": (leanpcs.dedicated(track2.N25), zero),
        "leanPCS Rate4": (leanpcs.dedicated(track2.N26), zero),
        "gkr-keccak indexed Rate16 N25": _split(
            gkr_keccak.indexed(*gkr_keccak.INDEXED_N25, rate=leanpcs.RATE16)),
        "gkr-keccak indexed Rate4 N25": _split(
            gkr_keccak.indexed(*gkr_keccak.INDEXED_N25_RATE4, rate=leanpcs.RATE4)),
    }
    for rate in (leanpcs.RATE16, leanpcs.RATE4):
        for profile in (track2.N25, track2.N26):
            label = f"Rate{1 << rate} N{profile.log_degree}"
            out[f"gkr-keccak depth 32 {label}"] = _split(
                gkr_keccak.compose(rate, profile=profile))
            height = 1 << (profile.log_degree - rvm.RVM_COL_LOG)
            out[f"gkr-keccak full height {label}"] = max((
                _split(gkr_keccak.indexed(1 << batch, index, height, 160, rate, profile))
                for batch in range(6, 17) for index in range(16, 27)
            ), key=sum)
    return out


def compose(children, air=AIR):
    """Exact layer errors for the (first proof, client) errors of two children.

    Raises unless every layer below L1 has its 131 bits and the sum has 129.
    """
    if len(children) != ARITY:
        raise ValueError("an aggregate has exactly two children")
    base = vmless_core.compose()
    bridge = rvm.analyze_rvm_layer(AGG_BRIDGE_N22).union
    child = rvm.analyze_rvm_layer(AGG_SHRINK_N20).union
    layers = {}
    for i, (first, _) in enumerate(children):
        layers[f"first proof {i}"] = first
        layers[f"bridge n22 {i}"] = bridge
        layers[f"child n20 {i}"] = child
    layers["aggregate n22"] = aggregate_layer(air)
    layers["shrink n20"] = base["shrink n20"]
    layers["fixed circuit n19"] = base["fixed circuit n19"]
    for name, error in layers.items():
        if not 0 <= error <= LIMIT / 8:
            raise ValueError(f"{name} below 131 bits")
    layers["Stage B n17"] = base["Stage B n17"]
    for i, (_, client) in enumerate(children):
        layers[f"client {i}"] = client
    if 2 * sum(layers.values()) > LIMIT:
        raise ValueError("aggregate below 129 bits")
    return layers


def bits(error):
    return -log2(error)


def expected_work():
    """Expected candidates of the three n22 and two n20 proofs with more work."""
    def work(spec):
        return sum(1 << w for w in spec.profile.grinding_bits_queries)
    return (ARITY + 1) * work(AGG_BRIDGE_N22) + ARITY * work(AGG_SHRINK_N20)


if __name__ == "__main__":
    admitted = profiles()
    print("bridge n22", bits(rvm.analyze_rvm_layer(AGG_BRIDGE_N22).union))
    print("child n20", bits(rvm.analyze_rvm_layer(AGG_SHRINK_N20).union))
    print("aggregate n22", bits(aggregate_layer()))
    for name, pair in admitted.items():
        print(f"two of {name:36} {bits(sum(compose([pair] * 2).values())):.6f} bits")
    print("expected grinding candidates", expected_work())
