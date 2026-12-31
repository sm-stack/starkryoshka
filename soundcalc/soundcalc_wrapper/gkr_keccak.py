"""V2 conditional interactive error, under leanpcs' BCHKS25/Johnson model.

The depth-32 and indexed N25 examples use measured rows and equality counts.
Other profiles remain sizing estimates. This does not certify ZK or Fiat-Shamir security.
"""
from fractions import Fraction

from . import leanpcs, track2, vmless_core


# (active rows, equality checks) pinned by gkr_keccak_depth32 in RVM.
MATERIALIZED = {
    leanpcs.RATE16: (306_810, 91),
    leanpcs.RATE4: (334_014, 112),
}

# (batch, index log, active rows, equality checks) from indexed_blueprint_n25.
INDEXED_N25 = (4096, 18, 410_331, 103)
INDEXED_N25_RATE4 = (4096, 18, 458_106, 110)


def dimensions(depth):
    """Return instance log and the fixed combined commitment log."""
    if not 0 <= depth <= 32:
        raise ValueError("depth outside 0..32")
    return max(2, (depth + 1).bit_length()), 16


def piop_terms(depth):
    """Degree charges in units of 1/|E|, with independent duplex draws."""
    b, _ = dimensions(depth)
    n = b + 6
    return {
        "digest identity": n + 2,
        "chi": 24 * 3 * (n + 3),
        "linear": 2 * 6,
        "column powers": 24 * 4,
        "input lane equality": 5,
        "wiring identity": n,
        "constraint powers": 72,
        "wiring sumcheck": 3 * n,
        "wiring lane powers": 29,
        "claim powers": 2,
        "witness sumcheck": 2 * 12,
        "product identity": 8,
        "product sumcheck": 3 * 8,
        # 24 chi, one linear, wiring, witness, product and 3 projections.
        "mask equation powers": 31 - 1,
        # A nonzero slice discrepancy survives some Moore row. Undo
        # that block's Frobenius before charging a linear g test, then f.
        "ring switch": 2,
        "combined claims": 1,
        "combined sumcheck": 2 * 14,
    }


def compose(rate, depth=32, profile=track2.N25):
    """Exact rational union bound for one opening and the selected wrapper."""
    if rate not in (leanpcs.RATE4, leanpcs.RATE16):
        raise ValueError("only Poseidon2 schedules have these certificates")
    _, n = dimensions(depth)
    fixed = sum(v for k, v in vmless_core.compose().items()
                if not k.startswith("leanVM"))
    active, checks = MATERIALIZED[rate]
    if depth != 32 or profile not in (track2.N25, track2.AGG4_N25):
        active = None
    return {
        "wrapper": fixed + leanpcs.dedicated(profile, active_rows=active, equalities=checks),
        "piop": Fraction(sum(piop_terms(depth).values()), leanpcs.E),
        "combined": sum(leanpcs.opening_terms(n, rate).values()),
    }


def blueprint_dimensions(batch):
    """Return (GKR variables, word variables, masked commitment variables)."""
    if not 64 <= batch <= 65536 or batch & (batch - 1):
        raise ValueError("unsupported batch")
    b = batch.bit_length() - 1
    w = b + (6 if batch < 256 else 5)
    return b + 6, w, w + (4 if w < 15 else 3)


def blueprint_terms(batch=64):
    """Worst case over all programs admitted for this batch."""
    n, w, committed = blueprint_dimensions(batch)
    terms = piop_terms(32)
    # Raw outputs use five lane variables. The prefix selector for
    # additional outputs is multilinear in the instance variables.
    terms["digest identity"] = n + 5
    terms["chi"] = 24 * 3 * (n + 3)
    terms["wiring identity"] = 6
    terms["output batching"] = 1
    # One placement constraint and one bitness check per cell,
    # at most one equation per opcode plus three per addition.
    terms["constraint powers"] = (32 + 32 + 64 + 3) * batch - 1
    terms["wiring sumcheck"] = 3 * n
    terms["wiring lane powers"] = 31
    terms["witness sumcheck"] = 2 * w
    terms["combined sumcheck"] = 2 * (committed - 2)
    return terms


def blueprint(rate, profile=track2.N26, batch=64):
    """Conditional sizing bound. No materialized wrapper is assumed."""
    if rate not in (leanpcs.RATE4, leanpcs.RATE16, leanpcs.SHAKE):
        raise ValueError("unsupported suite")
    _, _, n = blueprint_dimensions(batch)
    fixed = sum(v for k, v in vmless_core.compose().items()
                if not k.startswith("leanVM"))
    return {
        "wrapper": fixed + leanpcs.dedicated(profile),
        "piop": Fraction(sum(blueprint_terms(batch).values()), leanpcs.E),
        "combined": sum(leanpcs.opening_terms(n, rate).values()),
    }


def indexed_terms(batch, index_n):
    """Worst-case algebraic degrees for the public incidence reduction."""
    if not 16 <= index_n <= 26:
        raise ValueError("unsupported public table")
    terms = blueprint_terms(batch)
    factored = batch > 4096
    # A paired selector can emit both a delta and a selection equation.
    # At most 12 such pairs fit per physical row. The exponent cursor
    # advances even for the pins that use their own dense numbering.
    terms["constraint powers"] = (32 + 32 + 64 + 12 + 3) * batch - 1
    terms.update({
        "packed public pin scale": 1,
        # The all-zero slot selector multiplies both sides, so charge
        # its vanishing even if no honest entry uses the literal lane.
        "zero slot selector": batch.bit_length() - 1,
        "endpoint lane powers": 79 - 1,
        "literal batching": 1,
        # Three slot/lane and three exponent factors, one or two
        # selector bits, and at most four source/destination factors.
        "incidence sumcheck": (12 if factored else 11) * index_n,
        "factor powers": 23 - 1,
        # Widest address group times the equality kernel.
        "address sumcheck": (9 if factored else 8) * index_n,
        "index ring switch": 2,
        "index ring sumcheck": 2 * index_n,
    })
    return terms


def paired_opening(n, rate):
    """One chain, with two authenticated base leaves per sampled position."""
    terms = leanpcs.opening_terms(n, rate)
    # A single interleaved word is checked at t shared positions. Two
    # authentication paths give no additional independent proximity trials.
    terms["paired queries"] = terms.pop("queries 0")
    depth = leanpcs.geometry(n, rate)[0][-1]
    # Conservatively charge the unique-decoding line exception as for a
    # base fold, plus one bad combination of the two evaluation errors.
    # The two cross values are fixed before either challenge is drawn.
    terms["gamma"] = Fraction((1 << depth) + 1, leanpcs.E)
    terms["eta"] = Fraction(1, leanpcs.E)
    return terms


def indexed(batch, index_n, active_rows, equalities, rate=leanpcs.RATE16,
            profile=track2.N25):
    """One paired WHIR opening and the selected first proof, N25 or N26, with
    the work of a single chain or of an aggregate of four.

    Active rows are those of the verifier circuit. They do not depend on the
    schedule, which only adds padding. SHAKE is a sizing estimate only.
    """
    if profile not in (track2.N25, track2.N26, track2.AGG4_N25, track2.AGG4_N26):
        raise ValueError("unsupported first proof")
    if rate not in (leanpcs.RATE16, leanpcs.RATE4, leanpcs.SHAKE):
        raise ValueError("unsupported indexed profile")
    if equalities <= 0:
        raise ValueError("missing equality checks")
    fixed = sum(v for k, v in vmless_core.compose().items()
                if not k.startswith("leanVM"))
    return {
        "wrapper": fixed + leanpcs.dedicated(profile, active_rows=active_rows,
                                              equalities=equalities),
    } | indexed_client(batch, index_n, rate)


def indexed_client(batch, index_n, rate):
    """The terms of `indexed` that do not depend on the first proof."""
    n = max(blueprint_dimensions(batch)[2], index_n + 1)
    return {
        "piop": Fraction(sum(indexed_terms(batch, index_n).values()), leanpcs.E),
        "paired": sum(paired_opening(n, rate).values()),
    }


if __name__ == "__main__":
    for rate, shape in ((leanpcs.RATE16, INDEXED_N25), (leanpcs.RATE4, INDEXED_N25_RATE4)):
        indexed_budget = indexed(*shape, rate=rate)
        print(f"Indexed Rate{1 << rate} N25", {k: leanpcs.bits(v) for k, v in indexed_budget.items()},
              "conditional total", leanpcs.bits(sum(indexed_budget.values())))
        full = indexed(65536, 20, 1 << 20, 160, rate, track2.N26)
        print(f"Indexed Rate{1 << rate} N26, B = 65536 at full height",
              leanpcs.bits(sum(full.values())))
    for suite in (leanpcs.RATE16, leanpcs.RATE4, leanpcs.SHAKE):
        print("Blueprint N26 estimate", suite, leanpcs.bits(sum(blueprint(suite).values())))
    for rate in (leanpcs.RATE16, leanpcs.RATE4):
        for profile in (track2.N25, track2.N26):
            terms = compose(rate, profile=profile)
            print(f"Rate{1 << rate} N{profile.log_degree}",
                  {k: leanpcs.bits(v) for k, v in terms.items()},
                  "conditional total", leanpcs.bits(sum(terms.values())))
