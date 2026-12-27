"""Five-layer Track 2 wrapper and separate, conditional Case A execution budget."""

from fractions import Fraction
from math import log2

from . import rvm, stage_b_rvm
from .field import Field, GOLDILOCKS3, P
from .leanvm import LEANVM_EXTENSION_ORDER, LEANVM_UPSTREAM_REV, case_a_work_inflation
from .profiles import LIMIT, Profile, analyze
from .whir_jbr import ExplicitBounds

N26 = Profile(
    log_degree=26, log_inv_rate=4, explicit_m=6,
    folding_factors=[4, 4, 4, 4, 4], domain_shrink=[2, 2, 2, 2, 1],
    num_queries=[58, 39, 30, 24, 21], grinding_bits_queries=[24, 24, 22, 20, 20],
    hash_size_bits=256, insecure_test_only=False,
)
# (remaining variables, log inverse rate, folds, draws, work).
# This opening uses a binary additive domain and multilinear OOD samples.
BYTECODE = ((23, 4, 6, 66, 17), (17, 7, 4, 38, 17),
            (13, 10, 4, 26, 17), (9, 13, 4, 21, 17))


# leanEthereum/leanVM@521e2b2, ported in leanvm-verifier/src/whir.rs
# (WHIR_QUERIES at stack log 23, log inverse rate 4, QUERY_GRINDING_BITS).
EXECUTION = ((23, 4, 6, 56, 17), (17, 7, 4, 32, 17),
             (13, 10, 4, 23, 17), (9, 13, 4, 18, 17))
EQUALITY_CHECKS = 79  # witness::tests::case_a_witness_size


def _binary_terms(name, schedule):
    """Conditional additive-domain model with explicit m=4 and multilinear OOD."""
    size = LEANVM_EXTENSION_ORDER
    regime = ExplicitBounds(Field(size, 0), 4)
    terms = {}
    for level, (d, b, k, draws, work) in enumerate(schedule):
        rate = Fraction(1, 1 << b)
        cap = regime.get_max_list_size(rate, 1 << d)
        if cap > 4096 or draws + 1 > 128:
            raise ValueError(f"{name} shift budget exceeded")
        miss = 1 - regime.get_proximity_parameter(rate, 1 << d)
        terms[f"{name} OOD {level}"] = cap**2 * Fraction(d, 2 * size)
        terms[f"{name} folds {level}"] = sum(
            3 * cap / size + regime.get_error_linear(rate, 1 << (d - j))
            for j in range(1, k + 1)
        )
        terms[f"{name} queries {level}, work {work}"] = (
            (miss**draws + Fraction(4096 * 128, size))
            * case_a_work_inflation(work) / (1 << work)
        )
    return terms


def bytecode_terms():
    terms = _binary_terms("bytecode", BYTECODE)
    terms["bytecode batch and tail"] = Fraction(128, LEANVM_EXTENSION_ORDER)
    return terms


def execution_terms():
    """Separate from I-4. Assume the upstream non-PCS degree envelope
    (transcript.rs) for at most the 574 squeezes pinned by tests/count.rs.
    Allow 512 stacked claims and the same tail allowance as the guest opening.
    """
    terms = _binary_terms("execution", EXECUTION)
    size = LEANVM_EXTENSION_ORDER
    terms["execution non-PCS"] = Fraction(574 * (1 << (23 + 2)), size)
    terms["execution batch and tail"] = Fraction(512 + 128, size)
    return terms


def link_terms():
    """Charge both independently opened pairs and both lookup rounds."""
    profile = N26
    rows = profile.log_degree - rvm.RVM_COL_LOG
    pair = analyze(profile, batch_size=2, row_log=rows, algebraic=True)
    pcs = pair.union - sum(pair.piop.values())
    if profile.insecure_test_only or any(
        (domain - fold) % 2
        for domain, fold in zip(pair.whir.log_domain_sizes, profile.folding_factors)
    ):
        raise ValueError("invalid n26 PCS")
    size = GOLDILOCKS3.F
    nodes = 1 << rows
    tuples = rvm.RVM_TERMS_PER_ROW * nodes + rvm.RVM_PUBLIC_TERMS
    terminal = profile.num_queries[-1] + 2 * pair.whir.log_degrees[-1] + 128
    terms = {
        "fixed and main WHIR": pcs,
        "late pair WHIR": pcs,
        "late-1 LogUp beta^192": Fraction(2 * 192 * tuples, size),
        "late-2 LogUp beta'^192": Fraction(2 * 192 * tuples, size),
        "Q* node batch": Fraction(nodes - 1, size),
        "Q* evaluation": Fraction(126 + 4, size),
        "equalities at (z,w)": Fraction(EQUALITY_CHECKS * (63 + 2), size),
        "zerocheck": Fraction(4096 + rows * (1 + rvm.RVM_DEGREE), size),
        "opening batch": Fraction(512, size),
        "terminal checks": Fraction(2 * terminal, size),
    }
    work = max(profile.grinding_bits_queries)
    terms["Goldilocks work inflation"] = sum(terms.values()) * Fraction((1 << work) - 1, P)
    terms.update(bytecode_terms())
    return terms


def compose():
    base = stage_b_rvm.compose()
    link = sum(link_terms().values())
    if link > LIMIT:
        raise ValueError("leanVM link below 128 bits")
    if link > LIMIT / 8:
        raise ValueError("leanVM link below I-4 admission threshold")
    layers = {
        "leanVM AIR n26 including bytecode opening": link,
        "bridge n24": base.layers[0].union,
        "shrink n20": base.layers[1].union,
        "core n19": base.layers[2].union,
        "Stage B n18": base.stage_b.union,
    }
    if 2 * sum(layers.values()) ** 2 > LIMIT**2:
        raise ValueError("Track 2 chain below 128.5 bits")
    return layers


def report():
    layers = compose()
    print("## Track 2 · n26 with two dual WHIR openings")
    print()
    print(f"Outer queries {N26.num_queries}, work {N26.grinding_bits_queries}.")
    print()
    print("| Term | Bits |")
    print("|---|---:|")
    for name, error in link_terms().items():
        print(f"| {name} | {-log2(error):.3f} |")
    for name, error in layers.items():
        print(f"| **{name}** | **{-log2(error):.3f}** |")
    wrapper = sum(layers.values())
    print(f"| **Five-layer union** | **{-log2(wrapper):.3f}** |")
    print()
    inner = sum(execution_terms().values())
    queries = [level[3] for level in EXECUTION]
    print(f"Separate conditional execution model, leanVM {LEANVM_UPSTREAM_REV}, "
          f"queries {queries}, 17 work bits per level, explicit m=4.")
    print()
    print("| Accounting outside the I-4 gate | Bits |")
    print("|---|---:|")
    print(f"| Inner leanVM execution ε_exec | {-log2(inner):.3f} |")
    print(f"| Wrapper + ε_exec | {-log2(wrapper + inner):.3f} |")
    print()
