"""Route 4 IOP error budget, independent of collision or ZK assumptions.

All probabilities are Fractions. Level zero uses BCIKS20 unique decoding.
Internal levels use BCHKS25 with an explicit integer m and outward rounding.

As in the leanVM analysis in docs/security.md, we apply BCHKS25 Theorem 4.2
as mutual correlated agreement for a characteristic-2 interleaved Reed–Solomon
code on an additive domain. This is a modelling assumption. Every internal
level has a Johnson multiplicity m >= 3, and `opening_terms` refuses less.
"""

from fractions import Fraction
from math import log2

from . import rvm, track2, vmless_core
from .field import Field, GOLDILOCKS3
from .leanvm import leanvm_work_inflation
from .profiles import analyze
from .whir_jbr import ExplicitBounds

E = 1 << 192
FIELD = Field(E, 0)
WORK = 17
RATE16, RATE4, SHAKE = 4, 2, 1  # log inverse rates
MIN_M = 3  # least Johnson multiplicity of an internal level
# Per-level (queries, fold work, Johnson m). Zero m means unique decoding, for level zero alone.
TABLES = {
    (4, 16): ([130, 40], [0, 0], [0, 32]),
    (4, 17): ([130, 40, 24], [0, 6, 7], [0, 92, 55]),
    (4, 18): ([130, 40, 24], [0, 7, 8], [0, 92, 55]),
    (4, 19): ([130, 40, 24], [0, 8, 9], [0, 92, 55]),
    (4, 20): ([130, 40, 24], [0, 9, 10], [0, 92, 55]),
    (4, 21): ([130, 40, 24], [0, 10, 11], [0, 92, 55]),
    (4, 22): ([130, 41, 25, 18], [0, 0, 0, 0], [0, 10, 4, 3]),
    (4, 23): ([130, 41, 25, 18], [0, 0, 0, 0], [0, 10, 4, 3]),
    (4, 24): ([130, 41, 25, 18], [0, 0, 0, 0], [0, 10, 4, 3]),
    (4, 25): ([130, 41, 25, 18], [0, 0, 0, 0], [0, 10, 4, 3]),
    (4, 26): ([130, 41, 25, 18], [0, 0, 0, 0], [0, 10, 4, 3]),
    (4, 27): ([130, 41, 25, 18, 14], [0, 2, 0, 2, 5], [0, 12, 4, 3, 3]),
    (4, 28): ([130, 41, 25, 18, 14], [0, 3, 0, 3, 6], [0, 12, 4, 3, 3]),
    (4, 29): ([130, 41, 25, 18, 14], [0, 4, 1, 4, 7], [0, 12, 4, 3, 3]),
    (4, 30): ([130, 41, 25, 18, 14], [0, 5, 2, 5, 8], [0, 12, 4, 3, 3]),
    (4, 31): ([130, 41, 25, 18, 14], [0, 6, 3, 6, 9], [0, 12, 4, 3, 3]),
    (4, 32): ([130, 41, 25, 18, 14, 12], [0, 7, 4, 7, 10, 15], [0, 13, 4, 3, 3, 3]),
    (2, 16): ([175, 61], [0, 0], [0, 19]),
    (2, 17): ([176, 61, 31], [0, 0, 0], [0, 24, 6]),
    (2, 18): ([176, 61, 31], [0, 0, 0], [0, 24, 6]),
    (2, 19): ([176, 61, 31], [0, 0, 0], [0, 24, 6]),
    (2, 20): ([176, 61, 31], [0, 0, 0], [0, 24, 6]),
    (2, 21): ([176, 61, 31], [0, 0, 0], [0, 24, 6]),
    (2, 22): ([176, 61, 31, 21], [0, 0, 0, 0], [0, 32, 7, 3]),
    (2, 23): ([176, 61, 31, 21], [0, 0, 0, 0], [0, 32, 7, 3]),
    (2, 24): ([176, 61, 31, 21], [0, 1, 0, 0], [0, 32, 7, 3]),
    (2, 25): ([176, 61, 31, 21], [0, 2, 0, 0], [0, 32, 7, 3]),
    (2, 26): ([176, 61, 31, 21], [0, 3, 0, 0], [0, 32, 7, 3]),
    (2, 27): ([178, 60, 31, 21, 16], [0, 6, 0, 0, 1], [0, 41, 8, 3, 3]),
    (2, 28): ([178, 60, 31, 21, 16], [0, 7, 0, 0, 2], [0, 41, 8, 3, 3]),
    (2, 29): ([178, 60, 31, 21, 16], [0, 8, 1, 0, 3], [0, 41, 8, 3, 3]),
    (2, 30): ([178, 60, 31, 21, 16], [0, 9, 2, 1, 4], [0, 41, 8, 3, 3]),
    (2, 31): ([178, 60, 31, 21, 16], [0, 10, 3, 2, 5], [0, 41, 8, 3, 3]),
    (2, 32): ([178, 60, 31, 21, 16, 13], [0, 13, 4, 3, 6, 11], [0, 54, 8, 3, 3, 3]),
    (1, 16): ([345, 94], [0, 0], [0, 16]),
    (1, 17): ([345, 95, 36], [0, 0, 0], [0, 16, 16]),
    (1, 18): ([345, 95, 39], [0, 9, 0], [0, 16, 16]),
    (1, 19): ([345, 96, 40], [0, 0, 1], [0, 16, 16]),
    (1, 20): ([345, 96, 41], [0, 2, 0], [0, 16, 16]),
    (1, 21): ([345, 96, 41], [0, 3, 1], [0, 16, 16]),
    (1, 22): ([345, 96, 41, 24], [0, 5, 4, 5], [0, 16, 16, 16]),
    (1, 23): ([345, 96, 41, 26], [0, 6, 6, 0], [0, 16, 16, 16]),
    (1, 24): ([345, 96, 41, 26], [0, 7, 8, 3], [0, 16, 16, 16]),
    (1, 25): ([345, 96, 41, 26], [0, 8, 9, 7], [0, 16, 16, 16]),
    (1, 26): ([345, 96, 41, 26], [0, 9, 10, 11], [0, 16, 16, 16]),
    (1, 27): ([345, 96, 41, 26, 18], [0, 10, 12, 15, 12], [0, 16, 16, 16, 16]),
    (1, 28): ([345, 96, 41, 27, 19], [0, 11, 13, 4, 8], [0, 16, 16, 16, 16]),
}


def geometry(n, b):
    """Variables before the fold, fold, log inverse rate, log encoded rows."""
    if not 16 <= n <= 32 or b not in (1, 2, 4):
        raise ValueError("unsupported leanPCS shape")
    levels = []
    while n > 5:
        k = 5 if levels else 6
        levels.append((n, k, b, n - k + b))
        b += k - (1 if len(levels) > 1 else 4)
        n -= k
    return levels


def unique_miss(rate_log):
    return (1 + Fraction(1, 1 << rate_log)) / 2


def opening_terms(n, b):
    queries, grinds, ms = TABLES[b, n]
    levels = geometry(n, b)
    if not (len(levels) == len(queries) == len(grinds) == len(ms)):
        raise ValueError("wrong ladder length")
    terms = {"batch and terminal": Fraction(2*n + 64, E)}
    for i, (d, k, rate, depth) in enumerate(levels):
        rho = Fraction(1, 1 << rate)
        if i == 0:
            if ms[i] or grinds[i]:
                raise ValueError("level zero requires unique decoding without fold work")
            miss = unique_miss(rate)
            for j in range(k):
                terms[f"fold {i}.{j}"] = Fraction(2 + (1 << depth), E)
        else:
            if ms[i] < MIN_M:
                raise ValueError(f"internal level {i} requires a multiplicity of at least {MIN_M}")
            regime = ExplicitBounds(FIELD, ms[i])
            cap = regime.get_max_list_size(rho, 1 << d)
            miss = 1 - regime.get_proximity_parameter(rho, 1 << d)
            terms[f"OOD {i}"] = cap**2 * Fraction(d, 2 * E)
            # The previous query batch is combined with this level's OOD claim.
            terms[f"lambda {i-1}"] = cap * (queries[i-1] + 1) / E
            g = grinds[i]
            inflation = leanvm_work_inflation(g) if g and b != SHAKE else 1
            for j in range(1, k+1):
                line = regime.get_error_linear(rho, 1 << (d-j))
                terms[f"fold {i}.{j}"] = (3*cap/E + line) * inflation / (1 << g)
        work_factor = leanvm_work_inflation(WORK) if b != SHAKE else 1
        terms[f"queries {i}"] = miss**queries[i] * work_factor / (1 << WORK)
    return terms


def dedicated(profile, *, active_rows=None, equalities=None):
    """Case A's two dual pairs, with no guest bytecode opening."""
    rows = profile.log_degree - rvm.RVM_COL_LOG
    pair = analyze(profile, batch_size=2, row_log=rows, algebraic=True)
    pcs = pair.union - sum(pair.piop.values())
    # In a pinned fixed table all lookup numerators and node selectors
    # vanish on padding. The PCS and zerocheck still use the full height.
    nodes = (1 << rows) if active_rows is None else active_rows
    if not 0 < nodes <= 1 << rows:
        raise ValueError("active rows exceed the selected schedule")
    tuples = rvm.RVM_TERMS_PER_ROW * nodes + rvm.RVM_PUBLIC_TERMS
    terminal = profile.num_queries[-1] + 2 * pair.whir.log_degrees[-1] + 128
    # Charge all claim copies as well as terminal and inverse checks.
    if equalities is None:
        equalities = 3 + 1 + 3 + 24 + 26 + 28 + 3 * 21
    algebra = (4*192*tuples + nodes-1 + 130 + equalities*65
               + 4096 + rows*(1+rvm.RVM_DEGREE) + 512 + 2*terminal)
    return (2*pcs + Fraction(algebra, GOLDILOCKS3.F)) * leanvm_work_inflation(
        max(profile.grinding_bits_queries)
    )


def compose(b, log_rows=22):
    """Use the production PIOP bound for both production and replay."""
    if log_rows not in (18, 22):
        raise ValueError("unqualified membership dimensions")
    profile = {RATE16: track2.N25, RATE4: track2.N26}[b]
    fixed = sum(v for k, v in vmless_core.compose().items() if not k.startswith("leanVM"))
    wrapper = fixed + dedicated(profile)
    # Two readings of W at alpha, two each of W and T at s, t, r.
    piop = Fraction(2*(3*(1 << 24)+4) + 4*((1 << 25)+2+1), E)
    inner = piop + sum(sum(opening_terms(n, b).values()) for n in (log_rows+4, log_rows+2, log_rows+6))
    return wrapper, inner, wrapper + inner


def bits(error):
    return -log2(error)


if __name__ == "__main__":
    for b in (RATE16, RATE4):
        for n in range(16, 33):
            print(b, n, TABLES[b, n][:2], f"{bits(sum(opening_terms(n, b).values())):.9f}")
        print("wrapper, inner, end to end", *map(bits, compose(b)))


def upstream_messages(n):
    """Recheck #29's 160-bit messages using the integer Jo26 certificate.

    Mirrors lean_pcs/verifier/tests/whir_table/search.rs at 67e63be3.
    At each level find a valid slack on the 2^-22 grid. The next list is
    already known since we start with the final level.
    """
    from math import isqrt

    def ceil_div(x, y):
        return -(-x // y)

    queries, work, _ = TABLES[SHAKE, n]
    levels = geometry(n, SHAKE)
    root_den, slack_den = 1 << 40, 1 << 22
    result = {}
    next_list = 0
    for i in reversed(range(len(levels))):
        d, k, rate, depth = levels[i]
        block, degree = 1 << depth, (1 << (d-k))-1
        q = queries[i]
        batching = Fraction((q+1)*next_list, E)
        if i == 0:
            miss, cap, exc = unique_miss(rate), 1, block
        else:
            s = isqrt(degree * root_den**2 // block)

            def threshold(root, slack):
                return ceil_div((root*slack_den + slack*root_den)*block,
                                root_den*slack_den)

            lo, hi = 0, slack_den
            while hi-lo > 1:
                mid = (hi+lo)//2
                prob = Fraction(threshold(s+1, mid)-1, block)**q
                if prob + batching <= Fraction(1, 1 << (160-WORK)):
                    lo = mid
                else:
                    hi = mid
            if lo == 0:
                raise ValueError("no admissible Johnson slack")
            agreement = threshold(s+1, lo)
            miss = Fraction(agreement-1, block)
            cap = block*(agreement-degree)//(agreement**2-block*degree)
            theta = max(3, ceil_div((s+1)*slack_den, 2*lo*root_den))
            mu = ceil_div((2*theta+1)*root_den, 2*s)-1
            height = ceil_div((2*theta+1)**2*block, 12*degree)-1
            gap = threshold(s, lo)-degree
            exc = ((2*mu-1)*height + (block-degree-1)*mu
                   + (block-degree)*(height+mu+4*degree*mu*height)//gap)
            result[f"OOD {i}"] = Fraction(cap**2*d, 2*E)
        result[f"fold {i}"] = Fraction(2*cap+exc, E << work[i])
        result[f"queries {i}"] = (miss**q + batching)/(1 << WORK)
        next_list = cap
    return result
