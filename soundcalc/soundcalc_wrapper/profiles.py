"""Profile parsing, production policy and algebraic union budget."""

import json
import math
from dataclasses import dataclass, replace
from fractions import Fraction
from pathlib import Path

from .field import PROTH191, verify_field
from .sizes import FRONTIER, PIOP_CLAIMS, piop_rounds
from .whir_jbr import WHIR, ExplicitBounds, JohnsonBoundRegime, WHIRConfig, integer

PACKAGE = Path(__file__).resolve().parent
PARAMS = PACKAGE / "params" if (PACKAGE / "params").is_dir() else PACKAGE.parent / "params"
DEGREES = (14, 16, 18, 20)
LIMIT = Fraction(1, 2**128)


@dataclass(frozen=True)
class Profile:
    log_degree: int
    log_inv_rate: int
    explicit_m: int
    folding_factors: list[int]
    domain_shrink: list[int]
    num_queries: list[int]
    grinding_bits_queries: list[int]
    hash_size_bits: int
    insecure_test_only: bool

    def config(self, field=PROTH191):
        m = len(self.folding_factors)
        return WHIRConfig(
            hash_size_bits=self.hash_size_bits,
            log_inv_rate=self.log_inv_rate,
            num_iterations=m,
            folding_factors=self.folding_factors,
            field=field,
            log_degree=self.log_degree,
            batch_size=2,
            power_batching=True,
            grinding_batching_phase=0,
            constraint_degree=3,
            grinding_bits_folding=[[0] * k for k in self.folding_factors],
            num_queries=self.num_queries,
            grinding_bits_queries=self.grinding_bits_queries,
            num_ood_samples=[1] * (m - 1),
            grinding_bits_ood=[0] * (m - 1),
            domain_shrink=self.domain_shrink,
        )


def piop_errors(log_degree, field):
    """One gate batch and one scalar lookup. Mask PCS instances are separate."""
    n = 2**log_degree
    layers = log_degree + 1
    rounds = piop_rounds(log_degree) - log_degree
    # Degree-255 gate batching, row equality, cubic rounds, PCS batching
    # and the private mask linear-combination challenges (nonzero).
    return {
        "GKR": Fraction(255 + 4 * log_degree + PIOP_CLAIMS, field.F)
        + Fraction(1, field.F - 1),
        # Reserve the previous conservative 8-column collision envelope,
        # plus poles, cubic rounds, lambda and branch reductions.
        "LogUp-GKR": Fraction(16 * n * n + 2 * n + 3 * rounds + 2 * layers, field.F)
        + Fraction(2 * log_degree - 1, field.F - 1),
    }


@dataclass(frozen=True)
class Analysis:
    whir: WHIR
    errors: dict[str, float]
    oods: dict[str, Fraction]
    piop: dict[str, Fraction]
    union: Fraction

    @property
    def bits(self):
        return -math.log2(self.union)

    @property
    def minimum(self):
        return math.floor(-math.log2(max(self.errors.values())))

    @property
    def oods_bits(self):
        return -math.log2(max(self.oods.values()))


def analyze(profile, field=PROTH191):
    integer(profile.explicit_m, 1, 2**32 - 1)
    for seq in (
        profile.folding_factors,
        profile.domain_shrink,
        profile.num_queries,
        profile.grinding_bits_queries,
    ):
        if type(seq) is not list:
            raise ValueError("schedule entries must be arrays")
    for q in profile.num_queries:
        integer(q, 1, 255)
    for k in profile.folding_factors:
        integer(k, 1, 32)
    whir = WHIR(profile.config(field))
    if (
        whir.config.num_iterations < 2
        or whir.log_domain_sizes[0] - profile.folding_factors[0] < FRONTIER
    ):
        raise ValueError("wrapper requires an OOD round and a level-9 frontier")
    regime = JohnsonBoundRegime(field, explicit_m=profile.explicit_m)
    for b in whir.log_inv_rates[:-1]:
        rate = 2.0**-b
        if regime.get_proximity_parameter(rate, 1) <= (1 - rate) / 2:
            raise ValueError("outside strict JBR")
    errors = whir.errors(regime)
    oods = whir.conservative_oods(regime)
    piop = piop_errors(profile.log_degree, field)
    # Replace each OOD term once with its stronger bound. Keep rational
    # denominators through comparison, never gate on rounded bit displays.
    union = sum(piop.values()) + sum(oods.values())
    bounded = whir.errors(ExplicitBounds(field, profile.explicit_m))
    union += sum(e for name, e in bounded.items() if name not in oods)
    return Analysis(whir, errors, oods, piop, union)


# Logical 2^10 packed coefficients expand to 2^11 physical WHIR entries.
MASK = Profile(10, 9, 3, [3, 3], [1, 1], [28, 24], [26, 24], 256, False)


def mask_schedule():
    """Witness-only linear opening. Check the exact expanded algebraic union."""
    config = replace(MASK.config(), log_degree=MASK.log_degree + 1, batch_size=1)
    whir = WHIR(config)
    regime = ExplicitBounds(PROTH191, MASK.explicit_m)
    errors = whir.errors(regime)
    errors.update(whir.conservative_oods(regime))
    union = sum(errors.values())
    if (MASK.insecure_test_only or MASK.grinding_bits_queries != [26, 24]
            or union > LIMIT or MASK.explicit_m < 3):
        raise ValueError("invalid GKR mask schedule")
    return whir, union


def verify(profile, *, expanded=False):
    """Only production profiles can pass this entry point."""
    verify_field()
    if profile.insecure_test_only is not False:
        raise ValueError("insecure test profile forbidden in production")
    if profile.log_degree not in DEGREES:
        raise ValueError("unsupported circuit size")
    # Private WHIR adds one low variable without changing the rate or fold schedule.
    result = analyze(replace(profile, log_degree=profile.log_degree+1) if expanded else profile)
    if expanded:
        # Separate roots for the gate batch and the entire lookup tree.
        _, mask_error = mask_schedule()
        result = replace(result, union=result.union + 2 * mask_error)
    if profile.grinding_bits_queries != [26] + [24] * (result.whir.config.num_iterations - 1):
        raise ValueError("production requires 26/24 query grinding")
    for key, error in {**result.errors, **result.piop}.items():
        if error > LIMIT:
            raise ValueError(f"{key} below 128 bits")
    if max(result.oods.values()) > LIMIT:
        raise ValueError("conservative OODS below 128 bits")
    if result.union > LIMIT:
        raise ValueError(f"union below 128 bits ({result.bits:.6f})")
    return result


def load_profiles(directory=PARAMS):
    files = {f"n{n}_128bit_jbr.json": n for n in DEGREES}
    files["fast_test_only.json"] = 16
    files["comparison/n14_b10.json"] = 14
    if {str(p.relative_to(directory)) for p in directory.rglob("*.json")} != set(files):
        raise ValueError("missing or unexpected profile in params/")
    profiles = {}
    for name, n in files.items():
        profile = Profile(**json.loads((directory / name).read_text()))
        if profile.log_degree != n or profile.insecure_test_only is not (
            name == "fast_test_only.json"
        ):
            raise ValueError(f"{name}: inconsistent degree or test-only flag")
        profiles[name] = profile
    if {p.log_inv_rate for p in profiles.values() if p.log_degree == 14} != {10, 12}:
        raise ValueError("Stage B requires b0=10 and b0=12")
    return profiles
