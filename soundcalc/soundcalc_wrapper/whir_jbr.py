"""WHIR Thm 5.2 and BCHKS25, following ethereum/soundcalc aa654545cf8c."""

import math
from dataclasses import dataclass
from fractions import Fraction

from .field import Field


def integer(value, low, high):
    if type(value) is not int or not low <= value <= high:
        raise ValueError(f"expected integer in [{low}, {high}], got {value!r}")


class JohnsonBoundRegime:
    def __init__(self, field, gap_to_radius=None, explicit_m=None):
        if explicit_m is not None:
            integer(explicit_m, 1, 2**32 - 1)
            if gap_to_radius is not None:
                raise ValueError("choose either explicit_m or gap_to_radius")
        if gap_to_radius is not None and not 0 < gap_to_radius < 1:
            raise ValueError("invalid gap")
        self.field = field
        self.gap_to_radius = gap_to_radius
        self.explicit_m = explicit_m

    def get_proximity_parameter(self, rate, dimension):
        root = math.sqrt(rate)
        if self.explicit_m:
            gap = root / (2 * self.explicit_m)
        elif self.gap_to_radius:
            gap = self.gap_to_radius
        else:
            gap = root / 100 if self.field.F > 2**150 else max(rate / 20, root / 100)
        return 1 - root - gap

    def get_max_list_size(self, rate, dimension):
        root = math.sqrt(rate)
        if self.explicit_m:
            return (self.explicit_m + 0.5) / root
        gap = 1 - root - self.get_proximity_parameter(rate, dimension)
        return 1 / (2 * gap * root)

    def get_m(self, rate, dimension):
        if self.explicit_m:
            return self.explicit_m
        root = math.sqrt(rate)
        # Recover eta from rounded gamma exactly as upstream does before ceil.
        gap = 1 - root - self.get_proximity_parameter(rate, dimension)
        return max(3, math.ceil(root / (2 * gap)))

    def get_error_linear(self, rate, dimension):
        gamma = self.get_proximity_parameter(rate, dimension)
        a = self.get_m(rate, dimension) + 0.5
        root = math.sqrt(rate)
        numerator = (2 * a**5 + 3 * a * (gamma * rate)) * (dimension / rate)
        return (numerator / (3 * rate * root) + a / root) / self.field.F

    def get_error_powers(self, rate, dimension, num_functions):
        return self.get_error_linear(rate, dimension) * (num_functions - 1)

    def get_error_multilinear(self, rate, dimension, num_functions):
        return self.get_error_linear(rate, dimension) * math.ceil(
            math.log2(num_functions)
        )


class ExplicitBounds(JohnsonBoundRegime):
    """Round outward for the production union, independent of float display precision."""

    def __init__(self, field, explicit_m):
        super().__init__(field, explicit_m=explicit_m)
        self.factor = Fraction(2 * explicit_m + 1, 2 * explicit_m)
        self.a = Fraction(2 * explicit_m + 1, 2)

    @staticmethod
    def _inverse_root(rate):
        # Rate is an exact power of two. Enclose 1/sqrt(rate) from above.
        scaled = int(1 / rate) << 192
        return Fraction(math.isqrt(scaled - 1) + 1, 2**96)

    def get_proximity_parameter(self, rate, dimension):
        # A lower radius gives an upper query miss probability.
        return 1 - self.factor * Fraction(rate) * self._inverse_root(rate)

    def get_max_list_size(self, rate, dimension):
        return self.a * self._inverse_root(rate)

    def get_error_linear(self, rate, dimension):
        # Substitute gamma/sqrt(rate) = 1/sqrt(rate) - factor before
        # bounding, so all remaining coefficients of the root are positive.
        root_inv = self._inverse_root(rate)
        rho = Fraction(rate)
        line = 2 * self.a**5 * root_inv / (3 * rho) + self.a * (root_inv - self.factor)
        return (line * dimension / rho + self.a * root_inv) / self.field.F


@dataclass(frozen=True)
class WHIRConfig:
    hash_size_bits: int
    log_inv_rate: int
    num_iterations: int
    folding_factors: list[int]
    field: Field
    log_degree: int
    batch_size: int
    power_batching: bool
    grinding_batching_phase: int
    constraint_degree: int
    grinding_bits_folding: list[list[int]]
    num_queries: list[int]
    grinding_bits_queries: list[int]
    num_ood_samples: list[int]
    grinding_bits_ood: list[int]
    domain_shrink: list[int] | None = None


class WHIR:
    def __init__(self, config: WHIRConfig, *, algebraic=False):
        c = self.config = config
        m = c.num_iterations
        self.arity = 4 if algebraic else 2
        integer(c.hash_size_bits, 256, 256)
        integer(c.log_degree, 1, 32)
        integer(c.log_inv_rate, 1, 32)
        integer(m, 1, c.log_degree)
        integer(c.batch_size, 1, 2**32 - 1)
        integer(c.constraint_degree, 3, 2**32 - 1)
        if type(c.power_batching) is not bool:
            raise ValueError("invalid power_batching")
        shrink = [1] * m if c.domain_shrink is None else c.domain_shrink
        for seq in (
            c.folding_factors,
            c.num_queries,
            c.grinding_bits_folding,
            c.grinding_bits_queries,
            shrink,
        ):
            if len(seq) != m:
                raise ValueError("expected one entry per round")
        if len(c.num_ood_samples) != m - 1 or len(c.grinding_bits_ood) != m - 1:
            raise ValueError("expected M-1 OOD entries")
        for count in c.num_ood_samples:
            integer(count, 1, 255)
        self.log_degrees = [c.log_degree]
        self.log_inv_rates = [c.log_inv_rate]
        self.log_domain_sizes = [c.log_degree + c.log_inv_rate]
        for i, (k, delta) in enumerate(zip(c.folding_factors, shrink)):
            degree, rate, domain = (
                self.log_degrees[i],
                self.log_inv_rates[i],
                self.log_domain_sizes[i],
            )
            integer(k, 1, degree)
            integer(delta, 1, min(k, 2))
            integer(domain, k, c.field.two_adicity)
            integer(domain - k, 0, 32)  # Leaf indices fit the wrapper ABI.
            integer(c.num_queries[i], 1, 2 ** (domain - k))
            if len(c.grinding_bits_folding[i]) != k:
                raise ValueError(f"incorrect fold grinding length at {i}")
            if c.field.F <= 2**degree + 2**domain:
                raise ValueError(f"nonpositive OODS denominator at {i}")
            self.log_degrees.append(degree - k)
            self.log_inv_rates.append(rate + k - delta)
            self.log_domain_sizes.append(domain - delta)
            if (
                self.log_inv_rates[-1] < 1
                or self.log_degrees[-1] + self.log_inv_rates[-1] != domain - delta
            ):
                raise ValueError(f"inconsistent code at {i + 1}")

        self.grinding = [
            c.grinding_batching_phase,
            *c.grinding_bits_queries,
            *c.grinding_bits_ood,
            *(w for row in c.grinding_bits_folding for w in row),
        ]
        for w in self.grinding:
            integer(w, 0, 63)
        self.log_grinding_overhead = round(
            math.log2(sum(2**w for w in self.grinding)), 2
        )

    def errors(self, regime: JohnsonBoundRegime) -> dict[str, float | Fraction]:
        """Official labels and unrounded probabilities, with one rate per iteration."""
        c = self.config
        if regime.field != c.field:
            raise ValueError("field mismatch")
        errors = {}
        previous_miss = 0.0
        for i, k in enumerate(c.folding_factors):
            rate, n = 2.0 ** -self.log_inv_rates[i], 2 ** self.log_degrees[i]
            gamma = regime.get_proximity_parameter(rate, n)
            if not 0 < gamma < 1 - math.sqrt(rate):
                raise ValueError(f"invalid proximity radius at {i}")
            # BCHKS25 bounds on gamma and list size depend only on the rate.
            size = regime.get_max_list_size(rate, n)
            if i == 0 and c.batch_size > 1:
                batch = regime.get_error_linear(rate, n)
                if c.power_batching:
                    batch *= c.batch_size - 1
                errors["batching"] = batch / 2**c.grinding_batching_phase
            if i:
                samples = c.num_ood_samples[i - 1]
                ood = size * size * (n / (2 * c.field.F)) ** samples
                errors[f"OOD(i={i})"] = ood / 2 ** c.grinding_bits_ood[i - 1]
                shift = previous_miss + size * (c.num_queries[i - 1] + 1) / c.field.F
                errors[f"Shift(i={i})"] = shift / 2 ** c.grinding_bits_queries[i - 1]
            for s in range(1, k + 1):
                fold = c.constraint_degree * size / c.field.F
                fold += regime.get_error_powers(rate, n >> s, 2)
                errors[f"fold(i={i},s={s})"] = (
                    fold / 2 ** c.grinding_bits_folding[i][s - 1]
                )
            previous_miss = (1 - gamma) ** c.num_queries[i]
        errors["fin"] = previous_miss / 2 ** c.grinding_bits_queries[-1]
        if any(not math.isfinite(e) or e <= 0 for e in errors.values()):
            raise ValueError("invalid or underflowed error")
        return errors

    def get_pcs_security_levels(self, regime):
        return {
            key: math.floor(-math.log2(e)) for key, e in self.errors(regime).items()
        }

    def conservative_oods(self, regime):
        """Union over list pairs once. Keep the excluded-set subtraction exact."""
        c = self.config
        result = {}
        for i in range(1, c.num_iterations):
            n, b = 2 ** self.log_degrees[i], self.log_inv_rates[i]
            remaining = c.field.F - n - 2 ** self.log_domain_sizes[i]
            if regime.explicit_m:
                squared = Fraction((2 * regime.explicit_m + 1) ** 2 * 2**b, 4)
            else:
                squared = Fraction(regime.get_max_list_size(2.0**-b, n)) ** 2
            pairs = squared / 2
            result[f"OOD(i={i})"] = (
                pairs
                * Fraction(n, remaining) ** c.num_ood_samples[i - 1]
                / 2 ** c.grinding_bits_ood[i - 1]
            )
        return result
