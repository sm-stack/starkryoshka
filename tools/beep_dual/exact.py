"""Exact integer certificates for the vendored Dual-LP band checker.

This module mirrors, bit for bit, the Boolean checker of
`tarn/stage-b-vmless/soundness/Recmo/RS130Dual.lean` and `Recmo/PackedMixture.lean`
(`RawTrial.good`, `RawTrial.checkMass`, `fineFee`, `RawTrial.price`,
`Entry.check`, `exactValue`, `RawBand.cell`, `RawBand.budget`,
`checkBandGrid`, `bandsOK`). The Lean kernel re-checks every certificate with
`decide +kernel`; this file only produces certificates that pass and re-checks
them in Python first.

It has no dependencies beyond the standard library so that the soundcalc
tests can re-verify the committed certificates.

The input alphabet size is `Q = 2^63` (domain points are the top 63 bits of a
Keccak word), as in the vendored checker.
"""
from __future__ import annotations

import math
from dataclasses import dataclass, field
from fractions import Fraction

try:  # optional: GMP integers make the large powers much faster
    from gmpy2 import mpz as _big
except ImportError:  # pragma: no cover
    _big = int

SCALE = 2**48
GRID = 2**30
Q = 2**63
LN2 = math.log(2)
TWO100 = 2**100


# ---------------------------------------------------------------- Ratio / LogBits

@dataclass(frozen=True)
class Ratio:
    """`Ratio`: a nonnegative fraction num / (pred + 1)."""

    num: int
    pred: int

    @property
    def den(self) -> int:
        return self.pred + 1

    def frac(self) -> Fraction:
        return Fraction(self.num, self.den)

    def lean(self) -> str:
        return f"⟨{self.num},{self.pred}⟩"


def ratio_pow2_log(lv: float, bits: int = 40) -> Ratio:
    """A dyadic rational close to `2 ** lv` with a `bits`-bit numerator
    (works for values far below the float range)."""
    fl = math.floor(lv)
    e = bits - fl
    num = round(2.0 ** (lv - fl + bits))
    if e >= 0:
        return Ratio(num, 2**e - 1)
    return Ratio(num << (-e), 0)


def rs_binary(S: int, k: int, y: int) -> int:
    """`rsBinary S k y`: k binary digits of log2(y / S), floored."""
    acc = 0
    while k > 0:
        k -= 1
        w = y * y // S
        if 2 * S <= w:
            acc += 1 << k
            y = w // 2
        else:
            y = w
    return acc


@dataclass(frozen=True)
class LogBits:
    y: int
    p: int
    q: int

    def lower(self) -> int:
        return rs_binary(TWO100, 48, self.y) + (self.p - self.q) * 2**48

    def arg(self) -> Fraction:
        return Fraction(self.y * 2**self.p, TWO100 * 2**self.q)

    def lean(self) -> str:
        return f"⟨{self.y},{self.p},{self.q}⟩"


def logbits_below(X: Fraction) -> LogBits:
    """The LogBits with arg <= X and the largest mantissa, so that
    `lower * unitLog <= log X`."""
    assert X > 0
    e = X.numerator.bit_length() - X.denominator.bit_length()
    # adjust so that 2^e <= X < 2^(e+1)
    while Fraction(2) ** e > X:
        e -= 1
    while Fraction(2) ** (e + 1) <= X:
        e += 1
    p, q = (e, 0) if e >= 0 else (0, -e)
    y = (X * TWO100 * 2**q / 2**p).__floor__()
    lb = LogBits(y, p, q)
    assert TWO100 <= y < 2 * TWO100 and lb.arg() <= X
    return lb


# ---------------------------------------------------------------- RawTrial

@dataclass(frozen=True)
class RawTrial:
    t: int
    z: Ratio
    x: Ratio
    g: Ratio
    r: Ratio
    la: LogBits
    lb: LogBits
    lv: LogBits
    lx: LogBits
    lu: LogBits

    @property
    def A(self) -> int:
        return self.la.lower()

    @property
    def B(self) -> int:
        return self.lb.lower()

    @property
    def V(self) -> int:
        return self.lv.lower()

    @property
    def K(self) -> int:
        return max(max(self.A, self.V), 3 * self.A + self.B - self.V)

    def plus(self, d: int) -> Fraction:
        pair = Fraction(self.t * (self.t - 1) // 2) * self.z.frac() * (self.x.frac() + Fraction(d, Q))
        return 1 + pair + self.g.frac() * (1 + self.r.frac()) ** self.t

    def minus(self) -> Fraction:
        r = self.r.frac()
        return self.g.frac() * (1 + self.t * r + Fraction(self.t * (self.t - 1) // 2) * r * r)

    def good(self, N: int) -> bool:
        return (2 <= self.t <= N and self.g.num > 0 and self.r.num > 0 and self.x.num > 0
                and self.x.frac() <= 1
                and all(TWO100 <= l.y for l in (self.la, self.lb, self.lv, self.lx, self.lu))
                and self.la.arg() <= self.r.frac() / self.x.frac()
                and self.lb.arg() <= self.g.frac() * self.x.frac()
                and self.lv.arg() <= 1 + self.z.frac()
                and self.lx.arg() <= self.x.frac()
                and self.A >= 0 and self.V >= 0)

    def check_mass(self, d: int) -> bool:
        a = self.lu.arg()
        return a * self.plus(d) <= 1 + a * self.minus()

    def lean(self) -> str:
        return ("⟨" + ",".join([str(self.t), self.z.lean(), self.x.lean(), self.g.lean(), self.r.lean(),
                                self.la.lean(), self.lb.lean(), self.lv.lean(), self.lx.lean(),
                                self.lu.lean()]) + "⟩")


@dataclass(frozen=True)
class Layer:
    n: int
    d: int
    m: int
    N: int
    e: int

    def lean(self) -> str:
        return f"⟨{self.n},{self.d},{self.m},{self.N},{self.e}⟩"


def fine_fee_ok(R: RawTrial, L: Layer, fee: int) -> bool:
    lhs = R.K * (R.t * L.e * (L.d + 1) * L.N + L.m * (R.t * (R.t - 1) // 2) * 1000000)
    return lhs <= fee * (1000000 * L.N)


def fine_fee(R: RawTrial, L: Layer) -> int:
    num = R.K * (R.t * L.e * (L.d + 1) * L.N + L.m * (R.t * (R.t - 1) // 2) * 1000000)
    den = 1000000 * L.N
    fee = -((-num) // den)
    assert fine_fee_ok(R, L, fee)
    return fee


def price(R: RawTrial, L: Layer, fee: int) -> int:
    return -R.lu.lower() * L.n - R.lx.lower() * ((R.t - 1) * (L.d + 1)) + fee


def make_trial(t: int, lz: float, lx: float, lg: float, lr: float, d: int) -> RawTrial:
    """Round a float trial (log2 parameters) to an exact RawTrial."""
    z = ratio_pow2_log(lz)
    x = ratio_pow2_log(lx)
    g = ratio_pow2_log(lg)
    r = ratio_pow2_log(lr)
    la = logbits_below(r.frac() / x.frac())
    lb = logbits_below(g.frac() * x.frac())
    lv = logbits_below(1 + z.frac())
    lxb = logbits_below(x.frac())
    # 1 / mass, mass = plus - minus
    tmp = RawTrial(t, z, x, g, r, la, lb, lv, lxb, LogBits(TWO100, 0, 0))
    lu = logbits_below(1 / (tmp.plus(d) - tmp.minus()))
    return RawTrial(t, z, x, g, r, la, lb, lv, lxb, lu)


# ---------------------------------------------------------------- Entry / band

@dataclass(frozen=True)
class Entry:
    raw: RawTrial
    fee: int
    t: int
    w: int
    A: int
    b: int
    V: int
    cost: int

    def check(self, L: Layer) -> bool:
        R = self.raw
        return (R.good(L.N) and R.check_mass(L.d) and fine_fee_ok(R, L, self.fee) and self.w > 0
                and self.t == R.t and self.A == R.A and self.b == R.B and self.V == R.V
                and self.cost == price(R, L, self.fee)
                and 16 * R.z.den <= R.z.num and 3 * 2**47 <= R.K and 3 <= R.t and self.b <= 0)

    def charge(self) -> int:
        return self.w * (self.cost + 264 * SCALE)

    def lean(self, name: str) -> str:
        return f"⟨{name},{self.fee},{self.t},{self.w},{self.A},{self.b},{self.V},{self.cost}⟩"


def make_entry(R: RawTrial, L: Layer, weight: float) -> Entry:
    fee = fine_fee(R, L)
    w = max(1, math.floor(weight * SCALE * LN2))  # weight = w / (scale^2 unitLog)
    return Entry(R, fee, R.t, w, R.A, R.B, R.V, price(R, L, fee))


def triples(t: int) -> int:
    return (t * (t - 1) // 2) * (t - 2) // 3


def exact_value(G: int, l: int, t: int, a: int, b: int, v: int, w: int, pre: bool,
                pw: dict | None = None) -> int:
    """`exactValue G l t a b v w pre` (natural numbers, truncated subtraction)."""
    if pw is not None and (t, l) in pw:
        den, gt1, z, o, dd, r = pw[(t, l)]
    else:
        G = _big(G)
        den = G**t
        gt1 = G ** (t - 1)
        gl = G - l
        p3 = gl ** (t - 3)
        p2 = p3 * gl
        p1 = p2 * gl
        z = p1 * gl
        o = t * l * p1
        dd = (t * (t - 1) // 2) * l * l * p2
        r = triples(t) * l**3 * p3
        if pw is not None:
            pw[(t, l)] = (den, gt1, z, o, dd, r)
    c = 5 * 2**47
    pair = max(0, (v + c) * den - ((v + c) * (z + o) + c * dd + SCALE * r))
    if pre:
        star = max(0, a * t * l * gt1 + b * (z + o + dd) + v * dd - (b * den + a * (o + 2 * dd)))
        val = max(pair, star)
    else:
        val = pair
    return int(w * val // den)


@dataclass
class RawBand:
    D: int
    C: int
    H: int
    B: int
    lo: int
    hi: int
    tests: list = field(default_factory=list)
    front: list = field(default_factory=list)
    rest: list = field(default_factory=list)

    def rhs(self, pre: bool, l: int, pw: dict | None = None) -> int:
        s = sum(exact_value(GRID, l, E.t, max(E.A, 0), max(-E.b, 0), max(E.V, 0), max(E.w, 0), pre, pw)
                for E in self.tests)
        return (max(self.D, 0) + (max(self.C, 0) * SCALE if pre else 0)
                + max(self.B, 0) * SCALE * l * l // GRID**2 + s)

    def slope(self, pre: bool) -> int:
        return (SCALE + (max(-self.H, 0) if pre else 0)) * (SCALE // GRID)

    def cell(self, pre: bool, l: int, h: int, pw: dict | None = None) -> bool:
        return self.slope(pre) * h <= self.rhs(pre, l, pw)

    def budget(self, L: Layer, W: int) -> bool:
        tot = sum(E.charge() for E in self.tests)
        lhs = ((L.n * self.D + self.C * W * SCALE + self.H * (L.d + 1) * SCALE + tot) * L.N
               + self.B * SCALE * (L.d * L.N + L.m - L.d))
        return lhs <= L.m * SCALE**2 * L.N

    def budget_marks(self, L: Layer, W: int) -> float:
        """Left side of the budget in marks (for reporting)."""
        tot = sum(E.charge() for E in self.tests)
        num = ((L.n * self.D + self.C * W * SCALE + self.H * (L.d + 1) * SCALE + tot) * L.N
               + self.B * SCALE * (L.d * L.N + L.m - L.d))
        return num / (SCALE**2 * L.N)

    def check(self, L: Layer, W: int) -> bool:
        return (L.N > 0 and len(self.tests) > 0 and self.H <= 0 and self.D >= 0 and self.C >= 0
                and self.B >= 0 and all(E.check(L) for E in self.tests) and self.budget(L, W)
                and check_grid(GRID, self.lo, GRID, lambda l, h: self.cell(True, l, h), self.front)
                and check_grid(GRID, 0, self.hi, lambda l, h: self.cell(False, l, h), self.rest))


def check_grid(G: int, lo: int, hi: int, test, ends: list) -> bool:
    if not ends:
        return False
    for i, h in enumerate(ends):
        if not (lo <= h <= G and test(lo, h)):
            return False
        if i == len(ends) - 1:
            return h == hi
        lo = h
    return False


def bands_ok(bands: list) -> bool:
    if len(bands) > 64 or not bands:
        return False
    prev = 0
    for i, b in enumerate(bands):
        if not b.lo <= prev:
            return False
        if i == len(bands) - 1:
            return GRID <= b.hi
        prev = b.hi
    return False


def build_grid(band: RawBand, pre: bool, start: int, stop: int, max_cells: int = 4000):
    """Greedy cells: from `l`, the largest `h` with `slope * h <= rhs(l)`.
    Returns the list of right endpoints, or (None, l) at the first stuck point."""
    ends = []
    l = start
    slope = band.slope(pre)
    while True:
        h = min(stop, band.rhs(pre, l) // slope)
        if h < l or (h == l and l != stop):
            return None, l
        ends.append(h)
        if h == stop:
            return ends, None
        if len(ends) > max_cells:
            return None, l
        l = h


def deficit(band: RawBand, pre: bool, l: int, h: int) -> int:
    """How much D must grow so that the cell [l, h] passes."""
    return max(0, band.slope(pre) * h - band.rhs(pre, l))
