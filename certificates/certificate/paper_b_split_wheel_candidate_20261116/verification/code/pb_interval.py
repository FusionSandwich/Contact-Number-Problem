#!/usr/bin/env python3
"""pb_interval: a small, self-contained *outward-rounded* interval engine.

Written from scratch for the Paper B submission package (Nov 10 2026).  It shares no
code with the earlier PR #892/#1000/#1062/#1073/#1146 interval kernels.

Representation: an interval is a pair of Python integers (lo, hi) meaning the real
interval [lo/2^P, hi/2^P], P = 256 fractional bits.  Every operation rounds the lower
end down and the upper end up, so the exact real result is always enclosed.

Transcendentals are implemented with rigorous truncation bounds:
  * sqrt      via integer isqrt on the scaled endpoints (floor / ceil),
  * atan      via argument halving  atan(x)=2 atan(x/(1+sqrt(1+x^2)))  down to x<=1/8 and the
              alternating Taylor series with the standard remainder bound |R_n| <= x^(2n+1)/(2n+1),
  * pi        via Machin's formula 16 atan(1/5) - 4 atan(1/239),
  * acos      acos(x) = 2 atan( sqrt((1-x)/(1+x)) )  for 0 <= x < 1 (we only need this range),
  * cos/sin   of an *interval of angles* are never needed: every angle that appears is the
              acos of an algebraic number, so cos(acos x)=x and sin(acos x)=sqrt(1-x^2) are exact.

Non-goals: speed, generality.  Everything here is deliberately simple enough to audit.
"""
from __future__ import annotations

if not __debug__:
    raise RuntimeError(
        "Paper B certificates require enabled assertions; remove -O/-OO and PYTHONOPTIMIZE."
    )

from fractions import Fraction
from math import isqrt

P = 256                      # fractional bits
ONE = 1 << P


def _fl(num: int, den: int) -> int:
    return num // den


def _ce(num: int, den: int) -> int:
    return -((-num) // den)


class Iv:
    __slots__ = ("lo", "hi")

    def __init__(self, lo: int, hi: int | None = None):
        self.lo = int(lo)
        self.hi = int(lo if hi is None else hi)
        if self.lo > self.hi:
            raise ArithmeticError("empty interval")

    # -- constructors -------------------------------------------------------------
    @staticmethod
    def of(x) -> "Iv":
        """Exact rational -> enclosing interval."""
        if isinstance(x, Iv):
            return x
        f = Fraction(x)
        return Iv(_fl(f.numerator << P, f.denominator), _ce(f.numerator << P, f.denominator))

    # -- elementary operations ----------------------------------------------------
    def __add__(a, b):
        b = Iv.of(b)
        return Iv(a.lo + b.lo, a.hi + b.hi)
    __radd__ = __add__

    def __neg__(a):
        return Iv(-a.hi, -a.lo)

    def __sub__(a, b):
        b = Iv.of(b)
        return Iv(a.lo - b.hi, a.hi - b.lo)

    def __rsub__(a, b):
        return Iv.of(b) - a

    def __mul__(a, b):
        b = Iv.of(b)
        prods = (a.lo * b.lo, a.lo * b.hi, a.hi * b.lo, a.hi * b.hi)
        return Iv(min(prods) >> P, _ce(max(prods), ONE))
    __rmul__ = __mul__

    def __truediv__(a, b):
        b = Iv.of(b)
        if b.lo <= 0 <= b.hi:
            raise ArithmeticError("division by interval containing 0")
        cands_lo = [(x << P) // y for x in (a.lo, a.hi) for y in (b.lo, b.hi)]
        cands_hi = [_ce(x << P, y) for x in (a.lo, a.hi) for y in (b.lo, b.hi)]
        return Iv(min(cands_lo), max(cands_hi))

    def __rtruediv__(a, b):
        return Iv.of(b) / a

    def sqrt(a):
        if a.lo < 0:
            raise ArithmeticError("sqrt of negative interval")
        lo = isqrt(a.lo << P)
        hi = isqrt(a.hi << P)
        if hi * hi < (a.hi << P):
            hi += 1
        return Iv(lo, hi)

    def sq(a):
        return a * a

    # -- comparisons that are *certified* (all of the interval) --------------------
    def lt(a, b):
        return a.hi < Iv.of(b).lo

    def gt(a, b):
        return a.lo > Iv.of(b).hi

    def le(a, b):
        return a.hi <= Iv.of(b).lo

    def ge(a, b):
        return a.lo >= Iv.of(b).hi

    # -- outputs -------------------------------------------------------------------
    def lower(a) -> Fraction:
        return Fraction(a.lo, ONE)

    def upper(a) -> Fraction:
        return Fraction(a.hi, ONE)

    def width(a) -> float:
        return (a.hi - a.lo) / ONE

    def __float__(a):
        return float(Fraction(a.lo + a.hi, 2 * ONE))

    def dec(a, places: int = 20):
        def fmt(fr: Fraction, up: bool):
            q = fr * 10 ** places
            n = _ce(q.numerator, q.denominator) if up else _fl(q.numerator, q.denominator)
            sign = "-" if n < 0 else ""
            n = abs(n)
            return f"{sign}{n // 10**places}.{n % 10**places:0{places}d}"
        return fmt(a.lower(), False), fmt(a.upper(), True)

    def __repr__(self):
        lo, hi = self.dec(12)
        return f"Iv[{lo}, {hi}]"


def imax(*xs: Iv) -> Iv:
    xs = [Iv.of(x) for x in xs]
    return Iv(max(x.lo for x in xs), max(x.hi for x in xs))


def imin(*xs: Iv) -> Iv:
    xs = [Iv.of(x) for x in xs]
    return Iv(min(x.lo for x in xs), min(x.hi for x in xs))


# ---------------------------------------------------------------------------------
# atan, pi, acos
# ---------------------------------------------------------------------------------
_ATAN_TERMS = 80      # with x <= 1/8: x^(2n+1) <= 2^-(6n+3) -> far below 2^-256 after n=45


def _atan_series(x: Iv) -> Iv:
    """atan on 0 <= x <= 1/8 (interval), alternating series with remainder bound."""
    assert x.lo >= 0 and x.hi <= (ONE >> 3)
    x2 = x * x
    term = x
    total = Iv(0)
    for k in range(_ATAN_TERMS):
        t = term / (2 * k + 1)
        total = total + t if k % 2 == 0 else total - t
        term = term * x2
    rem = term / (2 * _ATAN_TERMS + 1)       # next term bounds the truncation error
    return Iv(total.lo - rem.hi, total.hi + rem.hi)


def atan(x) -> Iv:
    """atan of a nonnegative interval; monotone so endpoints are treated separately."""
    x = Iv.of(x)
    assert x.lo >= 0
    return Iv(_atan_pt(Iv(x.lo, x.lo)).lo, _atan_pt(Iv(x.hi, x.hi)).hi)


def _atan_pt(x: Iv) -> Iv:
    k = 0
    while x.hi > (ONE >> 3):
        x = x / (1 + (1 + x * x).sqrt())
        k += 1
    r = _atan_series(x)
    return r * (1 << k)


_PI_CACHE: Iv | None = None


def pi() -> Iv:
    global _PI_CACHE
    if _PI_CACHE is None:
        _PI_CACHE = 16 * atan(Fraction(1, 5)) - 4 * atan(Fraction(1, 239))
    return _PI_CACHE


def acos(x) -> Iv:
    """acos on [0,1) (interval)."""
    x = Iv.of(x)
    if x.lo < 0 or x.hi >= ONE:
        raise ArithmeticError("acos domain [0,1) only")
    arg = ((1 - x) / (1 + x)).sqrt()
    return 2 * atan(arg)


def acos_any(x) -> Iv:
    """acos on (-1,1): uses acos(-x)=pi-acos(x) for negative arguments."""
    x = Iv.of(x)
    if x.lo >= 0:
        return acos(x)
    if x.hi <= 0:
        return pi() - acos(-x)
    raise ArithmeticError("interval straddles 0; split it")


def asin(x) -> Iv:
    x = Iv.of(x)
    return pi() / 2 - acos(x)


def selftest():
    p = pi()
    lo, hi = p.dec(50)
    # compare with 50 known digits of pi
    known = "3.14159265358979323846264338327950288419716939937510"
    assert lo[:50] == known[:50] or lo[:48] == known[:48], (lo, known)
    # acos(1/2) = pi/3
    d = acos(Fraction(1, 2)) - p / 3
    assert abs(float(d)) < 1e-60
    # acos(0) = pi/2
    d = acos(Fraction(0)) - p / 2
    assert abs(float(d)) < 1e-60
    # atan(1) = pi/4
    d = atan(1) - p / 4
    assert abs(float(d)) < 1e-60
    return True


if __name__ == "__main__":
    selftest()
    print("pb_interval selftest OK; pi in", pi().dec(40))
