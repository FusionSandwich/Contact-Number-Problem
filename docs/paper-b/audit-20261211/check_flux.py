"""Independent Paper B normal-flux appendix checks; Python standard library only.

Run: python -B check_flux.py
No manuscript/certificate imports, network, files written, or float arithmetic.
Pi is bounded by the alternating series and Machin's exact identity
pi = 16 atan(1/5) - 4 atan(1/239). Every sqrt is rounded outwards
using integer square roots on the rational endpoints, to 70 decimals.
All numerical claims below are rational comparisons after enclosure.
"""
from fractions import Fraction as Q
from math import isqrt

if not __debug__:
    raise RuntimeError('Exact gates require enabled assertions')


class I:
    def __init__(self, lo, hi=None):
        self.lo = Q(lo)
        self.hi = Q(lo if hi is None else hi)
        assert self.lo <= self.hi

    @staticmethod
    def of(x):
        return x if isinstance(x, I) else I(x)

    def __add__(self, other):
        z = self.of(other)
        return I(self.lo + z.lo, self.hi + z.hi)

    __radd__ = __add__

    def __neg__(self):
        return I(-self.hi, -self.lo)

    def __sub__(self, other):
        return self + -self.of(other)

    def __rsub__(self, other):
        return self.of(other) - self

    def __mul__(self, other):
        z = self.of(other)
        values = [x*y for x in (self.lo, self.hi) for y in (z.lo, z.hi)]
        return I(min(values), max(values))

    __rmul__ = __mul__

    def __truediv__(self, other):
        z = self.of(other)
        assert z.lo > 0 or z.hi < 0
        return self * I(1/z.hi, 1/z.lo)

    def __rtruediv__(self, other):
        return self.of(other) / self

    def __pow__(self, power):
        assert isinstance(power, int) and power >= 0
        if power == 0:
            return I(1)
        if power % 2 == 0 and self.lo <= 0 <= self.hi:
            return I(0, max(self.lo**power, self.hi**power))
        values = [self.lo**power, self.hi**power]
        return I(min(values), max(values))

    def sqrt(self):
        assert self.lo >= 0
        scale = 10**70
        def floor_sqrt(x):
            n = isqrt((x.numerator * scale**2) // x.denominator)
            assert Q(n, scale)**2 <= x < Q(n+1, scale)**2
            return Q(n, scale)
        return I(floor_sqrt(self.lo), floor_sqrt(self.hi) + Q(1, scale))

    def positive(self):
        assert self.lo > 0, (self.lo, self.hi)

    def negative(self):
        assert self.hi < 0, (self.lo, self.hi)

    def text(self, digits=12):
        scale = 10**digits
        lo = (self.lo * scale).__floor__()
        hi = (self.hi * scale).__ceil__()
        def fixed(n):
            sign = '-' if n < 0 else ''
            n = abs(n)
            return f'{sign}{n//scale}.{n%scale:0{digits}d}'
        return f'[{fixed(lo)}, {fixed(hi)}]'


def atan_inverse(q, terms):
    partial = sum((Q(-1 if n % 2 else 1, (2*n+1)*q**(2*n+1))
                   for n in range(terms)), Q(0))
    next_partial = partial + Q(-1 if terms % 2 else 1,
                              (2*terms+1)*q**(2*terms+1))
    return I(min(partial, next_partial), max(partial, next_partial))


PI = 16*atan_inverse(5, 140) - 4*atan_inverse(239, 42)
r = Q('1.58731')
S = 4*PI*r*r
vf = 4*I(2).sqrt()
vd = (13000 - 5800*I(5).sqrt()).sqrt()
k = (r**3 - Q('1.259')**3)/(3*r*r)
assert Q(9, 5) > k > 0
(vf-vd).positive()
print('pi:', PI.text(25))
print('v_F:', vf.text())
print('v_D:', vd.text())
print('k:', I(k).text())

prices_old = tuple(map(Q, ('1.89284', '1.89284', '1.873010',
                           '1.832564', '1.832552', '1.88615')))
prices_final = tuple(map(Q, ('1.89035', '1.89', '1.873010',
                             '1.832564', '1.832552', '1.8824')))
assert all(new <= old for new, old in zip(prices_final, prices_old))
rows = (('4.06', 420, 27, 74088000),
        ('4.10', 590, 32, 205379000),
        ('4.20', 1950, 58, 7414875000),
        ('4.25', 5400, 97, 157464000000),
        ('4.30', 43000, 274, 79507000000000))


def check_prices(name, prices, coefficient_bounds):
    B, p = max(prices), prices[-1]
    beta = p-p*p/S
    beta.positive()
    (B-beta).positive()
    (S/12-B).positive()
    (S/2-p).positive()
    print(name, 'beta:', beta.text(22))
    for degree, price in enumerate(prices[:-1], 6):
        gap = (1-2*p/S)*(price-p) + p*p/S*(Q(1, 12-degree)-1)
        gap.negative()
        print(name, f'tangent gap j={degree}:', gap.text())
    derivative = B*B-beta**2-(3*r*beta/14)**2
    derivative.positive()
    print(name, 'derivative squared margin ell=7:', derivative.text())

    def cost(ell):
        return 13*(vf-vd)+2*B*(Q(9, 35)*ell-k)
    (cost(7)-vf).positive()
    print(name, 'C_7-v_F:', (cost(7)-vf).text())
    error = Q(3, 2)*r*(B*B-beta**2).sqrt()
    for coefficient, n0, ell, expected_N in rows:
        assert n0**3 == expected_N
        a = Q(coefficient)
        H = beta+error/ell
        volume_gap = vf-cost(ell)*a/n0
        volume_gap.positive()
        margin = 36*PI*volume_gap**2-(2*a*H)**3
        margin.positive()
        print(name, f'a={coefficient} N>={expected_N} ell={ell}',
              'volume_gap='+volume_gap.text(), 'strict_margin='+margin.text())
    lower, upper = map(Q, coefficient_bounds)
    (144*PI-(lower*beta)**3).positive()
    ((upper*beta)**3-144*PI).positive()
    print(name, 'asymptotic coefficient strictly between', *coefficient_bounds)
    return beta


beta_old = check_prices('old', prices_old,
                       ('4.32781863017691916350', '4.32781863017691916351'))
beta_final = check_prices('final', prices_final,
                         ('4.33589416736099626460', '4.33589416736099626461'))

# Worst corner of the whole [B_final,B_old] x [p_final,p_old] rectangle.
# It guarantees monotonicity in p throughout, not just at the endpoints.
mixed = max(prices_final)**2-beta_old**2-(3*r*beta_old/14)**2
mixed.positive()
print('entire price rectangle derivative squared margin:', mixed.text())

# The exact projection integral is not an empirical constant.
projection_integral = 2*(Q(1, 4)-Q(9, 16)/3+Q(3, 8)/5-Q(1, 16)/7)
assert projection_integral == Q(9, 35)
print('projection integral exactly', projection_integral)

# Structural tests of the interval engine, including a sign-changing case.
assert (I(-2, 3)**2).lo == 0 and (I(-2, 3)**2).hi == 9
assert (I(-2, 3)*I(-5, -4)).lo == -15
assert (I(-2, 3)*I(-5, -4)).hi == 10
assert I(2).sqrt().lo**2 <= 2 <= I(2).sqrt().hi**2
print('PASS: all numerical gates, both price vectors, all five threshold rows')
