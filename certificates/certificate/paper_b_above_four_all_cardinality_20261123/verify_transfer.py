"""Exact finite transfer from the same-radius Paper B exposure bounds."""

from fractions import Fraction as Q
from math import isqrt


TARGET = Q('4.0001')
PRICES = tuple(map(Q, ('1.919', '1.9026161', '1.873010', '1.832564', '1.832552', '1.893539')))


def sqrt_bounds(lo, hi):
    scale = 10**24
    a, b = lo*scale**2, hi*scale**2
    return Q(isqrt(a.numerator//a.denominator),scale), Q(isqrt(b.numerator//b.denominator)+1,scale)


def atan_bounds(x):
    low = sum((-1)**i*x**(2*i+1)/(2*i+1) for i in range(32))
    return low, low+x**65/65


def main():
    r,t = Q('1.58731'),Q('1.259')
    length_square = 4*t*t
    rt2 = sqrt_bounds(Q(2),Q(2))
    rt5 = sqrt_bounds(Q(5),Q(5))
    vf_lo,vf_hi = 4*rt2[0],4*rt2[1]
    vd_lo,_ = sqrt_bounds(13000-5800*rt5[1],13000-5800*rt5[0])
    zeta = vd_lo/vf_hi
    k = (r**3-t**3)/(3*r*r)
    pi_lo = 16*atan_bounds(Q(1,5))[0]-4*atan_bounds(Q(1,239))[1]

    assert 15-6*rt5[0]<t*t and 3*length_square/8<r*r
    assert all(m-m*m/(4*r*r)>length_square/3 for m in (Q(4),length_square))
    assert zeta-Q(13)*(1-zeta)*TARGET/Q(3,2)>0
    for j,b in enumerate(PRICES,6):
        theta = sqrt_bounds(Q(0),(TARGET*b)**3/(144*pi_lo))[1]
        mu = 2*k*b/vf_hi
        lam = (1-zeta)*Q(j+2,12-j)
        floor_margin = zeta-theta+TARGET*mu/31
        retained_margin = 1-theta-TARGET*(lam-mu)/31
        tail_margin = 1-theta
        assert min(floor_margin,retained_margin,tail_margin)>0, j
        print(f'degree {j} PASS; smallest margin bound approximately {float(min(floor_margin,retained_margin,tail_margin)):.9g}')

    # Pruning endpoints, the small cores and the 12-site K3,3-free check.
    assert TARGET**3*13**2>22**3
    assert TARGET**3<Q(135,2)
    assert all(Q(n*(13-n),2)**3>TARGET**3*n*n for n in range(1,5))
    assert all(5*m-Q(3*m*m,8)>9 for m in range(7,12))
    assert 12*56>2*220 and 6*12-47-12>=10
    print(f'PASS: D > {TARGET} N^(2/3) at all cardinalities, given the checked local bounds')


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Exact checks require enabled assertions')
    main()
