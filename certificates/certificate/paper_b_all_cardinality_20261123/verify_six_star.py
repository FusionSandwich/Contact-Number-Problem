"""Outward numerical gates for the six-star reductions in PROOF.md."""

from fractions import Fraction as Q
from pathlib import Path
import sys


if not __debug__:
    raise RuntimeError('The inherited interval library requires enabled assertions')

code = (Path(__file__).resolve().parent.parent /
        'paper_b_split_wheel_candidate_20261116/verification/code')
sys.path.insert(0, str(code))
from pb_geometry import CAP_R, L0, PI, R0, phi_upper
from pb_interval import Iv, acos, imax


B = Q('1.9048')


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def wheel_price():
    low = acos(Q(7, 16))
    high = acos(Q(1, 9))
    middle = 2 * PI - 2 * (low + high)
    require((middle - low).gt(0) and (high - middle).gt(0), 'Wheel gap budget failed')
    gaps = (low, low, middle, high, high)
    horizontal = Iv.of(Q(3, 4)).sqrt()
    half_gap_cos = Iv.of(Q(5, 9)).sqrt()
    equator = horizontal * half_gap_cos
    alpha_edge = Iv.of(1/(3*R0)) + Iv.of(1-1/R0**2).sqrt() * equator
    require(equator.gt(1/R0) and alpha_edge.gt(1/R0), 'Northern hemisphere is not covered')

    total = Iv(0)
    panels = 1024
    for i in range(1, panels + 1):
        u = Q(i, panels)
        width_lower = Q(0)
        if u < 1:
            cosine = (Q(1, 1)/R0+u/2) / (horizontal * Iv.of(1-u*u).sqrt())
            cosine_upper = cosine.upper()
            if cosine_upper < 1:
                width_lower = acos(cosine_upper).lower()
        total += sum(imax(0, gap - 2*width_lower) for gap in gaps)
    return total * R0**2 / (6 * panels)


def main():
    # Convexity in short-edge dot product bounds each lens by its endpoint chord.
    for e, floor in ((6, Q(0)), (7, Q('0.011')), (8, Q('0.18')), (9, Q('0.35'))):
        price = R0**2 * phi_upper(4*PI - 6*CAP_R + (e - 6*floor)*L0) / 6
        require(price.lt(B), f'Short-edge case failed: e={e}, W>={floor}, price={price.dec()}')
        print(f'At most {e} short edges with W >= {floor}: price <= {price.dec(12)[1]}')
    wheel = wheel_price()
    require(wheel.lt(Q('1.898')), f'Ten-edge wheel price gate failed: {wheel.dec()}')
    print(f'Ten-edge wheel: price <= {wheel.dec(12)[1]} < 1.898')


if __name__ == '__main__':
    main()
