"""Outward-rational gates for the exact split-wheel coefficient at every size."""

from fractions import Fraction as Q
from itertools import product
from pathlib import Path
import sys


if not __debug__:
    raise RuntimeError("Exact gates require enabled assertions")

parent = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(parent / "paper_b_uniform_40306_20261202"))
import verify_40306 as old
from verify_40306 import AREA_PER_PRICE, CAP_R, Iv, L0, PI, R0, TMIN, T_ANG
from verify_40306 import acos, acos_any, atan_bounds, disk_area, lens, phi_upper, sqrt_bounds


SIX_PRICE = Q("1.9026")
COMMON_PRICE = Q("1.9026161")
COEFFICIENT_LO = Q("4.034777783447775947286097")
COEFFICIENT_HI = Q("4.034777783447775947286098")
SWITCH = Q("38.12")
HIGH_DISTORTION = Q(71, 200)
PRICES = (SIX_PRICE, COMMON_PRICE) + old.PRICES[2:]


def gate(label, price):
    price = Iv.of(price)
    assert price.lt(SIX_PRICE), (label, price.dec(12))
    print(f"{label}: price <= {price.dec(12)[1]} < {SIX_PRICE}", flush=True)


def eight_short_checks():
    gate(
        "Eight short edges, one distortion at most 1/8",
        old.intermediate_price(old.intermediate_free(((8, Q(1, 2)), (2, Q(1, 3)))))
        - old.credit(Q(1, 8)),
    )
    gate(
        "Eight short edges, one distortion at least 1/8",
        old.intermediate_price(old.intermediate_free(((7, Q(1, 2)), (1, Q(3, 8)), (2, Q(1, 3))))),
    )

    # The relaxed graph cut is used only for the undistorted eight-edge branch.
    q = Q(6, 25)
    c = Q(63, 80)
    assert c*c > Q(1, 2) and q < 2*c*c-1 < Q(1, 3)
    max_triangle_angle = acos_any((q - Q(1, 4)) / Q(3, 4))
    assert (3*max_triangle_angle + acos(Q(1, 4))).lt(2*PI)
    for x, y, z in product((q, Q(1, 2)), repeat=3):
        determinant = 1 + 2*x*y*z - x*x - y*y - z*z
        assert determinant >= Q(1, 2)
    t = acos(q)
    quad_small = 2*PI - (4*PI*PI - 16*t*t).sqrt()
    assert quad_small.lt(PI) and quad_small.lt(6*TMIN)

    delta = acos(c / Iv.of(3*(1-c*c)).sqrt())
    beta = acos_any((Q(1, 2)-c*c)/(1-c*c))
    assert (2*delta-T_ANG).gt(0)
    triple = 2*PI - 3*beta - 3*c*(2*delta-T_ANG)
    assert triple.gt(0)
    free = 4*PI - 12*PI*(1-c) + 8*lens(c, Q(1, 2)) + 2*lens(c, Q(1, 3)) - triple
    c_alpha = Q(1)/R0
    sine_alpha = Iv.of(1-c_alpha*c_alpha).sqrt()
    sine_s = Iv.of(1-c*c).sqrt()
    cosine_diff = c_alpha*c + sine_alpha*sine_s
    sine_diff = sine_alpha*c - c_alpha*sine_s
    u = 1 - Iv.of(free.upper())/(2*PI)
    assert (acos(u)-(old.ALP-acos(c))).gt(0)
    price = 2*PI*(1 - u*cosine_diff - (1-u*u).sqrt()*sine_diff) / AREA_PER_PRICE
    gate("Eight short edges, no distortion", price)


def disk(distortion):
    """A rational lower bound on one disk at squared distance 1+2w."""
    return disk_area(1+2*distortion).lower()


def three_slot_credit():
    breakpoint = Q(31, 450)
    small = Q(3, 50)
    assert 1 + 2*breakpoint == Q(256, 225) and small < breakpoint
    smallest_credit = old.credit(Q(1, 6))
    low_slot = disk(breakpoint)/15
    bounds = (
        3*disk(HIGH_DISTORTION/3)/12,  # all three in the four-common-contact branch
        2*low_slot + smallest_credit,
        disk(small)/15 + 2*smallest_credit,
        low_slot + 2*disk((HIGH_DISTORTION-small)/2)/12,
    )
    return min(bounds)


def nine_short_checks():
    def chord_price(distortion):
        return phi_upper(4*PI - 6*CAP_R + (9 - 6*distortion)*L0) / AREA_PER_PRICE

    gate("Every nine-edge star at distortion at least 71/200", chord_price(HIGH_DISTORTION))
    gate("Open wheel from 7/20 to 71/200", chord_price(Q(7, 20)) - old.credit(Q(1, 6)))
    # The open wheel below 7/20 is bounded by 1.895483655 in the parent proof.

    cutoff = Q(6, 25)
    large_two = old.intermediate_free(((7, Q(1, 2)), (2, Q(2, 3)-cutoff), (1, Q(1, 3))))
    gate("Two distortions totaling at least 6/25", old.intermediate_price(large_two) - 2*old.credit(Q(1, 6)))
    two_credit = 2*disk(cutoff/2)/15
    three_credit = three_slot_credit()

    c = Q(1) / R0
    hex_base = c*(4*PI-4*TMIN) - 4*PI*(1-c) + 3*lens(c, Q(1, 2))
    worst_hex = (hex_base + 3*lens(c, Q(1, 243))) / AREA_PER_PRICE
    gate("Either hexagon at two distortions totaling less than 6/25", worst_hex-two_credit)
    gate("Either hexagon at three or more distortions", worst_hex-three_credit)

    gate("Quadrilateral/pentagon with two distortions totaling less than 6/25",
         old.bound_quad_pentagon(48) - two_credit)
    gate("Quadrilateral/pentagon with three or more distortions",
         old.bound_quad_pentagon(71) - three_credit)


def finite_transfer():
    rt2 = sqrt_bounds(Q(2), Q(2))
    rt5 = sqrt_bounds(Q(5), Q(5))
    vf_hi = 4*rt2[1]
    vd_lo = sqrt_bounds(13000-5800*rt5[1], 13000-5800*rt5[0])[0]
    zeta = vd_lo/vf_hi
    t = Q("1.259")
    length_square = 4*t*t
    k = (R0**3-t**3)/(3*R0**2)
    a5 = atan_bounds(Q(1, 5))
    a239 = atan_bounds(Q(1, 239))
    pi_lo, pi_hi = 16*a5[0]-4*a239[1], 16*a5[1]-4*a239[0]
    assert COEFFICIENT_LO**3*COMMON_PRICE**3 < 144*pi_lo
    assert 144*pi_hi < COEFFICIENT_HI**3*COMMON_PRICE**3

    assert 15-6*rt5[0] < t*t and 3*length_square/8 < R0*R0
    assert all(m-m*m/(4*R0*R0) > length_square/3 for m in (Q(4), length_square))
    assert zeta-Q(13)*(1-zeta)*COEFFICIENT_HI/Q(3, 2) > 0
    for degree, price in enumerate(PRICES, start=6):
        assert price <= COMMON_PRICE
        # For the exact coefficient, theta(b)^2 = (b / COMMON_PRICE)^3.
        theta = Q(1) if price == COMMON_PRICE else sqrt_bounds(Q(0), (price/COMMON_PRICE)**3)[1]
        mu_lower = 2*k*price/vf_hi
        lam_upper = (1-zeta)*Q(degree+2, 12-degree)
        slope_upper = max(COEFFICIENT_LO*(lam_upper-mu_lower), COEFFICIENT_HI*(lam_upper-mu_lower))
        margin_floor = zeta - theta + COEFFICIENT_LO*mu_lower/SWITCH
        margin_retained = 1-theta-slope_upper/SWITCH
        assert min(margin_floor, margin_retained) > 0, (degree, margin_floor, margin_retained)
        assert 1-theta >= 0
        assert (1-theta == 0) == (degree == 7)
        print(f"Degree {degree}: two finite margins >= "
              f"{Iv.of(margin_floor).dec(12)[0]}, {Iv.of(margin_retained).dec(12)[0]}; "
              f"infinite endpoint {'equals one' if degree == 7 else 'below one'}", flush=True)

    assert COEFFICIENT_LO**3*13**2 > 22**3
    assert COEFFICIENT_HI**3 < Q(135, 2)
    assert all(Q(n*(13-n), 2)**3 > COEFFICIENT_HI**3*n*n for n in range(1, 5))
    assert all(5*m-Q(3*m*m, 8)>9 for m in range(7,12))
    assert 12*56 > 2*220 and 6*12-47-12 >= 10
    print(f"PASS: exact uniform coefficient lies in ({COEFFICIENT_LO}, {COEFFICIENT_HI})")


def main():
    eight_short_checks()
    nine_short_checks()
    finite_transfer()


if __name__ == "__main__":
    main()
