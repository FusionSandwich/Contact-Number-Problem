"""Exact outward gates for the paid six-star and the uniform Paper B transfer."""

from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from pathlib import Path
import sys


if not __debug__:
    raise RuntimeError("Exact gates require enabled assertions")

previous = Path(__file__).resolve().parent.parent / "paper_b_above_four_all_cardinality_20261123"
sys.path.insert(0, str(previous))
from verify_exposure import lens, panel_width_lower
from verify_transfer import atan_bounds, sqrt_bounds
from pb_geometry import A_ISO, ALP, CAP_R, GAM, L0, PI, R0, R_CAP, TMIN, T_ANG, disk_area, phi_upper
from pb_interval import Iv, acos, acos_any


SIX_PRICE = Q("1.904585")
COEFFICIENT = Q("4.0306")
SWITCH = Q("31.28")
PRICES = (SIX_PRICE,) + tuple(map(Q, ("1.9026161", "1.873010", "1.832564", "1.832552", "1.893539")))
INTERMEDIATE_COS = Q("0.7906")
HIGH_DISTORTION = Q(7, 20)
AREA_PER_PRICE = 6 / R0**2


def gate(label, price):
    price = Iv.of(price)
    assert price.lt(SIX_PRICE), (label, price.dec(12))
    print(f"{label}: price <= {price.dec(12)[1]} < {SIX_PRICE}", flush=True)


def credit(max_distortion):
    # Both endpoint disks are paid at 1/k and the price is per six missing
    # contacts. Split at rho=16/15, using k<=4 on the high branch and k<=5 below.
    low_branch = disk_area(Q(256, 225)).lower() / 15
    high_branch = disk_area(1 + 2 * max_distortion).lower() / 12
    return min(low_branch, high_branch)


def intermediate_free(edges):
    c = INTERMEDIATE_COS
    return 4 * PI - 12 * PI * (1 - c) + sum(count * lens(c, dot) for count, dot in edges)


def intermediate_price(free):
    c = Iv.of(INTERMEDIATE_COS)
    ac = Iv.of(1 / R0)
    sr, sa = (1 - c*c).sqrt(), (1 - ac*ac).sqrt()
    cd, sd = ac*c + sa*sr, sa*c - ac*sr
    upper = free.upper()
    assert 0 < upper < (4 * PI).lower()
    u = 1 - Iv.of(upper) / (2 * PI)
    assert (acos_any(u) - (ALP - acos(c))).gt(0)
    return 2 * PI * (1 - u*cd - (1 - u*u).sqrt()*sd) / AREA_PER_PRICE


def intermediate_checks():
    c = Iv.of(INTERMEDIATE_COS)
    assert (c*c).gt(Q(5, 8))
    assert (2*c*c - 1).gt(Q(1, 4)) and (2*c*c - 1).lt(Q(1, 3))
    t = acos(Q(1, 4))
    quad = 2 * PI - (4 * PI * PI - 16 * t * t).sqrt()
    assert (6 * TMIN).gt(quad) and quad.lt(PI)

    gate("At most seven short edges", intermediate_price(intermediate_free(((7, Q(1, 2)), (3, Q(1, 3))))))
    eight_free = intermediate_free(((8, Q(1, 2)), (2, Q(1, 3))))
    gate("Eight short edges, any distortion", intermediate_price(eight_free) - credit(Q(1, 6)))
    assert (acos(c) - R_CAP).gt(0)
    triple_cap = 2 * PI * (1 - c * GAM - (1 - c*c).sqrt() * Iv.of(Q(1, 3)).sqrt())
    assert triple_cap.gt(0)
    gate("Eight short edges, no distortion", intermediate_price(eight_free - triple_cap))

    gate(
        "Nine short edges, two distortions totaling at least 1/4",
        intermediate_price(intermediate_free(((7, Q(1, 2)), (2, Q(5, 12)), (1, Q(1, 3))))),
    )


def other_hexagon_checks():
    c = Q(1) / R0
    wheel_angle = acos(Q(1, 9))
    angle_equilateral = T_ANG
    assert (2 * PI - (2 * wheel_angle + angle_equilateral)).gt(PI / 2)
    # cos(2H+theta), H=acos(1/9), theta=acos(1/3).
    cos_2h_plus_theta = -Q(79, 243) - 2 * Iv.of(640).sqrt() / 243
    smaller_skip = Q(1, 4) + Q(3, 4) * cos_2h_plus_theta
    assert smaller_skip.lt(-Q(149, 1000))
    p_skip = Q(1, 243)
    base = c*(4*PI-4*TMIN) - 4*PI*(1-c) + 3*lens(c, Q(1, 2))
    ordinary = lens(c, p_skip)
    improved = lens(c, -Q(149, 1000))
    for name, skips, other in (("central triangle", 3, Iv.of(0)), ("triangle path", 2, lens(c, Q(0)))):
        gate(f"Hexagon {name}, zero or one distortion", (base + skips*improved + other) / AREA_PER_PRICE)
        gate(f"Hexagon {name}, at least two distortions", (base + skips*ordinary + other) / AREA_PER_PRICE - 2*credit(Q(1, 6)))


def bound_quad_pentagon(intervals):
    c = Q(1) / R0
    pentagon = c*(4*PI - 3*TMIN - 2*A_ISO) - 3*PI*(1-c) + Q(5, 2)*lens(c, Q(1, 2)) + 2*lens(c, -Q(3, 20))
    upper = Q(0)
    for i in range(intervals):
        low, high = Q(i, 200), Q(i+1, 200)
        perimeter = 4 * acos(Q(1, 2) - high/4)
        quad = 2 * PI - (4*PI*PI - perimeter*perimeter).sqrt()
        quad_free = GAM*quad - 2*PI*(1-GAM) + (2-3*low)*L0
        price = (pentagon - Q(3, 25)*low + phi_upper(quad_free)) / AREA_PER_PRICE
        upper = max(upper, price.upper())
    return upper


def quad_pentagon_checks():
    theta = T_ANG
    high = acos(Q(1, 9))
    exact_bridge = acos(Iv.of(Q(1, 6)).sqrt())
    short_bridge = acos(Iv.of(Q(1, 24)).sqrt())
    assert (2 * PI - 3*theta - exact_bridge - short_bridge).gt(0)
    assert (2 * PI - 2*theta - high - 2*exact_bridge).gt(0)
    gate("Quadrilateral/pentagon, two distortions below 1/4",
         bound_quad_pentagon(50) - credit(Q(1, 8)) - credit(Q(1, 6)))
    gate("Quadrilateral/pentagon, at least three distortions below 7/20",
         bound_quad_pentagon(70) - credit(Q(7, 60)) - 2*credit(Q(1, 6)))


def azimuth(h, k, dot):
    return acos((dot - h*k) / Iv.of((1-h*h)*(1-k*k)).sqrt())


def gap_vertices(lows, highs, total):
    for free in range(5):
        fixed = tuple(i for i in range(5) if i != free)
        for choices in product((0, 1), repeat=4):
            gaps = [Q(0)] * 5
            for i, choice in zip(fixed, choices, strict=True):
                gaps[i] = highs[i] if choice else lows[i]
            gaps[free] = total - sum(gaps)
            if lows[free] <= gaps[free] <= highs[free]:
                yield gaps


def open_wheel_check():
    # Entire rim height range in three bands. At each level the projected
    # longitude widths use the smaller endpoint in each height band and
    # each vertical panel. Use integer rounding outward inside the integral.
    bands = (Q(1, 3), Q(7, 18), Q(4, 9), Q(1, 2))
    panels = 768
    angle_scale = 10**12
    dz = (1 + 1/R0) / panels
    endpoint_width = [
        [int(panel_width_lower(-1 + i*dz, h) * angle_scale) for i in range(panels+1)]
        for h in bands
    ]
    width = [tuple(min(a[i], a[i+1], b[i], b[i+1]) for i in range(panels))
             for a, b in zip(endpoint_width, endpoint_width[1:])]
    pair_width = {
        (u, v): tuple(a+b for a, b in zip(width[u], width[v], strict=True))
        for u in range(3) for v in range(u, 3)
    }
    turn = 2 * PI

    @lru_cache(maxsize=None)
    def measure(u, v, gap):
        return sum(max(0, gap-w) for w in pair_width[u, v])

    @lru_cache(maxsize=None)
    def angle(h, k, p):
        return azimuth(h, k, p)

    peak = 0
    feasible_boxes = 0
    for box in product(range(3), repeat=5):
        h_low = [bands[i] for i in box]
        h_high = [bands[i+1] for i in box]
        min_spoke_distortion = sum(Q(1, 2) - h for h in h_high)
        if min_spoke_distortion > HIGH_DISTORTION:
            continue
        max_rim_distortion = min(Q(1, 6), HIGH_DISTORTION - min_spoke_distortion)
        lows = [angle(h_low[i], h_low[i+1], Q(1, 2)).lower() for i in range(4)]
        highs = [angle(h_high[i], h_high[i+1], Q(1, 2) - max_rim_distortion).upper() for i in range(4)]
        highs.append(turn.upper() - sum(lows))
        lows.append(angle(h_low[4], h_low[0], Q(1, 3)).lower())
        if any(lo > hi for lo, hi in zip(lows, highs, strict=True)):
            continue
        total = min(turn.upper(), sum(highs))
        if sum(lows) > total or total < turn.lower():
            continue
        feasible_boxes += 1
        vertex_count = 0
        for gaps in gap_vertices(lows, highs, total):
            vertex_count += 1
            gaps_up = [-((-g*angle_scale)//1) for g in gaps]
            paid = sum(measure(*sorted((box[i], box[(i+1)%5])), g) for i, g in enumerate(gaps_up))
            peak = max(peak, paid)
        assert vertex_count > 0
    assert feasible_boxes == 192
    gate("Nine-edge open wheel below 7/20 distortion", Q(peak, angle_scale)*dz / AREA_PER_PRICE)


def other_cases():
    upper = phi_upper(4*PI - 6*CAP_R + (9 - 6*HIGH_DISTORTION)*L0) / AREA_PER_PRICE
    gate("Every nine-edge star at distortion at least 7/20", upper)


def finite_transfer():
    t = Q("1.259")
    length_square = 4*t*t
    rt2 = sqrt_bounds(Q(2), Q(2))
    rt5 = sqrt_bounds(Q(5), Q(5))
    vf_hi = 4*rt2[1]
    vd_lo = sqrt_bounds(13000-5800*rt5[1], 13000-5800*rt5[0])[0]
    zeta = vd_lo / vf_hi
    k = (R0**3 - t**3) / (3*R0**2)
    pi_lo = 16*atan_bounds(Q(1, 5))[0] - 4*atan_bounds(Q(1, 239))[1]

    assert 15-6*rt5[0] < t*t and 3*length_square/8 < R0*R0
    assert all(m-m*m/(4*R0*R0) > length_square/3 for m in (Q(4), length_square))
    assert zeta-Q(13)*(1-zeta)*COEFFICIENT/Q(3, 2) > 0
    for degree, price in enumerate(PRICES, start=6):
        theta = sqrt_bounds(Q(0), (COEFFICIENT*price)**3/(144*pi_lo))[1]
        mu = 2*k*price/vf_hi
        lam = (1-zeta)*Q(degree+2, 12-degree)
        margins = (
            zeta - theta + COEFFICIENT*mu/SWITCH,
            1 - theta - COEFFICIENT*(lam-mu)/SWITCH,
            1 - theta,
        )
        margin = min(margins)
        assert margin > 0, (degree, margins)
        print(f"Degree {degree} transfer PASS; margin >= {Iv.of(margin).dec(12)[0]}", flush=True)

    assert COEFFICIENT**3 * 13**2 > 22**3
    assert COEFFICIENT**3 < Q(135, 2)
    assert all(Q(n*(13-n), 2)**3 > COEFFICIENT**3*n*n for n in range(1, 5))
    assert all(5*m-Q(3*m*m, 8) > 9 for m in range(7, 12))
    assert 12*56 > 2*220 and 6*12-47-12 >= 10
    print(f"PASS: D > {COEFFICIENT} N^(2/3) at every cardinality, given the stated geometry")


def main():
    intermediate_checks()
    other_hexagon_checks()
    quad_pentagon_checks()
    other_cases()
    open_wheel_check()
    finite_transfer()


if __name__ == "__main__":
    main()
