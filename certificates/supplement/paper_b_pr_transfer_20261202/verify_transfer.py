"""Replay the local upgrades and all-size transfer for Paper B."""

from fractions import Fraction as Q
import json
from pathlib import Path
import sys


if not __debug__:
    raise RuntimeError("Exact gates require enabled assertions")

HERE = Path(__file__).resolve().parent
PRIOR = HERE.parent / "paper_b_cross_dimensional_improvement_20261202"
sys.path.insert(0, str(PRIOR))
import verify_improvement as prior
from pb_geometry import H_PAY


SIX = prior.SIX
Iv, PI, R0, L0 = prior.Iv, prior.PI, prior.R0, prior.L0
lens, disk = prior.lens, prior.baseline.disk
panel = prior.intervals_between
BUDGET = Q("1.89812")
PRICES = (BUDGET, Q("1.89788"), *prior.PRICES[2:5], Q("1.888"))
Z = prior.BREAKPOINT
MAX_W = prior.MAX_SHORT_DISTORTION
TWO_CUTOFF = Q("0.207")
NEAR_DOT = Q(23, 72)
COEFF_LO = "4.04433501080545593877"
COEFF_HI = "4.04433501080545593878"


def eight_pair_checks():
    prices = []
    for lo, hi, divisor in ((Q(0), Z, 15), (Z, MAX_W, 12)):
        for left, right in panel(lo, hi):
            free = SIX.intermediate_free(((7, Q(1, 2)), (1, Q(1, 2) - left), (2, Q(1, 3))))
            price = SIX.intermediate_price(free) - disk(right) / divisor
            prices.append(price.upper())
    prior.show_price("Six contacts, eight short pairs, distorted", max(prices), BUDGET)

    c = Q(63, 80)
    delta = prior.acos(c / Iv.of(3 * (1 - c**2)).sqrt())
    beta = prior.acos_any((Q(1, 2) - c**2) / (1 - c**2))
    triple = 2 * PI - 3 * beta - 3 * c * (2 * delta - prior.T_ANG)
    assert triple.gt(0) and 2 * c**2 - 1 < NEAR_DOT < Q(1, 3)
    free = 4 * PI - 12 * PI * (1 - c) + 8 * lens(c, Q(1, 2)) - triple
    one_credit = disk(Q(1, 2) - NEAR_DOT) / 12
    for count in range(3):
        bound = free + count * lens(c, Q(1, 3)) + (2 - count) * lens(c, NEAR_DOT)
        price = prior.price_from_free_area(c, bound, 6) - count * one_credit
        prior.show_price(f"Six contacts, eight exact pairs, eligible count capped at {count}",
                         price, BUDGET)


def two_distortion_credit():
    mixed = [
        disk(right) / 15 + disk(min(MAX_W, TWO_CUTOFF - left)) / 12
        for left, right in panel(Q(0), Z)
    ]
    return min(2 * disk(Z) / 15, 2 * disk(TWO_CUTOFF / 2) / 12, *mixed)


def large_two_distortion_price():
    assert MAX_W < TWO_CUTOFF and 2 * Z < TWO_CUTOFF
    mixed_credit = disk(Z) / 15 + disk(MAX_W) / 12
    prices = []
    for left, right in panel(TWO_CUTOFF, 2 * MAX_W):
        free = SIX.intermediate_free((
            (7, Q(1, 2)), (1, Q(1, 2) - left / 2), (1, Q(2, 3) - left), (1, Q(1, 3))
        ))
        credit = 2 * disk(right / 2) / 12
        if left <= Z + MAX_W:
            credit = min(credit, mixed_credit)
        prices.append((SIX.intermediate_price(free) - credit).upper())
    return max(prices)


def quad_pentagon_price(cutoff):
    c = Q(1) / R0
    pentagon = (c * (4 * PI - 3 * SIX.TMIN - 2 * SIX.A_ISO) - 3 * PI * (1 - c)
                + Q(5, 2) * lens(c, Q(1, 2)) + 2 * lens(c, -Q(3, 20)))
    assert c > Q(5, 8)
    prices = []
    for left, right in panel(Q(0), cutoff):
        perimeter = 4 * prior.acos(Q(1, 2) - right / 4)
        quad = 2 * PI - (4 * PI * PI - perimeter * perimeter).sqrt()
        quad_free = SIX.GAM * quad - 2 * PI * (1 - SIX.GAM) + (2 - 3 * left) * L0
        price = (pentagon - Q(5, 32) * left + SIX.phi_upper(quad_free)) / SIX.AREA_PER_PRICE
        prices.append(price.upper())
    return max(prices)


def nine_pair_checks():
    cutoff = prior.HIGH_DISTORTION
    assert 2 * MAX_W < cutoff
    chord = SIX.phi_upper(4 * PI - 6 * prior.CAP_R + (9 - 6 * cutoff) * L0)
    prior.show_price("Six contacts, nine short pairs with large total distortion",
                     chord / SIX.AREA_PER_PRICE - 3 * SIX.credit(MAX_W), BUDGET)
    prior.show_price("Six contacts, two distortions totaling at least .207",
                     large_two_distortion_price(), BUDGET)
    c = Q(1) / R0
    free_hexagon = c * (4 * PI - 4 * SIX.TMIN) - 4 * PI * (1 - c) + 3 * lens(c, Q(1, 2))
    hexagon = (free_hexagon + 3 * lens(c, Q(1, 243))) / SIX.AREA_PER_PRICE
    for label, limit, credit in (
        ("two", TWO_CUTOFF, two_distortion_credit()),
        ("at least three", cutoff, prior.three_slot_credit()),
    ):
        prior.show_price(f"Six contacts, no-hub hexagon, {label} distortions",
                         hexagon - credit, BUDGET)
        prior.show_price(f"Six contacts, quadrilateral and pentagon, {label} distortions",
                         quad_pentagon_price(limit) - credit, BUDGET)
    assert max(map(Q, ("1.856698454", "1.898", "1.895483655", "1.813"))) < BUDGET


def seven_contact_checks():
    c = Q(811, 1000)
    assert 0 < 2 * c**2 - 1 < NEAR_DOT and c > 1 / R0
    free = 4 * PI - 14 * PI * (1 - c) + 11 * lens(c, Q(1, 2)) + lens(c, Q(11, 27))
    old_credit = Q("0.0443915125")
    extra_credit = disk(Q(1, 2) - NEAR_DOT) / 2
    for count in range(5):
        bound = free + count * lens(c, Q(1, 3)) + (4 - count) * lens(c, NEAR_DOT)
        price = prior.price_from_free_area(c, bound, 5) - (old_credit + count * extra_credit) / 5
        prior.show_price(f"Seven contacts, marked wheel with {count} eligible extra pairs",
                         price, PRICES[1])
    assert max(Q("1.897876681318"), Q("1.885154452")) < PRICES[1]


def eleven_contact_checks():
    root = prior.certificates / "paper_b_split_wheel_candidate_20261116/verification/certificates"
    face_rows = json.loads((root / "face_duals_20261115.json").read_text())
    inherited = []
    split_row_count = 0
    for row in face_rows["rows"]:
        if row["degree"] != 11:
            continue
        if row["shape"] == [4, 6]:
            split_row_count += 1
            curve_cases = [case for case in row["cases"] if not case["empty"]
                           and case["pieces"][0][2] == "curve"]
            assert len(curve_cases) == 1 and Q(curve_cases[0]["pieces"][0][0]) == Q(8, 5)
            inherited += [Q(case["bill"]) * R0**2 for case in curve_cases]
        else:
            inherited += [Q(case["bill"]) * R0**2 for case in row["cases"] if not case["empty"]]
    assert split_row_count == 1
    global_cases = [Q(row["physical_area_upper"]) for row in face_rows["global_and_wheel_rows"]
                    if row["name"].endswith("_11")]
    assert len(global_cases) == 1
    prior.show_price("Eleven contacts, inherited alternatives", max(inherited + global_cases), PRICES[5])

    assert 2 * (Q(7, 10) + Q(1, 6)) / Q(27, 4) > Q(1, 4)
    dot = Q(29, 60)
    assert (1 + 3 * Iv.of(5).sqrt()).lt(16 * dot)
    extra_area = (Q(1, 2) - dot) / 4
    assert extra_area == Q(1, 240)
    half_loss = (L0 - lens(SIX.GAM, dot)) / 2
    assert half_loss.gt(0)
    budget = 4 * PI - 12 * SIX.TMIN - H_PAY
    quad_floor = 2 * SIX.A_ISO
    edge = Q(8, 5)

    def free(m, area):
        return SIX.GAM * area - (m - 2) * PI * (1 - SIX.GAM) + Q(m, 2) * L0

    for label, area_budget, lower_quad, hexagon_loss in (
        ("triangle", budget - extra_area, quad_floor, 0),
        ("quadrilateral", budget, quad_floor + extra_area, 0),
        ("hexagon", budget, quad_floor, half_loss),
    ):
        assert lower_quad.lt(edge)
        prices = []
        for area4 in (lower_quad, Iv.of(edge)):
            free4 = free(4, area4)
            free6 = free(6, area_budget - area4) - hexagon_loss
            assert free4.lt(4 * PI) and free6.lt(4 * PI)
            price = R0**2 * (SIX.phi_upper(free4) + SIX.phi_upper(free6))
            prices.append(price.upper())
        prior.show_price(f"Eleven contacts, opposite the distorted rim is a {label}",
                         max(prices), PRICES[5])


def transfer_checks():
    lo, hi = Q(COEFF_LO), Q(COEFF_HI)
    a = Iv(Iv.of(lo).lo, Iv.of(hi).hi)
    assert (144 * PI - (lo * BUDGET)**3).gt(0)
    assert ((hi * BUDGET)**3 - 144 * PI).gt(0)
    v_f = 4 * Iv.of(2).sqrt()
    zeta = (13000 - 5800 * Iv.of(5).sqrt()).sqrt() / v_f
    k = (R0**3 - Q("1.259")**3) / (3 * R0**2)
    for retained in (False, True):
        margins = []
        for degree, price in enumerate(PRICES, start=6):
            assert 0 < price <= BUDGET
            theta = Iv.of((price / BUDGET)**3).sqrt()
            mu = 2 * k * price / v_f
            lam = (1 - zeta) * Q(degree + 2, 12 - degree)
            margin = (1 - theta + a * (mu - lam) / 37 if retained
                      else zeta - theta + a * mu / 37)
            assert margin.gt(0), (degree, retained, margin.dec(12))
            margins.append(margin.lower())
        floor = "retained" if retained else "universal"
        print(f"Transfer n=37, {floor} floor: margin >= {Iv.of(min(margins)).dec(12)[0]}", flush=True)
    assert BUDGET < prior.BUDGET
    assert lo**3 * 13**2 > 22**3 and hi**3 < Q(135, 2)
    assert all(Q(n * (13 - n), 2)**3 > hi**3 * n**2 for n in range(1, 5))
    assert lo > prior.COEFFICIENT_HI
    print(f"PASS: unrestricted all-cardinality coefficient in ({COEFF_LO}, {COEFF_HI})")


if __name__ == "__main__":
    eight_pair_checks()
    nine_pair_checks()
    seven_contact_checks()
    eleven_contact_checks()
    transfer_checks()
