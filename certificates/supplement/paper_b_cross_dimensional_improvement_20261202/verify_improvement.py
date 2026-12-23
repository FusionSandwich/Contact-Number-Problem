"""Exact gates for the Paper B coefficient improvement."""

from fractions import Fraction as Q
from pathlib import Path
import sys


if not __debug__:
    raise RuntimeError("Exact gates require enabled assertions")

HERE = Path(__file__).resolve().parent
DEFAULT_CERTIFICATES = HERE.parent / "paper_b_readability_review_20261202/build/certificate"
certificates = Path(sys.argv[1]).resolve() if len(sys.argv) == 2 else DEFAULT_CERTIFICATES
if len(sys.argv) > 2:
    raise SystemExit("Usage: python -B verify_improvement.py [baseline-certificate-directory]")
sys.path.insert(0, str(certificates / "paper_b_uniform_split_wheel_20261202"))
import verify_uniform as baseline
from verify_uniform import CAP_R, Iv, L0, PI, R0, T_ANG, acos, acos_any, lens


SIX = baseline.old
BUDGET = Q("1.90015")
PRICES = (BUDGET, Q("1.8989"), *SIX.PRICES[2:])
LOWER_DECIMAL = "4.04001429924482384"
UPPER_DECIMAL = "4.04001429924482385"
COEFFICIENT_LO = Q(LOWER_DECIMAL)
COEFFICIENT_HI = Q(UPPER_DECIMAL)
COEFFICIENT = Iv(Iv.of(COEFFICIENT_LO).lo, Iv.of(COEFFICIENT_HI).hi)
BREAKPOINT = Q(31, 450)
MAX_SHORT_DISTORTION = Q(1, 6)
HIGH_DISTORTION = Q(7, 20)
TWO_SLOT_CUTOFF = Q(6, 25)


def show_price(label, value, ceiling):
    value = Iv.of(value)
    assert value.lt(ceiling), (label, value.dec(12), ceiling)
    print(f"{label}: {value.dec(12)[1]} < {ceiling}", flush=True)


def price_from_free_area(cosine, free_area, missing_contacts):
    alpha_cosine = Q(1) / R0
    alpha_sine = Iv.of(1 - alpha_cosine**2).sqrt()
    cap_sine = Iv.of(1 - cosine**2).sqrt()
    cos_difference = alpha_cosine * cosine + alpha_sine * cap_sine
    sin_difference = alpha_sine * cosine - alpha_cosine * cap_sine
    free_upper = free_area.upper()
    assert 0 < free_upper < (4 * PI).lower()
    u = 1 - Iv.of(free_upper) / (2 * PI)
    assert (acos(u) - (SIX.ALP - acos(cosine))).gt(0)
    physical_area = 2 * PI * R0**2 * (
        1 - u * cos_difference - (1 - u * u).sqrt() * sin_difference
    )
    return physical_area / missing_contacts


def eight_pair_checks():
    split = Q(1, 10)
    show_price("Six contacts, eight short pairs, small distortion",
               SIX.intermediate_price(SIX.intermediate_free(((8, Q(1, 2)), (2, Q(1, 3)))))
               - SIX.credit(split), BUDGET)
    show_price("Six contacts, eight short pairs, large distortion",
               SIX.intermediate_price(SIX.intermediate_free(
                   ((7, Q(1, 2)), (1, Q(1, 2) - split), (2, Q(1, 3))))), BUDGET)

    # The baseline admits an exact-contact triangle and at most ten overlaps.
    c = Q(63, 80)
    delta = acos(c / Iv.of(3 * (1 - c**2)).sqrt())
    beta = acos_any((Q(1, 2) - c**2) / (1 - c**2))
    triple = 2 * PI - 3 * beta - 3 * c * (2 * delta - T_ANG)
    assert triple.gt(0)
    free_without_other_lenses = 4 * PI - 12 * PI * (1 - c) + 8 * lens(c, Q(1, 2)) - triple
    near_dot = 1 - Q(49, 72)
    assert 2 * c**2 - 1 < near_dot < Q(1, 3) and Q(4, 3) > Q(256, 225)
    disk_credit = baseline.disk(Q(1, 2) - near_dot) / 12
    for label, dot, credit in (
        ("an eligible pair", Q(1, 3), disk_credit),
        ("no eligible pair", near_dot, Q(0)),
    ):
        price = price_from_free_area(c, free_without_other_lenses + 2 * lens(c, dot), 6)
        show_price(f"Six contacts, eight exact pairs with {label}", price - credit, BUDGET)


def intervals_between(low, stop):
    while low < stop:
        high = min(low + Q(1, 1000), stop)
        yield low, high
        low = high


def two_slot_cases():
    low = baseline.disk(BREAKPOINT) / 15
    high = baseline.disk(MAX_SHORT_DISTORTION) / 12
    return (
        ("both below the breakpoint", 2 * BREAKPOINT, 2 * low),
        ("one below the breakpoint", BREAKPOINT + MAX_SHORT_DISTORTION, low + high),
        ("both above the breakpoint", TWO_SLOT_CUTOFF, 2 * baseline.disk(TWO_SLOT_CUTOFF / 2) / 12),
    )


def three_slot_credit():
    total = HIGH_DISTORTION
    at_break = baseline.disk(BREAKPOINT) / 15
    all_large = 3 * baseline.disk(total / 3) / 12
    two_small = 2 * at_break + SIX.credit(MAX_SHORT_DISTORTION)
    one_small = []
    for low, high in intervals_between(Q(0), BREAKPOINT):
        other_average = min(MAX_SHORT_DISTORTION, (total - low) / 2)
        one_small.append(baseline.disk(high) / 15 + 2 * baseline.disk(other_average) / 12)
    return min(all_large, two_small, *one_small)


def quad_pentagon_price(max_quadrilateral_distortion):
    c = Q(1) / R0
    pentagon = (c * (4 * PI - 3 * SIX.TMIN - 2 * SIX.A_ISO) - 3 * PI * (1 - c)
                + Q(5, 2) * lens(c, Q(1, 2)) + 2 * lens(c, -Q(3, 20)))
    prices = []
    for low, high in intervals_between(Q(0), max_quadrilateral_distortion):
        perimeter = 4 * acos(Q(1, 2) - high / 4)
        quad = 2 * PI - (4 * PI * PI - perimeter * perimeter).sqrt()
        quad_free = SIX.GAM * quad - 2 * PI * (1 - SIX.GAM) + (2 - 3 * low) * L0
        price = (pentagon - Q(3, 25) * low + SIX.phi_upper(quad_free)) / SIX.AREA_PER_PRICE
        prices.append(price.upper())
    return max(prices)


def nine_pair_checks():
    one_credit = SIX.credit(MAX_SHORT_DISTORTION)
    assert 2 * MAX_SHORT_DISTORTION < HIGH_DISTORTION
    chord = SIX.phi_upper(4 * PI - 6 * CAP_R + (9 - 6 * HIGH_DISTORTION) * L0)
    show_price("Six contacts, nine short pairs with large total distortion",
               chord / SIX.AREA_PER_PRICE - 3 * one_credit, BUDGET)

    two_cases = two_slot_cases()
    two = min(credit for _, _, credit in two_cases)
    three = three_slot_credit()
    c = Q(1) / R0
    free_hexagon = c * (4 * PI - 4 * SIX.TMIN) - 4 * PI * (1 - c) + 3 * lens(c, Q(1, 2))
    hexagon = (free_hexagon + 3 * lens(c, Q(1, 243))) / SIX.AREA_PER_PRICE
    for label, credit in (("two", two), ("at least three", three)):
        show_price(f"Six contacts, no-hub hexagon, {label} distortions", hexagon - credit, BUDGET)
    for label, cutoff, credit in two_cases:
        show_price(f"Six contacts, quadrilateral and pentagon, two distortions, {label}",
                   quad_pentagon_price(cutoff) - credit, BUDGET)
    show_price("Six contacts, quadrilateral and pentagon, at least three distortions",
               quad_pentagon_price(HIGH_DISTORTION) - three, BUDGET)

    assert TWO_SLOT_CUTOFF - MAX_SHORT_DISTORTION > BREAKPOINT
    large_two = []
    for low, high in intervals_between(TWO_SLOT_CUTOFF, 2 * MAX_SHORT_DISTORTION):
        free = SIX.intermediate_free(((7, Q(1, 2)), (2, Q(2, 3) - low), (1, Q(1, 3))))
        credit = 2 * baseline.disk(high / 2) / 12
        large_two.append((SIX.intermediate_price(free) - credit).upper())
    show_price("Six contacts, two distortions totaling at least 6/25",
               max(large_two), BUDGET)
    assert max(map(Q, ("1.856698454", "1.898", "1.895483655", "1.813"))) < BUDGET


def seven_contact_checks():
    c = Q(811, 1000)
    assert Q(1, 3) > 2 * c**2 - 1 > 0 and c > 1 / R0
    assert Q(7, 16) < Q(1, 2)
    wheel_free = (4 * PI - 14 * PI * (1 - c) + 11 * lens(c, Q(1, 2))
                  + lens(c, Q(11, 27)) + 4 * lens(c, Q(1, 3)))
    inherited_credit = Q("0.0443915125")
    show_price("Seven contacts, marked wheel",
               price_from_free_area(c, wheel_free, 5) - inherited_credit / 5, PRICES[1])

    c = Q(407, 500)
    assert Q(1, 3) > 2 * c**2 - 1 > 0 and c > 1 / R0
    global_free = 4 * PI - 14 * PI * (1 - c) + 11 * lens(c, Q(1, 2)) + 10 * lens(c, Q(1, 3))
    show_price("Seven contacts, global branch",
               price_from_free_area(c, global_free, 5), PRICES[1])
    assert Q("1.885154452") < PRICES[1]


def transfer_checks():
    a = COEFFICIENT
    assert (144 * PI - (COEFFICIENT_LO * BUDGET)**3).gt(0)
    assert ((COEFFICIENT_HI * BUDGET)**3 - 144 * PI).gt(0)
    v_f = 4 * Iv.of(2).sqrt()
    zeta = (13000 - 5800 * Iv.of(5).sqrt()).sqrt() / v_f
    k = (R0**3 - Q("1.259")**3) / (3 * R0**2)
    left, right, mixed = Q(38), Q(105, 2), Q(11, 20)
    gates = ((left, Q(1)), (left, mixed), (right, mixed), (right, Q(0)))
    for n, first_weight in gates:
        second_weight = 1 - first_weight
        margins = []
        for degree, price in enumerate(PRICES, start=6):
            assert 0 < price <= BUDGET
            theta = Iv.of((price / BUDGET)**3).sqrt()
            mu = 2 * k * price / v_f
            lam = (1 - zeta) * Q(degree + 2, 12 - degree)
            margin = first_weight * zeta + second_weight - theta + a * (
                mu - second_weight * lam
            ) / n
            assert margin.gt(0), (n, first_weight, degree, margin.dec(12))
            margins.append(margin.lower())
        print(f"Transfer n={n}, first-floor weight={first_weight}: margin >= "
              f"{Iv.of(min(margins)).dec(12)[0]}", flush=True)

    assert BUDGET < baseline.COMMON_PRICE  # Keep the size 7–12 physical area endpoints.
    assert a.lower()**3 * 13**2 > 22**3 and a.upper()**3 < Q(135, 2)
    assert all(Q(n * (13 - n), 2)**3 > a.upper()**3 * n**2 for n in range(1, 5))
    assert COEFFICIENT_LO > Q("4.04") > baseline.COEFFICIENT_HI
    print(f"PASS: unrestricted all-cardinality coefficient in ({LOWER_DECIMAL}, {UPPER_DECIMAL})")


def main():
    eight_pair_checks()
    nine_pair_checks()
    seven_contact_checks()
    transfer_checks()


if __name__ == "__main__":
    main()
