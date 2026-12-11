"""Exact arithmetic for the Paper B flux bound."""

from fractions import Fraction as Q
from pathlib import Path
import sys


if not __debug__:
    raise RuntimeError("Exact gates require enabled assertions")

parent = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(parent / "paper_b_cross_dimensional_improvement_20261202"))
import verify_improvement as baseline


Iv, PI = baseline.Iv, baseline.PI
r = Q("1.58731")
prices = tuple(map(Q, ("1.89284", "1.89284", "1.873010", "1.832564", "1.832552", "1.88615")))
B, p = max(prices), prices[-1]
S = 4 * PI * r**2
beta = p - p*p / S
radius_error = (3*r/2) * (B*B-beta*beta).sqrt()
vf = 4 * Iv.of(2).sqrt()
vd = (13000 - 5800 * Iv.of(5).sqrt()).sqrt()
k = (r**3 - Q("1.259")**3) / (3*r*r)


def cost(ell):
    return 13*(vf-vd) + 2*B*(9*ell/35-k)


def check_final_prices():
    refined = tuple(map(Q, ("1.89035", "1.89", "1.873010", "1.832564", "1.832552", "1.8824")))
    max_price, last_price = max(refined), refined[-1]
    refined_beta = last_price - last_price**2 / S
    assert Iv.of(max_price).lt(S / 12) and refined_beta.gt(0) and refined_beta.lt(max_price)
    for degree, price in enumerate(refined[:-1], start=6):
        tangent_gap = (1 - 2 * last_price / S) * (price - last_price)
        tangent_gap += (last_price**2 / S) * (Q(1, 12 - degree) - 1)
        assert tangent_gap.lt(0), (degree, tangent_gap)

    assert (max_price**2 - refined_beta.sq() - (3 * r * refined_beta / 14).sq()).gt(0)
    assert Q(9, 5) > k and (13 * (vf - vd) + 2 * max_price * (Q(9, 5) - k)).gt(vf)

    lower, upper = "4.33589416736099626460", "4.33589416736099626461"
    scaled_lower, scaled_upper = Q(lower) * refined_beta, Q(upper) * refined_beta
    assert (scaled_lower.sq() * scaled_lower).lt(144 * PI)
    assert (scaled_upper.sq() * scaled_upper).gt(144 * PI)
    print(f"Refined-price leading coefficient in ({lower}, {upper})")


def main():
    assert r == baseline.R0 and Iv.of(B).lt(S/12)
    assert beta.gt(0) and beta.lt(B)
    for degree, price in enumerate(prices[:-1], start=6):
        tangent = (1-2*p/S)*(price-p) + (p*p/S)*(Q(1, 12-degree)-1)
        assert tangent.lt(0), (degree, tangent)
    assert radius_error.gt(0)
    assert (B*B-beta*beta-(3*r*beta/14).sq()).gt(0)
    assert 9*Q(7)/35 > k and cost(Q(7)).gt(vf)

    # Integral of F(1-F) on [-1,1], F(t)=1/2+3t/4-t³/4.
    projected_difference = 2*(Q(1, 4)-Q(9, 16)/3+Q(3, 8)/5-Q(1, 16)/7)
    assert projected_difference == Q(9, 35)

    lower = "4.32781863017691916350"
    upper = "4.32781863017691916351"
    scaled_lower = Q(lower) * beta
    scaled_upper = Q(upper) * beta
    assert (scaled_lower.sq()*scaled_lower).lt(144*PI)
    assert (scaled_upper.sq()*scaled_upper).gt(144*PI)
    print(f"Leading coefficient in ({lower}, {upper})")

    rows = (
        ("4.06", 420, 27),
        ("4.10", 590, 32),
        ("4.20", 1950, 58),
        ("4.25", 5400, 97),
        ("4.30", 43000, 274),
    )
    for coefficient, n, radius in rows:
        a, ell = Q(coefficient), Q(radius)
        volume = vf - cost(ell)*a/n
        area = 2*a*(beta+radius_error/ell)
        assert volume.gt(0) and area.gt(0)
        margin = 36*PI*volume*volume-area*area*area
        assert margin.gt(0), (a, n, ell, margin)
        print(f"Strict coefficient {coefficient} for N >= {n}^3 = {n**3}, with ell={radius}")

    target_lower = "1.27943886178500867108"
    target_upper = "1.27943886178500867109"
    assert Iv.of((6*Q(target_lower))**3).lt(144*PI)
    assert Iv.of((6*Q(target_upper))**3).gt(144*PI)
    assert Q("1.2794") < Q(target_lower)
    print(f"Price threshold for coefficient 6 in ({target_lower}, {target_upper})")
    check_final_prices()


if __name__ == "__main__":
    main()
