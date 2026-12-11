"""Exact numerical gates for the new unrestricted Paper B bound."""

from fractions import Fraction as Q
from itertools import combinations, permutations, product
from pathlib import Path
import sys


if not __debug__:
    raise RuntimeError("Exact gates require enabled assertions")

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "paper_b_cross_dimensional_improvement_20261202"))
import verify_improvement as common
from pb_geometry import H_PAY


SIX = common.SIX
Iv, PI, R0, L0, lens = common.Iv, common.PI, common.R0, common.L0, common.lens
disk = common.baseline.disk
Z = common.BREAKPOINT
MAX_W = Q(1, 6)
NEAR_DOT = Q(23, 72)
BUDGET = Q("1.89284")
PRICES = (BUDGET, BUDGET, *common.PRICES[2:5], Q("1.88615"))
COEFF_LO = "4.05561651841151498621"
COEFF_HI = "4.05561651841151498622"


def panels(left, stop, step):
    while left < stop:
        right = min(left + step, stop)
        yield left, right
        left = right


def exact_contact_census():
    labels = range(6)
    pairs = list(combinations(labels, 2))
    model = ((0, 3), (0, 4), (0, 5), (1, 2), (1, 3), (1, 5), (2, 3), (2, 4))
    copies = {frozenset(tuple(sorted((p[i], p[j]))) for i, j in model)
              for p in permutations(labels)}
    count = 0
    for edges in combinations(pairs, 8):
        neighbors = [set() for _ in labels]
        for i, j in edges:
            neighbors[i].add(j)
            neighbors[j].add(i)
        if any(len(neighbors[i] & neighbors[j]) > 2 for i, j in pairs):
            continue
        triangle_count = sum(k in neighbors[i] and k in neighbors[j] and j in neighbors[i]
                             for i, j, k in combinations(labels, 3))
        if triangle_count <= 1:
            assert frozenset(edges) in copies
            count += 1
    assert count == len(copies) == 360

    low = common.acos(Q(1, 9))
    high = common.acos_any(-Q(2, 3))
    t = common.T_ANG
    assert (high-low).lt(t) and (2*low).gt(t) and (2*high+t).lt(2*PI)
    print("Eight-contact census: 360 labeled copies of the excluded one-triangle graph")


def eight_pairs():
    q, c = Q(21, 100), Q(779, 1000)
    assert 0 < q < Q(1, 4) and c**2 > Q(1, 2)
    assert q < 2*c**2 - 1 < NEAR_DOT < Q(1, 3)
    angle = common.acos_any((q - Q(1, 4)) / Q(3, 4))
    assert (3*angle + common.acos(Q(1, 4))).lt(2*PI)
    for x, y, z in product((q, Q(1, 2)), repeat=3):
        assert 1 + 2*x*y*z - x*x - y*y - z*z >= Q(1, 2)
    quad = 2*PI - (4*PI*PI - 16*common.acos(q).sq()).sqrt()
    assert quad.lt(PI) and quad.lt(6*SIX.TMIN)
    delta = common.acos(c / Iv.of(3*(1-c**2)).sqrt())
    beta = common.acos_any((Q(1, 2)-c**2)/(1-c**2))
    assert (2*delta - common.T_ANG).gt(0)
    triple = 2*PI - 3*beta - 3*c*(2*delta - common.T_ANG)
    free = 4*PI - 12*PI*(1-c) + 8*lens(c, Q(1, 2)) - 2*triple
    assert triple.gt(0)
    pair_credit = disk(Q(1, 2)-NEAR_DOT)/12
    for count in (0, 1, 2):
        exposed = free + count*lens(c, Q(1, 3)) + (2-count)*lens(c, NEAR_DOT)
        price = common.price_from_free_area(c, exposed, 6) - count*pair_credit
        common.show_price(f"Six contacts, eight exact pairs, {count} eligible extras", price, BUDGET)

    c = SIX.INTERMEDIATE_COS
    assert 2*c*c-1 < NEAR_DOT
    pair_credit = disk(Q(1, 2)-NEAR_DOT)/12
    distorted = []
    for left, stop, divisor in ((Q(0), Z, 15), (Z, MAX_W, 12)):
        for lo, hi in common.intervals_between(left, stop):
            own = disk(hi)/divisor
            for count in (0, 1, 2):
                exposed = SIX.intermediate_free((
                    (7, Q(1, 2)), (1, Q(1, 2)-lo), (count, Q(1, 3)), (2-count, NEAR_DOT)
                ))
                price = SIX.intermediate_price(exposed)-own-count*pair_credit
                distorted.append(price.upper())
    common.show_price("Six contacts, eight short pairs with a distortion", max(distorted), BUDGET)


def wheel_prices():
    ordinary = SIX.credit(MAX_W)
    # With a single distortion the complete wheel has an identifiable rim pair.
    complete_credit = min(SIX.credit(Q(5, 54)), 2*ordinary)
    common.show_price("Six contacts, complete wheel", Q("1.898") - complete_credit, BUDGET)
    common.show_price("Six contacts, open wheel at W below .35",
                      Q("1.895483655") - ordinary, BUDGET)


def combined_slot_payment():
    """Minimum credited disk plus required area loss per distorted slot, in price units."""
    pay = []
    for lo, hi, divisor in ((Q(0), Z, 15), (Z, MAX_W, 12)):
        for left, right in panels(lo, hi, Q(1, 10000)):
            pay.append(R0*left/21 + disk(right)/divisor)
    assert min(pay) > Q(".012")
    print("Each distorted slot pays more than .012 in the combined bound", flush=True)
    return min(pay)


def nine_pairs():
    least = SIX.credit(MAX_W)

    def chord(w):
        return SIX.phi_upper(4*PI - 6*common.CAP_R + (9 - 6*w)*L0) / SIX.AREA_PER_PRICE

    mid, high = Q(".35"), Q(".361")
    assert 2*MAX_W < mid
    low = disk(Z)/15
    three = min(3*disk(high/3)/12, 2*low + least, low + 2*disk(MAX_W)/12)
    common.show_price("Six contacts, nine short pairs, .35 <= W <= .361",
                      chord(mid) - three, BUDGET)
    common.show_price("Six contacts, nine short pairs, W >= .361",
                      chord(high) - 3*least, BUDGET)

    c = Q(1)/R0
    free_hex = c*(4*PI - 4*SIX.TMIN) - 4*PI*(1-c) + 3*lens(c, Q(1, 2))
    hexagon = (free_hex + 3*lens(c, Q(1, 243))) / SIX.AREA_PER_PRICE
    two_pay = 2*combined_slot_payment()
    common.show_price("Six contacts, no-hub hexagon, at least two distortions",
                      hexagon - two_pay, BUDGET)

    cutoff = Q(".18")
    assert MAX_W < cutoff and 2*Z < cutoff
    raw_pentagon = (c*(4*PI - 3*SIX.TMIN - 2*SIX.A_ISO) - 3*PI*(1-c)
                    + Q(5, 2)*lens(c, Q(1, 2)) + 2*lens(c, -Q(3, 20)))
    for label, limit, pay, slope in (
        ("two distortions and W below .18", cutoff, two_pay, Q(0)),
        ("at least three distortions and W below .35", mid, common.three_slot_credit(), 2*c/7),
    ):
        values = []
        for lo, hi in common.intervals_between(Q(0), limit):
            perim = 4*common.acos(Q(1, 2)-hi/4)
            q_area = 2*PI - (4*PI*PI-perim*perim).sqrt()
            q_free = SIX.GAM*q_area - 2*PI*(1-SIX.GAM) + (2-3*lo)*L0
            val = (raw_pentagon-slope*lo+SIX.phi_upper(q_free))/SIX.AREA_PER_PRICE
            values.append((val-pay).upper())
        common.show_price(f"Six contacts, quadrilateral and pentagon, {label}", max(values), BUDGET)

    two_prices = []
    for lo, hi in common.intervals_between(cutoff, 2*MAX_W):
        free = SIX.intermediate_free(((7, Q(1, 2)), (2, Q(1, 3)), (1, Q(2, 3)-lo)))
        credit = 2*disk(hi/2)/12
        if lo <= Z + MAX_W:
            credit = min(credit, disk(Z)/15 + disk(MAX_W)/12)
        two_prices.append((SIX.intermediate_price(free) - credit).upper())
    common.show_price("Six contacts, two distortions and W at least .18", max(two_prices), BUDGET)
    assert max(map(Q, ("1.856698454", "1.813"))) < BUDGET


def seven_contacts():
    c = Q(".810")
    assert 0 < 2*c*c - 1 < NEAR_DOT
    extra_credit = disk(Q(1, 2)-NEAR_DOT)/2
    values = []
    for short_count in range(12):
        base = 4*PI - 14*PI*(1-c) + short_count*lens(c, Q(1, 2))
        for count in range(22-short_count):
            free = base + count*lens(c, Q(1, 3)) + (21-short_count-count)*lens(c, NEAR_DOT)
            price = common.price_from_free_area(c, free, 5) - count*extra_credit/5
            values.append(price.upper())
    common.show_price("Seven contacts, global branch", max(values), PRICES[1])
    c = Q(".808")
    assert 0 < 2*c*c-1 < NEAR_DOT
    free = 4*PI - 14*PI*(1-c) + 11*lens(c, Q(1, 2)) + lens(c, Q(11, 27))
    values = []
    for count in range(5):
        exposure = free + count*lens(c, Q(1, 3)) + (4-count)*lens(c, NEAR_DOT)
        credit = Q("0.0443915125") + count*extra_credit
        values.append((common.price_from_free_area(c, exposure, 5)-credit/5).upper())
    common.show_price("Seven contacts, marked wheel", max(values), PRICES[1])
    assert Q("1.885154452") < PRICES[1]


def eleven_contacts():
    distortion = Q(91, 5000)
    dot = Q(1, 2)-distortion
    assert (1+3*Iv.of(5).sqrt()).lt(16*dot)
    assert Q(20, 27) < Q(25, 29)**2 and Q(1, 4)/Q(25, 29) == Q(29, 100)
    extra = Q(29, 100)*distortion
    loss = (L0 - lens(SIX.GAM, dot))/2
    budget = 4*PI - 12*SIX.TMIN - H_PAY
    floor = 2*SIX.A_ISO
    upper = Q(8, 5)
    assert loss.gt(0)

    def free(m, area):
        return SIX.GAM*area - (m-2)*PI*(1-SIX.GAM) + Q(m, 2)*L0

    for label, total, lower4, loss6 in (
        ("triangle", budget-extra, floor, 0),
        ("quadrilateral", budget, floor+extra, 0),
        ("hexagon", budget, floor, loss),
    ):
        assert lower4.lt(upper)
        values = []
        for a4 in (lower4, Iv.of(upper)):
            exposed4, exposed6 = free(4, a4), free(6, total-a4)-loss6
            assert exposed4.lt(4*PI) and exposed6.lt(4*PI)
            values.append((R0**2*(SIX.phi_upper(exposed4) + SIX.phi_upper(exposed6))).upper())
        common.show_price(f"Eleven contacts, rim opposite a {label}", max(values), PRICES[5])
    assert Q("1.857054381521") < PRICES[5]


def all_sizes():
    lo, hi = Q(COEFF_LO), Q(COEFF_HI)
    a = Iv(Iv.of(lo).lo, Iv.of(hi).hi)
    assert (144*PI - (lo*BUDGET)**3).gt(0) and ((hi*BUDGET)**3 - 144*PI).gt(0)
    vf = 4*Iv.of(2).sqrt()
    zeta = (13000-5800*Iv.of(5).sqrt()).sqrt()/vf
    k = (R0**3-Q("1.259")**3)/(3*R0**2)
    middle_end = Q("52.7")
    for n, u in ((38, Q(1)), (38, Q(11, 20)), (middle_end, Q(11, 20)), (middle_end, Q(0))):
        values = []
        for d, b in enumerate(PRICES, start=6):
            assert 0 < b <= BUDGET
            theta = Iv.of((b/BUDGET)**3).sqrt()
            mu = 2*k*b/vf
            lam = (1-zeta)*Q(d+2, 12-d)
            gap = u*zeta+1-u-theta+a*(mu-(1-u)*lam)/n
            assert gap.gt(0), (d, n, u, gap)
            values.append(gap.lower())
        print(f"Transfer n={n}, first-floor weight={u}: margin >= {Iv.of(min(values)).dec(12)[0]}")
    assert BUDGET < common.BUDGET and lo > Q("4.05")
    assert lo**3*13**2 > 22**3 and hi**3 < Q(135, 2)
    assert all(Q(n*(13-n), 2)**3 > hi**3*n**2 for n in range(1, 5))
    print(f"PASS: unrestricted all-cardinality coefficient in ({COEFF_LO}, {COEFF_HI})")


if __name__ == "__main__":
    exact_contact_census()
    eight_pairs()
    wheel_prices()
    nine_pairs()
    seven_contacts()
    eleven_contacts()
    all_sizes()
