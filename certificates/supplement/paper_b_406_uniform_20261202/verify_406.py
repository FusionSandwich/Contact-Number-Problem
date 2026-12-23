"""Exact checker for the next all-cardinality Paper B bound."""

from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations
from pathlib import Path
import sys

if not __debug__:
    raise RuntimeError("Exact checks require enabled assertions")

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "paper_b_405_unrestricted_20261202"))
import verify_405 as old

common, SIX = old.common, old.SIX
Iv, PI, R0, lens, L0 = old.Iv, old.PI, old.R0, old.lens, old.L0
disk = lru_cache(maxsize=None)(old.disk)
Z, M, P0 = old.Z, old.MAX_W, old.NEAR_DOT
B = Q("1.89035")
b7, b11 = Q("1.89"), Q("1.8824")
least = SIX.credit(M)
prices = (B, b7, *old.PRICES[2:5], b11)


def wheel_six():
    complete = min(Q(".04725")/6, 3*least)
    common.show_price("Complete wheel with at least two distortions", Q("1.898")-complete, B)
    common.show_price("Open wheel with at least two distortions", Q("1.895483655")-2*least, B)

    heights = (Q(1, 3), Q(7, 18), Q(4, 9), Q(1, 2))
    steps = 192
    dz = (1+1/R0)/steps
    grid = 10**12
    width = {h: [int(SIX.panel_width_lower(-1+i*dz, h)*grid) for i in range(steps+1)]
             for h in heights}
    t = common.T_ANG
    assert (4*t+common.acos(Q(1, 9))).gt(2*PI)
    gaps = [t.upper()]*4 + [(2*PI-4*t).upper()]
    gap_grid = [-((-gap*grid)//1) for gap in gaps]
    widths = width[Q(1, 2)]
    total = sum(sum(max(0, gap-2*min(widths[i], widths[i+1])) for gap in gap_grid)
                for i in range(steps))
    common.show_price("Complete wheel with one distorted rim",
                      Q(total, grid)*dz/SIX.AREA_PER_PRICE-SIX.credit(Q(5, 54)), B)
    peak = 0
    for varying in range(5):
        for low, high in zip(heights, heights[1:]):
            lows, highs = [Q(1, 2)]*5, [Q(1, 2)]*5
            lows[varying], highs[varying] = low, high
            gap_lows = [SIX.azimuth(lows[i], lows[i+1], Q(1, 2)).lower() for i in range(4)]
            closing = (2*PI).upper()-sum(gap_lows)
            if closing < SIX.azimuth(lows[4], lows[0], Q(1, 3)).lower():
                continue
            gaps = [SIX.azimuth(highs[i], highs[i+1], Q(1, 2)).upper() for i in range(4)]
            gaps.append(closing)
            gaps = [-((-gap*grid)//1) for gap in gaps]
            total = 0
            for i in range(steps):
                widths = [min(width[lo][i], width[lo][i+1], width[hi][i], width[hi][i+1])
                          for lo, hi in zip(lows, highs)]
                total += sum(max(0, gap-widths[j]-widths[(j+1)%5]) for j, gap in enumerate(gaps))
            peak = max(peak, total)
    assert peak > 0
    common.show_price("Open wheel with one distorted spoke", Q(peak, grid)*dz/SIX.AREA_PER_PRICE, B)


@lru_cache(maxsize=None)
def slot_credit(count, total):
    both_large = count*disk(min(M, total/count))/12
    if count == 2:
        other = 2*disk(min(Z, total/2))/15
    else:
        other = 2*disk(Z)/15+least
    mixed = [disk(hi)/15+(count-1)*disk(min(M, (total-lo)/(count-1)))/12
             for lo, hi in common.intervals_between(Q(0), min(Z, total))]
    return min(both_large, other, *mixed)


def nine_pairs():
    assert Q(1, 2) > Q(5, 6)*Q(7, 18) and Q(9, 16) > Q(5, 9)
    start, high, split = Q(".35"), Q(".38"), Q(".18")

    def chord(w):
        return SIX.phi_upper(4*PI-6*common.CAP_R+(9-6*w)*L0)/SIX.AREA_PER_PRICE

    middle = min(3*disk(high/3)/12, 2*disk(Z)/15+least, disk(Z)/15+2*least)
    common.show_price("Nine short edges with .35 <= W <= .38", chord(start)-middle, B)
    common.show_price("Nine short edges with W >= .38", chord(high)-3*least, B)
    cap = Q(1)/R0
    pentagon = (cap*(4*PI-3*SIX.TMIN-2*SIX.A_ISO)-3*PI*(1-cap)
                +Q(5, 2)*lens(cap, Q(1, 2))+2*lens(cap, -Q(3, 20)))
    maximum = Q(0)
    two, three = [], []
    for lo, hi in common.intervals_between(Q(0), start):
        perim = 4*common.acos(Q(1, 2)-hi/4)
        area = 2*PI-(4*PI*PI-perim*perim).sqrt()
        q_upper = SIX.GAM*area-2*PI*(1-SIX.GAM)+(2-3*lo)*L0
        raw = (pentagon+SIX.phi_upper(q_upper))/SIX.AREA_PER_PRICE
        maximum = max(maximum, raw.upper())
        three.append(maximum-R0*lo/18-slot_credit(3, hi))
        if hi <= split:
            two.append(maximum-R0*lo/18-slot_credit(2, hi))
    common.show_price("Quadrilateral and pentagon, at least three distortions", max(three), B)
    common.show_price("Quadrilateral and pentagon, two distortions with W < .18", max(two), B)
    prices = []
    for lo, hi in common.intervals_between(split, 2*M):
        free = SIX.intermediate_free(((7, Q(1, 2)), (2, Q(1, 3)), (1, Q(2, 3)-lo)))
        prices.append((SIX.intermediate_price(free)-slot_credit(2, hi)).upper())
    common.show_price("Two distortions with W >= .18", max(prices), B)
    # Other six-contact cases were enclosed by the earlier replay.
    assert max(map(Q, ("1.887884839561", "1.889397622847", "1.884660554527", "1.856698454", "1.813"))) < B


def wheel_seven():
    c = Q(".808")
    beta = Q(".0443915125")
    extra = disk(Q(1, 2)-P0)/2
    free = 4*PI-14*PI*(1-c)+11*lens(c, Q(1, 2))+lens(c, Q(11, 27))
    assert 0 < 2*c*c-1 < P0
    cosines = [Q(1), Q(1, 3)]
    for _ in range(3):
        cosines.append(2*cosines[-1]/3-cosines[-2])

    def rim(i, j):
        return Q(1, 4)+Q(3, 4)*cosines[abs(i-j)]

    survivors = 0
    for i, j in combinations(range(5), 2):
        p = rim(i, j)
        assert -1 < p < 1
        dots = [-p/(1+p)] + [(rim(i,k)+rim(j,k))/(1+p)-Q(1, 2)
                             for k in range(5) if k not in (i,j)]
        if max(dots) > Q(1, 2):
            continue
        survivors += 1
        assert max(dots) < 2*c*c-1
    assert survivors == 5
    common.show_price("Marked wheel, one distortion and two exact outside edges",
                      common.price_from_free_area(c, free, 5)-beta/5, b7)
    assert (3*(2*PI-5*common.T_ANG)/4).lt(Q(".1"))
    for label, penalty, credit in (
        ("One wheel distortion and one outside distortion", Iv.of(0), beta+6*least),
        ("At least two distortions, exact spokes", Iv.of(0), 12*SIX.credit(Q(".1"))),
        ("A spoke distortion at most .02", Iv.of(0), 2*disk(Q(".02"))/5),
        ("A spoke distortion at least .02", lens(c,Q(1,2))-lens(c,Q(".48")), beta),
    ):
        upper = []
        for count in range(5):
            exposure = free+count*lens(c,Q(1,3))+(4-count)*lens(c,P0)-penalty
            value = common.price_from_free_area(c, exposure, 5)-(credit+count*extra)/5
            upper.append(value.upper())
        common.show_price(label, max(upper), b7)
    assert max(Q("1.885154452"), Q("1.887389718641")) < b7


def eleven():
    distortion = Q(".0182")
    x = Q(1, 2)-distortion
    assert (1+3*Iv.of(5).sqrt()).lt(16*x)
    delta = Q(1, 2)+x/2-x*x
    assert (x/(1+x))**2 > Q(".44")**2*delta
    budget, floor = 4*PI-12*SIX.TMIN-old.H_PAY, 2*SIX.A_ISO
    extra = distortion*Q(".44")
    loss = (L0-lens(SIX.GAM,x))/2

    def free(m, area):
        return SIX.GAM*area-(m-2)*PI*(1-SIX.GAM)+Q(m,2)*L0

    for label, total, lower, sub in (
        ("triangle", budget-extra, floor, 0),
        ("quadrilateral", budget, floor+extra, 0),
        ("hexagon", budget, floor, loss),
    ):
        assert lower.lt(Q(8, 5))
        limits = []
        for a in (lower, Iv.of(Q(8, 5))):
            f4, f6 = free(4,a), free(6,total-a)-sub
            assert f4.lt(4*PI) and f6.lt(4*PI)
            limits.append((R0**2*(SIX.phi_upper(f4)+SIX.phi_upper(f6))).upper())
        common.show_price(f"Eleven contacts, rim opposite a {label}", max(limits), b11)
    assert Q("1.857054381521") < b11


def all_sizes():
    lower, upper = "4.06095864295503585394", "4.06095864295503585395"
    lo, hi = Q(lower), Q(upper)
    assert Iv.of((lo*B)**3).lt(144*PI) and Iv.of((hi*B)**3).gt(144*PI)
    a = Iv(Iv.of(lo).lo, Iv.of(hi).hi)
    vf = 4*Iv.of(2).sqrt()
    zeta = (13000-5800*Iv.of(5).sqrt()).sqrt()/vf
    k = (R0**3-Q("1.259")**3)/(3*R0**2)
    for n,u in ((38,Q(1)),(38,Q(11,20)),(46,Q(11,20)),(46,Q(0))):
        margins = []
        for d, b in enumerate(prices, start=6):
            assert 0 < b <= B
            t = Iv.of((b/B)**3).sqrt()
            mu = 2*k*b/vf
            lam = (1-zeta)*Q(d+2,12-d)
            val = u*zeta+1-u-t+a*(mu-(1-u)*lam)/n
            assert val.gt(0), (d,n,u,val)
            margins.append(val.lower())
        print(f"Transfer n={n}, first-floor weight={u}: margin >= {Iv.of(min(margins)).dec(12)[0]}")
    assert B < old.BUDGET and lo > Q("4.06")
    assert lo**3*13**2 > 22**3 and hi**3 < Q(135,2)
    assert all(Q(n*(13-n),2)**3 > hi**3*n**2 for n in range(1,5))
    print(f"PASS: unrestricted all-cardinality coefficient in ({lower}, {upper})")


if __name__ == "__main__":
    wheel_six()
    nine_pairs()
    wheel_seven()
    eleven()
    all_sizes()
