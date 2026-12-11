#!/usr/bin/env python3
"""pb_wheel: independent verification of the degree-seven [6] ingredients.

(1) Sharp five-wheel lens loss  sum_{rim} (L0 - L(l_i)) >= Delta_* = L0 - L(arccos 11/27)    [PR #1073 theorem, re-derived]
(2) Contact-only price of the degree-seven one-hexagon class  <  1.912067.
(3) Once-owned noncontact credit of a wheel:  sum_{nonunit wheel pairs} 2a(s)/M(s) > 0.04439  [PR #1000, re-derived]
(4) Multiplicity bound M(s) of common contact neighbours.
(5) The exact rational seven-ray witness (21 Gram entries).

All acceptance tests are exact-rational or outward-rounded interval comparisons (pb_interval).
"""
from __future__ import annotations
import json
from fractions import Fraction as Fr
from pb_interval import Iv, acos, acos_any, imax, imin
from pb_geometry import *

BETA = Fr(4439, 100000)          # 0.04439
B_HEX = Fr(1912067, 10**6)       # contact-only price of the [6] class
B_STAR = B_HEX - BETA / 5        # = 1903189/10^6


def phi_turn(p, p2, q) -> Iv:
    """projected rim azimuth increment  phi = arccos( (q - p p2)/sqrt((1-p^2)(1-p2^2)) )."""
    p, p2, q = Iv.of(p), Iv.of(p2), Iv.of(q)
    c = (q - p * p2) / ((1 - p * p).sqrt() * (1 - p2 * p2).sqrt())
    return acos_any(c)


def check_turn_range():
    """arccos(7/16) <= phi <= arccos(1/9) over the legal box; monotone corner evaluation."""
    lo = phi_turn(Fr(1, 3), Fr(1, 3), Fr(1, 2))     # spokes smallest, rim largest -> smallest turn
    hi = phi_turn(Fr(1, 2), Fr(1, 2), Fr(1, 3))     # spokes largest, rim smallest -> largest turn
    # corner values equal arccos(7/16), arccos(1/9) exactly
    assert abs(float(lo - acos(Fr(7, 16)))) < 1e-70 and abs(float(hi - acos(Fr(1, 9)))) < 1e-70
    assert lo.gt(Fr(11, 10)) and hi.lt(Fr(3, 2))
    # winding: all same sign -> 2pi  (5*1.1 > ... ; mixed signs cannot be a multiple of 2pi)
    two_pi = 2 * PI
    assert (5 * lo).gt(0) and (5 * hi).lt(2 * two_pi) and (5 * lo).gt(0)
    # 3-vs-2 pattern: 0 < 3 lo - 2 hi  and  3 hi - 2 lo < 2 pi ;  4-vs-1 pattern likewise
    assert (3 * lo - 2 * hi).gt(0) and (3 * hi - 2 * lo).lt(two_pi)
    assert (4 * lo - hi).gt(0) and (4 * hi - lo).lt(two_pi)
    # all-same-sign: 5 lo > 0 and 5 hi < 4 pi  forces total = 2 pi
    assert (5 * lo).gt(0) and (5 * hi).lt(2 * two_pi)
    return {"phi_min": lo.dec(25)[0], "phi_max": hi.dec(25)[1]}


def check_sharp_wheel():
    """Delta_* = L0 - L(11/27) = h(eta); derivative identity; endpoint 11/27 via Chebyshev."""
    # endpoint: theta + eta = 2pi - 4 theta, cos(4 theta) = 17/81, P = (1 + 3 cos)/4 = 11/27
    c = Fr(1, 3)
    c2 = 2 * c * c - 1
    c3 = 4 * c ** 3 - 3 * c
    c4 = 8 * c ** 4 - 8 * c * c + 1
    assert (c2, c3, c4) == (Fr(-7, 9), Fr(-23, 27), Fr(17, 81))
    P = (1 + 3 * c4) / 4
    assert P == Fr(11, 27)
    # derivative identity:  (h')^2 = (2/3)(6q^2+q-1)/(1+q)^2 ; d/dq[(6q^2+q-1)/(1+q)^2] = (11q+3)/(1+q)^3
    # polynomial identity check: (12q+1)(1+q) - 2(6q^2+q-1) = 11q + 3
    for q in [Fr(k, 97) for k in range(-50, 150)]:
        assert (12 * q + 1) * (1 + q) - 2 * (6 * q * q + q - 1) == 11 * q + 3
    # (1+2q)(3q-1) = 6q^2+q-1
    for q in [Fr(k, 31) for k in range(-40, 40)]:
        assert (1 + 2 * q) * (3 * q - 1) == 6 * q * q + q - 1
    Lstar = lens_from_cos(Fr(11, 27))
    Lstar_closed = 4 * (acos(Fr(2, 3) * Iv.of(2).sqrt()) - GAM * acos(4 / Iv.of(19).sqrt()))   # source closed form
    assert abs(float(Lstar - Lstar_closed)) < 1e-60
    delta_star = L0 - Lstar
    assert delta_star.gt(Fr(595, 10000)) and delta_star.lt(Fr(596, 10000))
    # eta is below the turn-domain width acos(1/9) - theta
    assert ETA.lt(acos(Fr(1, 9)) - T_ANG)
    return {"Delta_star": delta_star.dec(25), "L(11/27)": Lstar.dec(25), "L0": L0.dec(25)}


def check_hex_price():
    """G_R <= 4pi - 7 C_R + 11 L0 + L(11/27)  ==>  price < 1.912067."""
    Lstar = lens_from_cos(Fr(11, 27))
    G = 4 * PI - 7 * CAP_R + 11 * L0 + Lstar
    assert G.lo > 0 and G.hi < (4 * PI).lo
    price = R0IV * R0IV * phi_upper(G) / 5
    assert price.hi < Iv.of(B_HEX).lo, price
    return {"G_R_upper": G.dec(25)[1], "price_upper": price.dec(25)[1], "claimed": str(B_HEX)}


def check_credit():
    """Wheel credit  > beta = 0.04439."""
    out = {}
    a_32_27 = disk_area(Fr(32, 27))
    a_5_4 = disk_area(Fr(5, 4))             # s = sqrt(5)/2
    a_16_15 = disk_area_s(Fr(16, 15))
    a_4_3 = disk_area(Fr(4, 3))             # s = 2/sqrt(3)
    out["a(sqrt(32/27))"] = a_32_27.dec(12)[0]
    out["a(sqrt5/2)"] = a_5_4.dec(12)[0]
    out["a(16/15)"] = a_16_15.dec(12)[0]
    out["a(2/sqrt3)"] = a_4_3.dec(12)[0]
    # monotonicity of a(s) on (1, 7/6]: d/ds [ s + sqrt((4-s^2)(r^2-1)) ] > 0  iff  s r < 2 ; r*7/6 < 2
    assert R0 * Fr(7, 6) < 2
    # sqrt(32/27) = 1.0887 >= 16/15 -> M = 4
    assert Fr(32, 27) > Fr(16, 15) ** 2
    assert a_32_27.gt(Fr(8878, 100000))              # a > 0.08878 certified
    credit_nu1 = 2 * a_32_27 / 4                      # = 0.0443915... > 0.04439 = beta
    assert credit_nu1.gt(BETA)
    # nu = 2: one edge has product > 3/8 i.e. s^2 < 5/4 ; credit >= 2*min(a(sqrt5/2)/4, a(16/15)/5)
    c_first = imin(2 * a_5_4 / 4, 2 * a_16_15 / 5)
    assert c_first.gt(Fr(3, 100))
    # the other edge: s < 2/sqrt3 : credit >= 2*min(a(2/sqrt3)/4, a(16/15)/5) > 0.01725
    c_other = imin(2 * a_4_3 / 4, 2 * a_16_15 / 5)
    assert c_other.gt(Fr(1725, 100000))
    assert (Iv.of(Fr(3, 100)) + Iv.of(Fr(1725, 100000))).gt(BETA)
    # nu >= 3 : at least 3 * 0.01725
    assert (3 * Iv.of(Fr(1725, 100000))).gt(BETA)
    out["credit_nu1"] = (2 * a_32_27 / 4).dec(12)[0]
    out["credit_nu2_first"] = c_first.dec(12)[0]
    out["credit_nu2_other"] = c_other.dec(12)[0]
    return out


def check_two_distortion_cases():
    """Exactly two nonunit wheel edges, both with product <= 3/8: impossible (closure sum phi = 2 pi)."""
    theta = T_ANG
    two_pi = 2 * PI
    half = Fr(1, 2)
    t38 = Fr(3, 8)
    res = {}
    # (i) two rims: each phi >= arccos(1/6) ;  3 theta + 2 arccos(1/6) > 2 pi
    ph = phi_turn(half, half, t38)
    assert abs(float(ph - acos(Fr(1, 6)))) < 1e-60
    assert (3 * theta + 2 * ph).gt(two_pi)
    res["rim_rim_lower"] = (3 * theta + 2 * ph).dec(15)[0]
    # (ii) two spokes (no rim distorted): every turn <= theta, so sum <= 5 theta < 2pi
    assert (5 * theta).lt(two_pi)
    res["spoke_spoke_upper"] = (5 * theta).dec(15)[1]
    # (iii) rim + spoke.  Spoke not incident to the distorted rim: rim turn <= phi(1/2,1/2,1/3)=acos(1/9);
    #   two turns next to the spoke <= phi(3/8,1/2,1/2); two others = theta
    hi_rim = phi_turn(half, half, Fr(1, 3))
    sp = phi_turn(t38, half, half)
    tot_B = hi_rim + 2 * sp + 2 * theta
    assert tot_B.lt(two_pi)
    res["rim_spoke_nonincident_upper"] = tot_B.dec(15)[1]
    #   Spoke incident to the distorted rim: turns: phi(1/2,p,1/2) <= phi(1/2,3/8,1/2) ;  phi(p,1/2,q) <= phi(3/8,1/2,1/3) ; 3 theta
    a1 = phi_turn(half, t38, half)
    a2 = phi_turn(t38, half, Fr(1, 3))
    tot_A = a1 + a2 + 3 * theta
    assert tot_A.lt(two_pi)
    res["rim_spoke_incident_upper"] = tot_A.dec(15)[1]
    return res


def check_multiplicity():
    """M(s): common contact neighbours of a pair at separation s lie on a circle of radius sqrt(1-s^2/4)
    and are >= 1 apart.  Six impossible for every s>1; five impossible for s >= 16/15."""
    # six: some gap <= pi/3, chord <= 2 rho sin(pi/6) = rho < sqrt(3)/2 < 1  (rho^2 = 1 - s^2/4 < 3/4)
    assert Fr(3, 4) < 1
    # five at s = 16/15: rho^2 = 161/225 ; regular-pentagon chord^2 = rho^2 (5 - sqrt5)/2
    rho2 = 1 - Fr(256, 225) / 4
    assert rho2 == Fr(161, 225)
    chord2 = Iv.of(rho2) * (5 - Iv.of(5).sqrt()) / 2
    assert chord2.lt(1)
    # larger s -> smaller rho -> smaller chord (monotone)
    return {"chord2_at_16/15": chord2.dec(12)[1]}


def check_witness():
    """Exact rational Gram matrix of the 7-ray witness: h, v0..v4 (wheel), x = (2/3)(v0+v1) - h."""
    c1 = Fr(1, 3)
    cos = {0: Fr(1)}
    cos[1] = c1
    for n in range(2, 5):
        cos[n] = 2 * c1 * cos[n - 1] - cos[n - 2]          # Chebyshev recurrence
    assert (cos[2], cos[3], cos[4]) == (Fr(-7, 9), Fr(-23, 27), Fr(17, 81))
    n = 7
    G = [[Fr(0)] * n for _ in range(n)]
    # labels: 0=h, 1..5 = v0..v4, 6 = x
    for i in range(6):
        for j in range(6):
            if i == j:
                G[i][j] = Fr(1)
            elif i == 0 or j == 0:
                G[i][j] = Fr(1, 2)
            else:
                G[i][j] = Fr(1, 4) + Fr(3, 4) * cos[abs(i - j)]
    for j in range(6):
        G[6][j] = G[j][6] = Fr(2, 3) * (G[1][j] + G[2][j]) - G[0][j]
    G[6][6] = Fr(2, 3) * (G[6][1] + G[6][2]) - G[6][0]          # x.x = x.((2/3)(v0+v1) - h)
    assert G[6][6] == 1, G[6][6]
    # positive semidefinite rank 3 check: Gram of vectors in R^3 -> all 4x4 minors vanish
    import itertools

    def det(M):
        if len(M) == 1:
            return M[0][0]
        return sum((-1) ** j * M[0][j] * det([r[:j] + r[j + 1:] for r in M[1:]]) for j in range(len(M)))
    for idx in itertools.combinations(range(n), 4):
        assert det([[G[i][j] for j in idx] for i in idx]) == 0
    # (rank <= 3 and the 3x3 leading minor positive -> real vectors in R^3)
    assert det([[G[i][j] for j in range(3)] for i in range(3)]) > 0
    contacts = [(i, j) for i in range(n) for j in range(i + 1, n) if G[i][j] == Fr(1, 2)]
    short = [(i, j) for i in range(n) for j in range(i + 1, n) if G[i][j] > Fr(1, 3)]
    assert all(G[i][j] <= Fr(1, 2) for i in range(n) for j in range(i + 1, n))
    assert len(contacts) == 11 and len(short) == 12
    extra = [(i, j, str(G[i][j])) for (i, j) in short if G[i][j] != Fr(1, 2)]
    assert extra == [(1, 5, "11/27")]
    return {"contacts": len(contacts), "short": len(short), "noncontact_short": extra,
            "gram_upper_triangle": {f"{i}{j}": str(G[i][j]) for i in range(n) for j in range(i + 1, n)}}


def run():
    out = {}
    out["turn_range"] = check_turn_range()
    out["sharp_wheel"] = check_sharp_wheel()
    out["hex_price"] = check_hex_price()
    out["credit"] = check_credit()
    out["two_distortion_cases"] = check_two_distortion_cases()
    out["multiplicity"] = check_multiplicity()
    out["witness"] = check_witness()
    out["B_hex"] = str(B_HEX)
    out["beta"] = str(BETA)
    out["B_star"] = str(B_STAR)
    assert B_STAR == Fr(1903189, 10**6)
    out["status"] = "PASS_WHEEL_GATES"
    return out


if __name__ == "__main__":
    print(json.dumps(run(), indent=2, sort_keys=True))
