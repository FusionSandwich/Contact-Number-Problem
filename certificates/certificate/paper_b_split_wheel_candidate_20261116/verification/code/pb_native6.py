#!/usr/bin/env python3
"""pb_native6: independent exact certificate for the protected native six-shell input.

Claim certified.  Put r0 = 158731/100000.  For every six-element subset S of the twelve rays of the
FCC star (permutations of (+-1,+-1,0)/sqrt2) and of the HCP star (hexagon + two parallel triangular layers at
height +-sqrt(2/3), layers in the *same* azimuth = ABA stacking), the area of the part of the unit sphere NOT
covered by the caps {w : <u,w> >= 1/r0}, u in S, satisfies

        r0^2 * area / 6  <  1811/1000 .

Method (independent of the earlier replays):
  * Each of the six cube faces is cut into n x n closed squares in the gnomonic coordinates q = (n, x, y), |x|,|y| <= n.
  * A cap {w: <u,w> >= |w|/r0} is the intersection of the unit sphere with a CONVEX CONE, so a square is covered
    by that cap as soon as its four corners are (the square is the convex hull of its corners in the face plane).
    The corner test is r0^2 <u,q>^2 >= |q|^2 together with <u,q> >= 0; <u,q> is enclosed by integer interval
    arithmetic from outward-rounded dyadic enclosures of the ray coordinates.  A failed test only means "not proved".
  * Each square gets a 12-bit mask of the rays whose cap provably covers it.  The uncovered area of S is at most the
    sum of the upper area bounds 4n/D_min^{3/2} of the squares whose mask avoids S (computed by interval arithmetic,
    rounded up), evaluated for all 924 subsets by the exact subset-zeta transform.
  * Everything is exact integer / outward interval arithmetic.  No floating point, no symmetry reduction, no receipts
    from other packages.
"""
from __future__ import annotations
import json, sys, itertools, hashlib, time
from fractions import Fraction as Fr
from math import isqrt
from pb_interval import Iv, P as PBITS, ONE

R0N, R0D = 158731, 100000
THRESH = Fr(1811, 1000)
SC = 80                               # dyadic scale for ray-coordinate enclosures (2^-80)


# ----------------------------------------------------------------------------------------------------------------
# exact stars: coordinates c * sqrt(rad) with one radicand per axis
# ----------------------------------------------------------------------------------------------------------------
def fcc_star():
    rays = []
    for i in range(3):
        for j in range(i + 1, 3):
            for si in (1, -1):
                for sj in (1, -1):
                    c = [Fr(0)] * 3
                    c[i], c[j] = Fr(si, 2), Fr(sj, 2)          # (+-1/2) * sqrt2 = +-1/sqrt2
                    rays.append(tuple(c))
    return rays, (2, 2, 2)


def hcp_star():
    rays = []
    for k in range(6):                                            # (cos k pi/3, sin k pi/3, 0)
        cx = [Fr(1), Fr(1, 2), Fr(-1, 2), Fr(-1), Fr(-1, 2), Fr(1, 2)][k]
        cy = [Fr(0), Fr(1, 2), Fr(1, 2), Fr(0), Fr(-1, 2), Fr(-1, 2)][k]     # y = cy * sqrt3
        rays.append((cx, cy, Fr(0)))
    upper = [(Fr(1, 2), Fr(1, 6), Fr(1, 3)), (Fr(-1, 2), Fr(1, 6), Fr(1, 3)), (Fr(0), Fr(-1, 3), Fr(1, 3))]   # z = (1/3) sqrt6 = sqrt(2/3)
    for (a, b, c) in upper:
        rays.append((a, b, c))
    for (a, b, c) in upper:
        rays.append((a, b, -c))                                   # same azimuth below  (ABA)
    return rays, (1, 3, 6)


def exact_gram_check(rays, rad):
    """Gram entries are sum_a c_a c'_a * rad_a (axis radicands are constant, so every product is rational)."""
    g = [[sum(r[a] * s[a] * rad[a] for a in range(3)) for s in rays] for r in rays]
    for i in range(12):
        assert g[i][i] == 1, (i, g[i][i])
        for j in range(12):
            if i != j:
                assert g[i][j] <= Fr(1, 2), (i, j, g[i][j])
    contacts = [sum(1 for j in range(12) if j != i and g[i][j] == Fr(1, 2)) for i in range(12)]
    assert contacts == [4] * 12, contacts
    return g, contacts


def enclose_coords(rays, rad):
    """integer enclosures [lo, hi] (units 2^-SC) of every coordinate c*sqrt(rad)."""
    out = []
    for r in rays:
        row = []
        for a in range(3):
            if r[a] == 0:
                row.append((0, 0))
                continue
            s = Iv.of(rad[a]).sqrt()                                  # enclosure of sqrt(rad) at 2^-PBITS
            c = Iv.of(r[a])
            v = c * s
            lo = (v.lo >> (PBITS - SC))
            hi = -((-v.hi) >> (PBITS - SC))
            row.append((lo, hi))
        out.append(row)
    return out


# ----------------------------------------------------------------------------------------------------------------
def corner_masks(enc, n):
    """12-bit coverage mask for every corner of the cube-face grid.  returns dict face -> 2D list of ints."""
    masks = {}
    r2n = R0N * R0N
    r2d = R0D * R0D
    for axis in range(3):
        for sign in (1, -1):
            other = [a for a in range(3) if a != axis]
            grid = []
            for i in range(n + 1):
                row = []
                x = 2 * i - n
                for j in range(n + 1):
                    y = 2 * j - n
                    q = [0, 0, 0]
                    q[axis], q[other[0]], q[other[1]] = sign * n, x, y
                    qq = q[0] * q[0] + q[1] * q[1] + q[2] * q[2]
                    m = 0
                    for k, r in enumerate(enc):
                        L = 0
                        for a in range(3):
                            lo, hi = r[a]
                            L += min(lo * q[a], hi * q[a])           # lower bound of 2^SC <u,q>
                        if L > 0 and r2n * L * L >= r2d * (qq << (2 * SC)):
                            m |= 1 << k
                    row.append(m)
                grid.append(row)
            masks[(axis, sign)] = grid
    return masks


def area_upper_fixed(n, imin_sq, jmin_sq):
    """integer upper bound (units 2^-PBITS) of the sphere area of a cell: 4 n / D_min^{3/2}."""
    D = n * n + imin_sq + jmin_sq
    d32 = Iv.of(D) * Iv.of(D).sqrt()
    a = 4 * Iv.of(n) / d32
    return a.hi


def min_sq(lo, hi):
    """min of x^2 over [lo, hi]."""
    if lo <= 0 <= hi:
        return 0
    return min(lo * lo, hi * hi)


def run_star(name, rays, rad, n):
    g, contacts = exact_gram_check(rays, rad)
    enc = enclose_coords(rays, rad)
    masks = corner_masks(enc, n)
    weight = [0] * 4096
    total_area_fixed = 0
    for key, grid in masks.items():
        for i in range(n):
            xlo, xhi = 2 * i - n, 2 * i + 2 - n
            for j in range(n):
                ylo, yhi = 2 * j - n, 2 * j + 2 - n
                m = grid[i][j] & grid[i + 1][j] & grid[i][j + 1] & grid[i + 1][j + 1]
                a = area_upper_fixed(n, min_sq(xlo, xhi), min_sq(ylo, yhi))
                weight[m] += a
                total_area_fixed += a
    # subset-zeta transform: zeta[T] = sum_{M subset T} weight[M]
    zeta = list(weight)
    for b in range(12):
        for T in range(4096):
            if T >> b & 1:
                zeta[T] += zeta[T ^ (1 << b)]
    best = None
    for S in itertools.combinations(range(12), 6):
        smask = sum(1 << k for k in S)
        comp = 4095 ^ smask
        unc = zeta[comp]
        if best is None or unc > best[0]:
            best = (unc, S)
    unc, S = best
    # direct recomputation of the maximiser from the bins
    smask = sum(1 << k for k in S)
    direct = sum(w for M, w in enumerate(weight) if M & smask == 0)
    assert direct == unc
    area_upper = Fr(unc, ONE)
    price = Fr(R0N * R0N, R0D * R0D) * area_upper / 6
    total_area = Fr(total_area_fixed, ONE)
    four_pi = 4 * __import__("pb_interval").pi()
    assert total_area >= four_pi.lower()                              # the cells' upper areas must cover 4 pi
    ok = price < THRESH
    return {"star": name, "n": n, "cells": 6 * n * n, "subsets": 924, "maximiser": list(S),
            "uncovered_area_upper": float(area_upper), "price_upper": float(price),
            "price_upper_decimal": f"{(price.numerator * 10**18 + price.denominator - 1) // price.denominator / 10**18:.18f}",
            "area_in_cells_with_empty_mask": float(Fr(weight[0], ONE)),
            "total_cell_area_upper": float(total_area), "four_pi": float(four_pi.lower()),
            "below_1811_over_1000": ok,
            "ray_contact_counts": contacts}


def run(n: int = 128):
    t0 = time.time()
    out = {"grid_n": n, "r0": f"{R0N}/{R0D}", "threshold": "1811/1000"}
    for name, (rays, rad) in (("FCC", fcc_star()), ("HCP", hcp_star())):
        out[name] = run_star(name, rays, rad, n)
    out["status"] = "PASS_NATIVE_SIX" if all(out[k]["below_1811_over_1000"] for k in ("FCC", "HCP")) else "FAIL"
    return out


if __name__ == "__main__":
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 128
    print(json.dumps(run(n), indent=2, sort_keys=True))
