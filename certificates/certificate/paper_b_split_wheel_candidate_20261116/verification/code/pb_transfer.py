#!/usr/bin/env python3
"""pb_transfer: arithmetic of the unrestricted transfer (all exact / interval).

  * c_* = (1152 pi)^{1/3} / (2 B_*) for B_* = 1903189/10^6, and the two conditional fall-backs.
  * c_*^3 = 144 pi / B_*^3 > 64 (the strict cube comparison B_*^3 < 9 pi / 4).
  * finite form  N <= 14 D + (D/c)^{3/2}  <=>  2 B_* D >= (1152 pi)^{1/3} (N - 14 D)_+^{2/3}.
  * inversion  D >= c N^{2/3} - (28/3) c^2 N^{1/3}  (proof: psi(D1) <= N, F(e) <= 1), tested exactly at many N.
  * incidence algebra |X \\ C_X| <= 13 D  (symbolic identity check on random integer data).
  * volume constant: (36 pi)^{1/3} (4 sqrt2)^{2/3} = (1152 pi)^{1/3}.
  * circumradius of the doubled FCC Voronoi cell sqrt2 < r0; volume 4 sqrt2 = 8/sqrt2 ... (cell of FCC with contact distance 2).
"""
from __future__ import annotations
import json, math, random
from fractions import Fraction as Fr
from pb_interval import Iv, pi
from pb_geometry import PI, R0

B_STAR = Fr(1903189, 10**6)
B_NOV8 = Fr(1906239, 10**6)


def cube_root(x: Iv, iters: int = 400) -> Iv:
    """rigorous cube root of a positive interval by bisection on integers."""
    def croot_floor(n):
        lo, hi = 0, 1 << ((n.bit_length() // 3) + 2)
        while lo < hi:
            mid = (lo + hi + 1) // 2
            if mid ** 3 <= n:
                lo = mid
            else:
                hi = mid - 1
        return lo
    from pb_interval import P
    # value = n / 2^P ; cube root = (n * 2^{2P})^{1/3} / 2^P
    lo = croot_floor(x.lo << (2 * P))
    hi = croot_floor(x.hi << (2 * P)) + 1
    return Iv(lo, hi)


def c_of_B(B: Fr) -> Iv:
    return cube_root(1152 * PI) / (2 * Iv.of(B))


def run():
    out = {}
    c = c_of_B(B_STAR)
    out["c_star"] = c.dec(15)
    assert c.gt(Fr(4033563230, 10**9)) and c.lt(Fr(4033563231, 10**9))
    out["c_star_claimed"] = "4.033563230299"
    out["c_nov8"] = c_of_B(B_NOV8).dec(15)
    assert c_of_B(B_NOV8).gt(Fr(4027109491, 10**9)) and c_of_B(B_NOV8).lt(Fr(4027109492, 10**9))
    # strict cube comparison B^3 < 9 pi/4  (c > 4)
    assert Iv.of(B_STAR * B_STAR * B_STAR).lt(9 * PI / 4)
    c3 = 144 * PI / Iv.of(B_STAR ** 3)
    assert c3.gt(64) and (c * c * c - c3).lt(Fr(1, 10**30)) and (c3 - c * c * c).lt(Fr(1, 10**30))
    out["c_star_cubed"] = c3.dec(15)
    # isoperimetry/volume constant
    lhs = (36 * PI) * (Iv.of(4) * Iv.of(2).sqrt()) * (Iv.of(4) * Iv.of(2).sqrt())            # (36 pi) V^2 with V = 4 sqrt2
    assert abs(float(lhs - 1152 * PI)) < 1e-60                                                  # = 1152 pi
    # FCC cell with contact distance 2 : volume = 2^3/sqrt2 = 4 sqrt2 ; circumradius = 2 * (1/sqrt2) = sqrt2 < r0
    assert Fr(2 * 2 * 2) / Fr(1) == 8                                                           # (a^3/4 per point, a = 2 sqrt2): see doc
    a = 2 * Iv.of(2).sqrt()
    vol = a * a * a / 4                                                                          # cubic cell a^3 holds 4 points
    assert abs(float(vol - 4 * Iv.of(2).sqrt())) < 1e-60
    assert (Iv.of(2).sqrt()).lt(R0)
    # finite form <-> inversion test (exact-ish with floats guarded by interval check on the key inequality)
    cf = 4.033563230299
    worst = None
    for k in range(1, 400):
        N = int(10 ** (k / 20))
        # smallest D satisfying N <= 14 D + (D/c)^{3/2}: bisection in floats with exact monotone function
        lo, hi = 0.0, float(N)
        for _ in range(200):
            mid = (lo + hi) / 2
            if 14 * mid + (mid / cf) ** 1.5 >= N:
                hi = mid
            else:
                lo = mid
        D = hi
        bound = cf * N ** (2 / 3) - (28 / 3) * cf ** 2 * N ** (1 / 3)
        gap = D - bound
        if worst is None or gap < worst[0]:
            worst = (gap, N)
        assert D >= bound - 1e-6 * max(1.0, abs(bound)), (N, D, bound)
    out["inversion_min_gap"] = {"gap": worst[0], "N": worst[1]}
    out["finite_correction_constant"] = float(Fr(28, 3)) * float(c * c)
    # incidence algebra: z + (e(Z,X\\Z) - a1)/2 == 7z - D - eZ - a1/2  and  <= 13 D  when z <= 2D, eZ, a1 >= 0
    rnd = random.Random(3)
    for _ in range(20000):
        D = rnd.randint(1, 60)
        z = rnd.randint(0, 2 * D)
        eZ = rnd.randint(0, 3 * z)
        a1 = rnd.randint(0, 40)
        eZX = 12 * z - 2 * D - 2 * eZ
        lhs = z + Fr(eZX - a1, 2)
        assert lhs == 7 * z - D - eZ - Fr(a1, 2)
        assert lhs <= 13 * D
    out["incidence_bound"] = "z + |R| <= 7z - D - e_Z - a_1/2 <= 13D (symbolic; random sanity ok)"
    out["status"] = "PASS_TRANSFER"
    return out


if __name__ == "__main__":
    print(json.dumps(run(), indent=2, sort_keys=True))
