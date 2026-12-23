#!/usr/bin/env python3
"""pb_geometry: constants and elementary spherical-geometry functions for Paper B.

Everything is an outward-rounded interval (pb_interval.Iv) or an exact Fraction.
Normalisation (as in the PR #115/#157/#646 chain): the packing is doubled, contact
directions are unit vectors u_i with <u_i,u_j> <= 1/2, and

    s   = pi/3                  (smallest angle between two rays)
    t   = arccos(1/3) = 2R      (short-edge threshold)
    R   = arccos(sqrt(2/3))     (cap radius used for the free-area bookkeeping)
    gam = cos R = sqrt(2/3)
    r0  = 158731/100000         (enlargement radius)
    alp = arccos(1/r0)          (cap radius for the real exposure)
    eps = alp - R               (> 0)
"""
from __future__ import annotations
from fractions import Fraction as Fr
from pb_interval import Iv, pi, acos, acos_any, atan, imax, imin

PI = pi()
HALF_PI = PI / 2
R0 = Fr(158731, 100000)
R0IV = Iv.of(R0)
GAM = Iv.of(Fr(2, 3)).sqrt()
S_ANG = PI / 3                       # s
T_ANG = acos(Fr(1, 3))               # t  = arccos(1/3)
R_CAP = acos(GAM)                    # R
ALP = acos(1 / R0)                   # alpha  (1/r0 rational)
EPS = ALP - R_CAP
CAP_R = 2 * PI * (1 - GAM)           # area of one radius-R cap
TMIN = 3 * T_ANG - PI                # area of the equilateral short triangle
ETA = 2 * PI - 5 * T_ANG             # angular excess at an interior vertex
L0 = 2 * PI / 3 - 4 * GAM * R_CAP    # lens area at s = pi/3 (two radius-R caps)
LAM = L0 / (2 * (T_ANG - S_ANG))     # chord slope  L0/(2(t-s))

_CA = Iv.of(1 / R0)                                  # cos(alpha), rational
_SA = Iv.of(1 - (1 / R0) ** 2).sqrt()                # sin(alpha)
_SR = Iv.of(Fr(1, 3)).sqrt()                         # sin(R)
COS_EPS = _CA * GAM + _SA * _SR                      # cos(alpha-R)
SIN_EPS = _SA * GAM - _CA * _SR                      # sin(alpha-R)
F0 = 2 * PI * (1 - COS_EPS)          # Phi(f)=0 for f <= F0
H_PAY = 2 * atan(14 * Iv.of(2).sqrt() / 65) - TMIN   # nonlinear triangle payment h(eta)

# quadrilateral area floor  2*A_iso ,  A_iso = A(s,s,t)
A_ISO = acos(Fr(1, 9)) + 2 * acos(1 / Iv.of(6).sqrt()) - PI
Q_FLOOR = 2 * A_ISO


def lens_from_cos(c) -> Iv:
    """Area of the intersection of two radius-R caps whose centres have <u,v> = c
    (1/3 < c <= 1/2 is the short range).  Derivation in the manuscript, Lemma 3.4:
        cos(delta) = tan(ell/2)/tan(R),  cos(beta) = -cos^2 delta + sin^2 delta * c,
        L = 2*pi - 2*beta - 4*delta*cos(R).
    """
    c = Iv.of(c)
    cd2 = 2 * (1 - c) / (1 + c)                # cos^2(delta)  (tan R = 1/sqrt 2)
    cd = cd2.sqrt()
    delta = acos(cd)
    cb = -cd2 + (1 - cd2) * c
    beta = acos_any(cb)
    return 2 * PI - 2 * beta - 4 * delta * GAM


def phi_upper(f: Iv) -> Iv:
    """Upper bound for Phi(f) = area of the largest alpha-hole whose eps-neighbourhood has area <= f.

    Phi(f) = 0 on [0, F0];  Phi(f) = 2pi - (2pi - f) cos(eps) - sqrt(f(4pi - f)) sin(eps) afterwards.
    Phi is increasing, convex and C^1, so Phi(f) <= value at the upper endpoint of f.
    """
    f = Iv.of(f)
    if f.hi <= F0.lo:
        return Iv(0)
    fh = Iv(f.hi, f.hi)
    if fh.hi >= (4 * PI).lo:
        raise ArithmeticError("free area reaches 4*pi")
    v = 2 * PI - (2 * PI - fh) * COS_EPS - (fh * (4 * PI - fh)).sqrt() * SIN_EPS
    return imax(v, Iv(0))


def disk_area(s2) -> Iv:
    """a(s) = 2 pi r0^2 [ 1 - (s + sqrt((4-s^2)(r0^2-1)))/(2 r0) ]  as a function of s^2 (rational/Iv)."""
    s2 = Iv.of(s2)
    s = s2.sqrt()
    r2 = R0IV * R0IV
    inner = (s + ((4 - s2) * (r2 - 1)).sqrt()) / (2 * R0IV)
    return 2 * PI * r2 * (1 - inner)


def disk_area_s(s) -> Iv:
    """a(s) for s given directly (rational or Iv)."""
    s = Iv.of(s)
    r2 = R0IV * R0IV
    inner = (s + ((4 - s * s) * (r2 - 1)).sqrt()) / (2 * R0IV)
    return 2 * PI * r2 * (1 - inner)


def mult_M(s_lo: Fr) -> int:
    """Maximum number of common contact neighbours of a pair at separation >= s_lo (s_lo>1) .
    5 if s_lo<16/15 else 4 (pigeonhole on the common circle; proof in manuscript Lemma 5.3)."""
    return 5 if s_lo < Fr(16, 15) else 4


if __name__ == "__main__":
    print("t =", T_ANG.dec(25))
    print("R =", R_CAP.dec(25))
    print("L0 =", L0.dec(25))
    print("eps =", EPS.dec(25))
    print("Tmin =", TMIN.dec(25))
    print("eta =", ETA.dec(25))
    print("h(eta) =", H_PAY.dec(25))
    print("2Aiso =", Q_FLOOR.dec(25))
    print("F0 =", F0.dec(25))
    # lens at c=1/2 equals L0
    d = lens_from_cos(Fr(1, 2)) - L0
    print("lens(1/2)-L0 =", float(d))
    print("lens(11/27) =", lens_from_cos(Fr(11, 27)).dec(25))
    print("a(sqrt(32/27)) =", disk_area(Fr(32, 27)).dec(15))
