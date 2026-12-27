#!/usr/bin/env python3
"""pb_rows: independent re-derivation of the degree 7..11 contact-only exposure prices.

Model (manuscript Section 4).  Fix d in 7..11 rays and a face type (m_1,...,m_k) of the
non-triangular faces of the short graph.  Euler gives T = 2d-4-sum(m_i-2) triangles and at least
I = max(0, d - sum m_i) interior vertices.  Triangles have area >= Tmin each and interior vertices
add the nonlinear payment h(eta), so the non-triangular faces share

    Abar = 4 pi - T*Tmin - I*h(eta).

A face of length m and area A has radius-R free area

    f <= F_m(A) = gam*A - (m-2)*pi*(1-gam) + lam*(m*t - max(m*s, sqrt(A(4pi-A)))),     (coupling lemma)

(for m >= 6 the max is m*s and F_m is the affine bound gam*A-(m-2)pi(1-gam)+m*L0/2), and its alpha-hole
has area <= Phi(f).  The row value is   r0^2 * max sum_i Phi(F_{m_i}(A_i)) / (12-d)
over A_i >= floor_i, sum A_i <= Abar.  The maximum is found *exactly* by piecewise-convexity:
each Psi_m = Phi o F_m is convex on [floor,kink] and on [kink,cap]; on every piece-product polytope the
maximum of a convex function is at a vertex.  All vertex evaluations use outward-rounded intervals.
"""
from __future__ import annotations
import itertools, json, sys
from fractions import Fraction as Fr
from pb_interval import Iv, pi, imax, imin
from pb_geometry import *

PI4 = 4 * PI


def kink_area(m: int) -> Iv:
    """A0(m) = 2pi - sqrt(4pi^2 - (m s)^2): the area where sqrt(A(4pi-A)) = m*s  (m <= 5)."""
    ms = m * S_ANG
    return 2 * PI - (4 * PI * PI - ms * ms).sqrt()


def F_face(m: int, A: Iv, coupled: bool = True) -> Iv:
    """Upper bound for the radius-R free area of a face of length m and area A (A treated as a point; call with hi)."""
    base = GAM * A - (m - 2) * PI * (1 - GAM)
    if (not coupled) or m >= 6:
        return base + Fr(m, 2) * L0
    P = imax(m * S_ANG, (A * (PI4 - A)).sqrt())
    return base + LAM * (m * T_ANG - P)


def area_floor(m: int) -> Iv:
    """Physical lower bound for the area of a face of length m: f>=0 and f <= gam A-(m-2)pi(1-gam)+mL0/2,
    plus the quadrilateral floor 2*A_iso (Lemma 4.5)."""
    fl = ((m - 2) * PI * (1 - GAM) - Fr(m, 2) * L0) / GAM
    if m == 4:
        fl = imax(fl, Q_FLOOR)
    return imax(fl, Iv(0))


def possibly_within(x: Iv, lo: Iv, hi: Iv) -> bool:
    return not (x.hi < lo.lo or x.lo > hi.hi)


def row_value(d: int, shape: tuple, coupled: bool = True, detail: bool = False):
    """Upper bound (Iv) for r0^2 * max sum Phi(F)/(12-d); returns (Iv, argmax description)."""
    T = 2 * d - 4 - sum(m - 2 for m in shape)
    I = max(0, d - sum(shape))
    Abar = PI4 - T * TMIN - I * H_PAY
    k = len(shape)
    floors = [area_floor(m) for m in shape]
    sf = Iv(0)
    for f in floors:
        sf = sf + f
    if sf.lo > Abar.hi:
        raise ArithmeticError(f"row {d},{shape}: floors exceed budget (empty row, bound would be vacuous)")
    caps = [Abar - (sf - floors[i]) for i in range(k)]
    # piece structure per face
    pieces = []
    for i, m in enumerate(shape):
        if m <= 5 and coupled:
            kk = kink_area(m)
            assert (caps[i]).hi < (PI4 - kk).lo, "major branch of F_m not covered"  # F has only 2 pieces on [floor,cap]
            ps = []
            if floors[i].lo < kk.hi:
                ps.append((floors[i], imin(kk, caps[i])))
            if caps[i].hi > kk.lo:
                ps.append((imax(floors[i], kk), caps[i]))
            pieces.append(ps)
        else:
            pieces.append([(floors[i], caps[i])])
    best = Iv(0)
    arg = None
    for combo in itertools.product(*pieces):
        los = [c[0] for c in combo]
        his = [c[1] for c in combo]
        # vertices: all coords at a bound except one, which is Abar - sum(others)
        for free in range(k):
            others = [j for j in range(k) if j != free]
            for bits in itertools.product((0, 1), repeat=k - 1):
                pt = [None] * k
                tot = Iv(0)
                for j, b in zip(others, bits):
                    pt[j] = his[j] if b else los[j]
                    tot = tot + pt[j]
                pt[free] = Abar - tot
                if not possibly_within(pt[free], los[free], his[free]):
                    continue
                # evaluate at upper corner of every coordinate (G increasing in each A_i)
                val = Iv(0)
                for j in range(k):
                    Aj = Iv(pt[j].hi, pt[j].hi)
                    val = val + phi_upper(F_face(shape[j], Aj, coupled))
                if val.hi > best.hi:
                    best = val
                    arg = [float(p) for p in pt]
    # also the "budget not exhausted" vertices are dominated because every Psi is increasing
    price = R0IV * R0IV * best / (12 - d)
    return (price, arg) if detail else price


def global_row(d: int) -> Iv:
    """No face information: e <= 3d-10 short edges (3d-11 when d = 11) so G_R <= 4pi - d C_R + e L0."""
    e = 3 * d - (11 if d == 11 else 10)
    G = PI4 - d * CAP_R + e * L0
    return R0IV * R0IV * phi_upper(G) / (12 - d)


def partitions(defect: int, min_part: int = 1):
    if defect == 0:
        yield ()
        return
    for k in range(min_part, defect + 1):
        for rest in partitions(defect - k, k):
            yield (k + 3,) + rest


def all_rows(coupled: bool = True):
    rows = []
    for d in range(7, 12):
        rows.append({"degree": d, "shape": (), "kind": "global", "price": global_row(d)})
        kmax = 4 if d == 11 else 3
        for k in range(1, kmax + 1):
            for shape in partitions(k):
                rows.append({"degree": d, "shape": shape, "kind": "face",
                             "price": row_value(d, shape, coupled)})
    return rows


def route_A():
    """All-contact infeasibility (Route A): if every short edge were a unit contact, every triangle would be
    equilateral (area Tmin) and a face of length m would have perimeter m*pi/3, so by spherical isoperimetry
    its area is <= A_iso(m pi/3) = 2 pi (1 - sqrt(1 - (m/6)^2)).  Compare sum with the area 4pi - T Tmin that is
    forced to be spent on the non-triangular faces."""
    out = []
    for d in range(7, 12):
        kmax = 4 if d == 11 else 3
        for k in range(1, kmax + 1):
            for shape in partitions(k):
                T = 2 * d - 4 - sum(m - 2 for m in shape)
                rem = PI4 - T * TMIN
                iso = Iv(0)
                ok = True
                for m in shape:
                    if m > 6:
                        ok = False
                        break
                    x = Iv.of(Fr(m, 6))
                    iso = iso + 2 * PI * (1 - (1 - x * x).sqrt())
                if not ok or m == 6:
                    # hexagon (m=6) is a hemisphere at perimeter 2pi; m>=7 has no isoperimetric cap
                    pass
                if all(m <= 6 for m in shape):
                    iso = Iv(0)
                    for m in shape:
                        x = Iv.of(Fr(m, 6))
                        iso = iso + 2 * PI * (1 - (1 - x * x).sqrt())
                    contradiction = bool(iso.hi < rem.lo)
                else:
                    iso = None
                    contradiction = False
                out.append({"degree": d, "shape": shape, "remaining_area": rem, "iso_max": iso,
                            "all_contact_infeasible": contradiction})
    return out


if __name__ == "__main__":
    print("== coupled model (all faces use the perimeter-lens coupling) ==")
    rows = all_rows(True)
    for r in sorted(rows, key=lambda r: (r["degree"], -float(r["price"]))):
        print(r["degree"], r["kind"], r["shape"], r["price"].dec(10)[1])
    print("== Route A table (d=11 rows with k=4 etc.) ==")
    for r in route_A():
        if r["degree"] == 11:
            print(r["degree"], r["shape"], "remaining", r["remaining_area"].dec(6)[0],
                  "iso", (r["iso_max"].dec(6)[1] if r["iso_max"] else None),
                  "ALL-CONTACT INFEASIBLE" if r["all_contact_infeasible"] else "-")
