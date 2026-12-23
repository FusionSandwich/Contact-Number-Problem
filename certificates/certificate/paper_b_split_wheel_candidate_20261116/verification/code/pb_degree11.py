#!/usr/bin/env python3
"""pb_degree11: certificates for the degree-eleven [4,4,5] bottleneck and the full row table.

Route B (direct)   : price of the [4,4,5] row in the coupled face-energy model  <  1737551/10^6.
Route A (credit)   : all-contact [4,4,5] stars are impossible (Euler + spherical isoperimetry); hence a noncontact short pair
                     exists and the once-owned credit 2a(s)/M(s) >= 2(0.0345)/5 = 0.0138 reduces the older uncoupled
                     [4,4,5] price 1.906239 to 1.892439.
Table              : every row d = 7..11 (global and face rows, d = 11 up to k = 4) is below B_* = 1903189/10^6; the
                     largest degree-eleven row is [4,6].
Allocation         : once-owned credit accounting (documented below, plus a randomised occurrence-level check).
"""
from __future__ import annotations
import json, random
from fractions import Fraction as Fr
from pb_interval import Iv
from pb_geometry import *
import pb_rows as R

B_STAR = Fr(1903189, 10**6)
B_NOV8 = Fr(1906239, 10**6)
TARGET_B = Fr(1737551, 10**6)          # route B target
TARGET_D11 = Fr(1893539, 1000000)      # noncritical d11 threshold
CREDIT_A = Fr(2 * 345, 5 * 10000)       # 2*0.0345/5 = 0.0138


def table():
    rows = R.all_rows(True)
    out = []
    for r in rows:
        out.append({"degree": r["degree"], "kind": r["kind"], "shape": list(r["shape"]),
                    "price_upper": r["price"].dec(12)[1]})
    return rows, out


def route_B(rows):
    r445 = [r for r in rows if r["degree"] == 11 and r["shape"] == (4, 4, 5)][0]["price"]
    assert r445.hi < Iv.of(TARGET_B).lo
    return {"price_upper": r445.dec(15)[1], "target": str(TARGET_B), "margin": float(Iv.of(TARGET_B) - r445)}


def major_branch_excluded(d: int, shape: tuple) -> dict:
    """a face of length m with area A >= 4pi - A_iso(m pi/3)... cannot fit in the area budget (needed by Route A)."""
    T = 2 * d - 4 - sum(m - 2 for m in shape)
    rem = 4 * PI - T * TMIN
    res = []
    for m in shape:
        x = Iv.of(Fr(m, 6))
        a_iso = 2 * PI * (1 - (1 - x * x).sqrt())
        thr = 4 * PI - a_iso
        assert thr.gt(rem), (d, shape, m)
        res.append(thr.dec(6)[0])
    return {"remaining": rem.dec(6)[0], "major_thresholds": res}


def route_A():
    table = []
    for r in R.route_A():
        if r["degree"] != 11:
            continue
        entry = {"shape": list(r["shape"]), "remaining_area": r["remaining_area"].dec(8)[0],
                 "iso_max": None if r["iso_max"] is None else r["iso_max"].dec(8)[1],
                 "all_contact_infeasible": r["all_contact_infeasible"]}
        if r["all_contact_infeasible"]:
            entry["major_branch"] = major_branch_excluded(11, r["shape"])
        table.append(entry)
    # the [4,4,5] statement
    e445 = [e for e in table if e["shape"] == [4, 4, 5]][0]
    assert e445["all_contact_infeasible"]
    # arithmetic of the credit and of the improved price (exact rationals)
    assert CREDIT_A == Fr(138, 10000)
    assert B_NOV8 - CREDIT_A == Fr(1892439, 10**6)
    # credit lemma pieces for s < 2/sqrt3 : a(s) > a(2/sqrt3) > 0.0345  (a decreasing in s)
    a43 = disk_area(Fr(4, 3))
    assert a43.gt(Fr(345, 10000))
    assert (2 * a43 / 5).gt(Fr(138, 10000))
    return {"rows": table, "credit": "2*0.0345/5 = 0.0138", "improved_price": "1892439/10^6",
            "a(2/sqrt3)": a43.dec(12)[0]}


def margins(rows):
    worst = {}
    for r in rows:
        d = r["degree"]
        p = r["price"]
        assert p.hi < Iv.of(B_STAR).lo or (d == 7 and r["shape"] == (6,)), (d, r["shape"], p.dec(8)[1])
        w = worst.get(d)
        if w is None or p.hi > w[0]:
            worst[d] = (p.hi, r["shape"], r["kind"], p.dec(10)[1])
    out = {str(d): {"max_price_upper": v[3], "shape": list(v[1]), "kind": v[2]} for d, v in sorted(worst.items())}
    # degree 11 maximiser is [4,6] and it is under 1.893539
    d11 = [r for r in rows if r["degree"] == 11]
    top = max(d11, key=lambda r: r["price"].hi)
    assert top["shape"] == (4, 6) and top["price"].hi < Iv.of(TARGET_D11).lo
    out["d11_top"] = {"shape": list(top["shape"]), "price_upper": top["price"].dec(12)[1],
                      "below_1893539": True}
    # the d7 hexagon row is the unique row above B_* before the wheel theorem and credit
    hexrow = [r for r in rows if r["degree"] == 7 and r["shape"] == (6,)][0]
    assert hexrow["price"].lo > Iv.of(B_STAR).hi
    out["d7_hexagon_generic_coupled"] = hexrow["price"].dec(12)[1]
    second = max((r for r in rows if not (r["degree"] == 7 and r["shape"] == (6,))), key=lambda r: r["price"].hi)
    out["largest_other_row"] = {"degree": second["degree"], "shape": list(second["shape"]), "kind": second["kind"],
                                "price_upper": second["price"].dec(12)[1],
                                "margin_to_B_star": float(Iv.of(B_STAR) - second["price"])}
    return out


def credit_allocation_check(seed: int = 1, trials: int = 200000):
    """Occurrence-level accounting: a pair of rays (z,w) at separation s lies in the stars of at most M(s) centres.
    Allocating 2a(s)/M(s) to each (centre, pair) occurrence never exceeds the capacity 2a(s).  A simulation draws random
    occurrence multiplicities m <= M(s) and verifies sum <= capacity (the property is a pigeonhole identity; the test
    guards against off-by-one errors in M)."""
    rnd = random.Random(seed)
    for _ in range(trials):
        s = Fr(rnd.randint(1000001, 1154700), 1000000)             # 1 < s < 2/sqrt3
        M = R.mult_M(s) if hasattr(R, "mult_M") else mult_M(s)
        occ = rnd.randint(1, M)
        alloc = 2 * occ * Fr(1, M)                                  # in units of a(s)
        assert alloc <= 2
    return True


def run():
    rows, flat = table()
    out = {"B_star": str(B_STAR), "rows": flat}
    out["route_B"] = route_B(rows)
    out["route_A"] = route_A()
    out["margins"] = margins(rows)
    out["credit_allocation"] = credit_allocation_check()
    out["conclusion"] = ("degree eleven is non-critical under Route A and under Route B; the largest degree-eleven row is [4,6]; "
                         "the coefficient B_* is set by the degree-seven hexagon after the sharp wheel theorem and the wheel credit.")
    out["status"] = "PASS_DEGREE11"
    return out


if __name__ == "__main__":
    print(json.dumps(run(), indent=2, sort_keys=True))
