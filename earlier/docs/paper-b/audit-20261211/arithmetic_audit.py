"""Read-only, standard-library checks of quoted rational bills and constants.

Usage: python -B arithmetic_audit.py <certificates-directory>
Does not invoke certificate checkers or write to the input archive.
"""
import json
import sys
from decimal import Decimal, localcontext
from fractions import Fraction as F
from pathlib import Path

if not __debug__:
    raise RuntimeError("Enable assertions")
root = Path(sys.argv[1])
cert = root / "certificate"
j = json.loads((cert / "paper_b_split_wheel_candidate_20261116/verification/certificates/face_duals_20261115.json").read_text())
r = F("1.58731")

def upper_decimal(x, n=9):
    z = -(-x.numerator * 10**n // x.denominator)
    return f"{z // 10**n}.{z % 10**n:0{n}d}"

printed = {
    7: ("1.900522123", "1.885154452", [5]),
    8: ("1.862519740", "1.873009744", [6]),
    9: ("1.832563378", "1.822823521", [6]),
    10: ("1.832551132", "1.787078658", [6]),
    11: ("1.848560148", "1.893538210", [4, 6]),
}
for d, (quoted_g, quoted_f, shape) in printed.items():
    global_row = next(x for x in j["global_and_wheel_rows"] if x["name"] == f"global_contact_row_{d}")
    g = F(global_row["physical_area_upper"]) / (12-d)
    candidates = [(r*r*F(c["bill"])/(12-d), row["shape"], i)
                  for row in j["rows"] if row["degree"] == d and not(d == 7 and row["shape"] == [6])
                  for i,c in enumerate(row["cases"]) if not c["empty"]]
    f, found_shape, case = max(candidates)
    assert upper_decimal(g) == quoted_g and upper_decimal(f) == quoted_f and found_shape == shape
    print(f"baseline d={d}: global={quoted_g}, facial={quoted_f}, shape={shape}, case-index={case}; exact rational ceilings PASS")
    print(f"  global-rational={g}; facial-rational={f}")
cases = sum(len(row["cases"]) for row in j["rows"])
endpoints = sum(2*len(row["shape"]) for row in j["rows"] for c in row["cases"] if not c["empty"])
assert len(j["rows"]) == 35 and cases == 136 and endpoints == 652
print(f"census: facial rows={len(j['rows'])}, piece-products={cases}, endpoint-occurrences={endpoints}; PASS")
inherited = []
for row in j["rows"]:
    if row["degree"] != 11:
        continue
    for case in row["cases"]:
        if case["empty"]:
            continue
        if row["shape"] != [4, 6] or case["pieces"][0][2] == "curve":
            inherited.append(r*r*F(case["bill"]))
inherited += [F(row["physical_area_upper"]) for row in j["global_and_wheel_rows"]
              if row["name"] == "global_contact_row_11"]
assert upper_decimal(max(inherited), 12) == "1.857054381521"
assert max(inherited) < F("1.857055")
print("degree-eleven inherited alternatives: exact bill maximum ceiling=1.857054381521 < 1.857055; PASS")
beta, beta2 = F("0.0443915125"), F(189,4000)
assert F(2)*F(3,200)+F(2)*F(69,8000) == beta2 == F("0.04725")
assert F(6)*F(69,8000) == F("0.05175") > beta2 > beta
B=F("1.89035"); lo=F("4.06095864295503585394"); hi=F("4.06095864295503585395")
assert lo**3 * 13**2 > 22**3 and hi**3 < F(135,2)
assert B-F("1.890334771154") == F("0.000015228846")
assert B-F("1.890125000001") == F("0.000224999999")
print("beta2 identity, three-slot income, 13^(2/3)c_B>22, c_B^3<135/2, and both printed slacks: exact rational PASS (using receipt coefficient endpoints)")
# A separate Decimal Machin series gives a numerical cross-check only.
with localcontext() as ctx:
    ctx.prec = 85
    def atan(x):
        total=term=x; n=1
        while True:
            term *= -x*x
            add=term/Decimal(2*n+1)
            total += add
            if abs(add) < Decimal("1e-82"): return total
            n+=1
    pi=16*atan(Decimal(1)/5)-4*atan(Decimal(1)/239)
    c=(144*pi)**(Decimal(1)/3)/Decimal("1.89035")
    print("independent Decimal Machin c_B=", c)
    print("independent Decimal 13^(2/3)c_B=", Decimal(13)**(Decimal(2)/3)*c)
    print("independent Decimal 3*(5/2)^(1/3)=", 3*(Decimal(5)/2)**(Decimal(1)/3))
    assert Decimal(str(lo.numerator))/lo.denominator < c < Decimal(str(hi.numerator))/hi.denominator
    print("Decimal checks are numerical cross-checks, not replacement rigorous certificates.")
