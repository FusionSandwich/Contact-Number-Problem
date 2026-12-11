"""Independently verify actual-formula admission to the stored shared-budget duals.
No code generation, optimization, native grid, Lean build, or external dependencies.
"""
import hashlib
import itertools
import json
from fractions import Fraction as F
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent / "code"))
from pb_interval import Iv
import pb_geometry as g
from pb_rows import partitions, area_floor

ROOT = Path(__file__).resolve().parent
B = F("1.9026161")
BETA = F("0.04725")  # multi-distortion branch; single branch is checked separately


def require(ok, text):
    if not ok:
        raise RuntimeError(text)


def main():
    cp = ROOT / "certificates/face_duals_20261115.json"
    cert = json.loads(cp.read_text(encoding="utf-8"))
    coefficients = {key: tuple(F(x) for x in value)
                    for key, value in cert["coefficients"].items()}
    checks = 0
    for m in range(4, 8):
        for kind in ("affine", "curve"):
            a, c, k = coefficients[str((m, kind))]
            require(a >= g.GAM.upper() and k >= 0, "Slope/sign")
            if kind == "affine":
                actual_c = -(m - 2) * g.PI * (1 - g.GAM) + F(m, 2) * g.L0
                require(k == 0, "Affine root term")
            else:
                actual_c = -(m - 2) * g.PI * (1 - g.GAM) + g.LAM * m * g.T_ANG
                require(k <= g.LAM.lower(), "Curve multiplier")
            require(c >= actual_c.upper(), "Intercept does not enclose actual formula")
            checks += 1

    expected = {(d, shape) for d in range(7, 12)
                for defect in range(1, 5 if d == 11 else 4)
                for shape in partitions(defect)}
    found = {(r["degree"], tuple(r["shape"])) for r in cert["rows"]}
    require(expected == found and len(found) == len(cert["rows"]) == 35,
            "Missing/duplicate degree-shape row")
    endpoint_checks = 0
    case_checks = 0
    largest = F(0)
    for row in cert["rows"]:
        d, shape = row["degree"], tuple(row["shape"])
        budget = F(row["budget"])
        floors = list(map(F, row["floors"]))
        caps = list(map(F, row["caps"]))
        target = F(row["target"])
        n = len(shape)
        require(len(floors) == len(caps) == len(row['pieces']) == n,
                'Coordinate vectors do not match face shape')
        triangles = 2 * d - 4 - sum(m - 2 for m in shape)
        interior = max(0, d - sum(shape))
        actual_budget = 4 * g.PI - triangles * g.TMIN - interior * g.H_PAY
        require(budget >= actual_budget.upper(), "Actual budget does not fit")
        for m, floor, cap in zip(shape, floors, caps):
            require(0 <= floor <= area_floor(m).lower(), "Actual face floor mismatch")
            require(cap == budget - sum(floors) + floor, "Shared individual cap mismatch")
            require(cap < (4 * g.PI).lower(), "Area domain extends beyond sphere")
        pieces = [[(F(l), F(u), kind) for l, u, kind in p] for p in row["pieces"]]
        for i, pp in enumerate(pieces):
            require(pp and pp[0][0] == floors[i] and pp[-1][1] == caps[i],
                    "Piece endpoints omit actual domain")
            require(all(l <= u for l, u, _ in pp), "Reversed piece")
            require(all(pp[j][1] >= pp[j + 1][0] for j in range(len(pp) - 1)),
                    "Gap in piece coverage")
        combos = list(itertools.product(*pieces))
        require(len(combos) == len(row["cases"]), "Piece products missing")
        if (d, shape) != (7, (6,)):
            require(target == B * (12 - d), "Wrong common B")
        else:
            require(target == F("1.924585") * 5, "Wrong generic marked row")
        for combo, case in zip(combos, row["cases"]):
            case_checks += 1
            if case["empty"]:
                require(sum(p[0] for p in combo) > budget, "False empty product")
                continue
            recorded = [(F(l), F(u), kind) for l, u, kind in case["pieces"]]
            require(recorded == list(combo), "Case belongs to wrong piece product")
            q = F(case["q"])
            cs = list(map(F, case["intercepts"]))
            bill = F(case["bill"])
            require(q >= 0 and len(cs) == n, "Invalid shared multiplier")
            require(bill == q * budget + sum(cs), "Shared bill identity fails")
            require(g.R0 ** 2 * bill <= target, "Shared bill exceeds target")
            for m, (l, u, kind), c in zip(shape, combo, cs):
                a0, c0, k0 = coefficients[str((m, kind))]
                for A in (l, u):
                    free = a0 * Iv.of(A) + c0
                    if k0:
                        free = free - k0 * (Iv.of(A) * (4 * g.PI - A)).sqrt()
                    require(free.upper() <= 12, "Uncovered image-range endpoint")
                    # Actual epsilon and pi, directly enclosed; no emitter rounding reused.
                    phi = g.phi_upper(free)
                    require(phi.upper() <= q * A + c,
                            f"Unpaid actual endpoint {(d, shape, kind, A)}")
                    endpoint_checks += 1
            if (d, shape) != (7, (6,)):
                largest = max(largest, g.R0 ** 2 * bill / (12 - d))

    global_names = [r['name'] for r in cert['global_and_wheel_rows']]
    expected_global = {f'global_contact_row_{d}' for d in range(7, 12)} | {'marked_hexagon_contact_row'}
    require(len(global_names) == 6 and len(set(global_names)) == 6
            and set(global_names) == expected_global, 'Missing or duplicate global/marked row')
    for record in cert["global_and_wheel_rows"]:
        name = record["name"]
        v, paid, target = map(F, (record["free_area_cap"],
                                 record["physical_area_upper"], record["target"]))
        if name == "marked_hexagon_contact_row":
            actual_G = (4 * g.PI - 7 * g.CAP_R + 11 * g.L0
                        + g.lens_from_cos(F(11, 27)))
            require(target == 5 * B + BETA, "Marked budget mismatch")
        else:
            d = int(name.rsplit("_", 1)[1])
            e = 3 * d - (11 if d == 11 else 10)
            actual_G = 4 * g.PI - d * g.CAP_R + e * g.L0
            require(target == B * (12 - d), "Global degree mismatch")
        require(v >= actual_G.upper(), "Actual free area does not fit cap")
        require(g.R0 ** 2 * g.phi_upper(Iv.of(v)).upper() <= paid <= target,
                "Unpaid actual global/wheel row")

    Q = 2 * g.PI - (4 * g.PI * g.PI - 16 * g.T_ANG * g.T_ANG).sqrt()
    quad_free = g.GAM * Q - 2 * g.PI * (1 - g.GAM) + 2 * g.L0
    require((4 * g.PI - 14 * g.TMIN).lt(2 * g.PI),
            "D11 exceptional quadrilateral may be major")
    require(quad_free.lt(F("0.958834")) and g.CAP_R.gt(F("1.152985")),
            "Isolated cap contradiction fails")
    require((4 * g.PI - 7 * g.CAP_R + 12 * g.L0).lt(4 * g.PI),
            "Global exposure domain")
    receipt = {
        "status": "PASS_ACTUAL_FORMULA_TO_SCALAR_CERTIFICATES",
        "scope": "Ordinary analytical admission plus exact outward arithmetic; no Lean bridge claimed.",
        "source_certificate_sha256": hashlib.sha256(cp.read_bytes()).hexdigest(),
        "coefficient_checks": checks, "facial_rows": len(found),
        "piece_products": case_checks, "endpoint_checks_with_multiplicity": endpoint_checks,
        "global_and_marked_rows": len(cert["global_and_wheel_rows"]),
        "largest_nonmarked_facial_price_upper_fraction": str(largest),
        "disconnected_degree11_quad_free_interval": quad_free.dec(18),
        "isolated_cap_interval": g.CAP_R.dec(18),
        "B": str(B), "beta": str(BETA),
        "geometry_proof": "GRAPH_AND_FACE_ADMISSION.tex and triangle_quad/TRIANGLE_QUAD_PROOFS.tex",
        "geometry_inferred_from_scalar_pass": False
    }
    (ROOT / "certificates/actual_formula_admission_receipt.json").write_text(
        json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(receipt, indent=2))
    return receipt


if __name__ == "__main__":
    main()
