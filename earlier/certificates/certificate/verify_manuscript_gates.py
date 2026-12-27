"""Replay the short-graph area comparisons used in the manuscript."""
from fractions import Fraction
import json
from pathlib import Path
import sys


if not __debug__:
    raise RuntimeError("Exact gates require enabled assertions")

root = Path(sys.argv[1]).resolve()
sys.path.insert(0, str(root / "paper_b_split_wheel_candidate_20261116/verification/code"))

from pb_geometry import A_ISO, PI, R0, T_ANG, TMIN
from pb_interval import acos


def main():
    short_triangle_max = 3 * acos(Fraction(1, 4)) - PI
    small_quad = 2 * PI - (4 * PI * PI - 16 * T_ANG * T_ANG).sqrt()
    assert (6 * short_triangle_max + small_quad).lt(4 * PI)
    assert (6 * TMIN).gt(small_quad)
    assert (4 * short_triangle_max + 2 * small_quad).lt(4 * PI)
    assert (4 * TMIN + 2 * A_ISO).gt(small_quad)
    assert (2 * short_triangle_max + 3 * small_quad).lt(4 * PI)
    assert (2 * TMIN + 4 * A_ISO).gt(small_quad)
    print("PASS: six-star face area exclusions")

    # The replay first admits every bill against the actual formulas.
    # Sharpen the overall bound to the individual prices used by the transfer.
    cert_path = root / "paper_b_split_wheel_candidate_20261116/verification/certificates"
    certificate = json.loads((cert_path / "face_duals_20261115.json").read_text())
    caps = {degree: Fraction(price) for degree, price in enumerate(
        ("1.9026161", "1.873010", "1.832564", "1.832552", "1.893539"), start=7
    )}
    for row in certificate["rows"]:
        degree = row["degree"]
        if degree == 7 and row["shape"] == [6]:
            continue  # The marked hexagon uses the separate split-wheel replay.
        for case in row["cases"]:
            if not case["empty"]:
                price = R0**2 * Fraction(case["bill"]) / (12 - degree)
                assert price <= caps[degree], (degree, row["shape"], price)
    for row in certificate["global_and_wheel_rows"]:
        if row["name"] == "marked_hexagon_contact_row":
            continue
        degree = int(row["name"].rsplit("_", 1)[1])
        price = Fraction(row["physical_area_upper"]) / (12 - degree)
        assert price <= caps[degree], (degree, price)
    print("PASS: individual degree-seven through degree-eleven prices")


if __name__ == "__main__":
    main()
