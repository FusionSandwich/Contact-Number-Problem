"""Exact, fail-closed n=64 native-six receipt; existing Python stdlib only.

Reuses the audited coordinate enclosure, corner and area functions. Retains exact
integer maxima in the receipt instead of converting the decisive values to floats.
No search, package acquisition, Lean build or remote computation is performed.
"""
from pathlib import Path
from fractions import Fraction as F
import hashlib
import itertools
import json
import sys

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT / "code"))
import pb_native6 as native
from pb_interval import ONE


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def ceiling_decimal(value, places=12):
    scale = 10 ** places
    n = (value.numerator * scale + value.denominator - 1) // value.denominator
    return f"{n // scale}.{n % scale:0{places}d}"


def exact_star(name, rays, rad):
    n = 64
    native.exact_gram_check(rays, rad)
    enc = native.enclose_coords(rays, rad)
    masks = native.corner_masks(enc, n)
    require(set(masks) == {(a,s) for a in range(3) for s in (1,-1)}, "Missing cube face")
    weights = [0] * 4096
    cells = 0
    for grid in masks.values():
        require(len(grid) == n+1 and all(len(row) == n+1 for row in grid), "Wrong grid dimensions")
        for i in range(n):
            for j in range(n):
                mask = grid[i][j] & grid[i+1][j] & grid[i][j+1] & grid[i+1][j+1]
                require(0 <= mask < 4096, "Invalid coverage mask")
                bound = native.area_upper_fixed(n, native.min_sq(2*i-n,2*i+2-n),
                                               native.min_sq(2*j-n,2*j+2-n))
                require(bound > 0, "Invalid cell area bound")
                weights[mask] += bound
                cells += 1
    require(cells == 24576, "Missing projected cell")
    zeta = list(weights)
    for bit in range(12):
        for mask in range(4096):
            if mask & (1 << bit):
                zeta[mask] += zeta[mask ^ (1 << bit)]
    best, best_subset, subsets = -1, None, 0
    r2 = F(native.R0N, native.R0D) ** 2
    for subset in itertools.combinations(range(12), 6):
        selected = sum(1 << k for k in subset)
        uncovered = zeta[4095 ^ selected]
        require(r2 * F(uncovered, 6*ONE) < F(1811,1000), "Native-six threshold failed")
        if uncovered > best:
            best, best_subset = uncovered, subset
        subsets += 1
    require(subsets == 924, "Incomplete six-subset enumeration")
    selected = sum(1 << k for k in best_subset)
    require(best == sum(w for mask,w in enumerate(weights) if mask & selected == 0),
            "Subset-zeta maximum disagrees with direct bins")
    price = r2 * F(best, 6*ONE)
    # This grid bound cannot certify the smaller target; this is not a lower
    # bound on the actual geometric price, which the grid only bounds above.
    require(not (price < F(17,10)), "Unsupported-target control unexpectedly passed")
    return {"star":name, "grid_n":n, "cells":cells, "subsets":subsets,
            "maximiser":list(best_subset), "uncovered_fixed_integer":str(best),
            "dyadic_scale_exponent":256, "price_upper_fraction":str(price),
            "price_upper_decimal_outward":ceiling_decimal(price),
            "threshold":"1811/1000", "exact_threshold_pass":True,
            "below_grid_bound_17_over_10_rejected":True}


def main():
    results = []
    for name, (rays,rad) in [("FCC",native.fcc_star()),("HCP",native.hcp_star())]:
        results.append(exact_star(name,rays,rad))
    rays,rad=native.fcc_star()
    corrupted=list(rays)
    corrupted[0]=(F(0),F(0),F(0))
    rejected=False
    try:
        native.exact_gram_check(corrupted,rad)
    except AssertionError:
        rejected=True
    require(rejected, "Malformed native ray was accepted")
    report={"status":"PASS_EXACT_NATIVE_SIX", "grid_n":64, "results":results,
            "malformed_ray_rejected":True,
            "source_sha256":{p.relative_to(ROOT).as_posix():hashlib.sha256(p.read_bytes()).hexdigest()
                             for p in [Path(__file__), ROOT/'code/pb_native6.py',ROOT/'code/pb_interval.py']},
            "scope":"Exact geometric-grid certificate; analytical coverage argument remains in manuscript"}
    (ROOT/'certificates/native6_exact_referee_receipt.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps({"status":report["status"],"bounds":[[r['star'],r['price_upper_decimal_outward']] for r in results]},indent=2))


if __name__ == '__main__':
    main()
