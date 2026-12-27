"""Recombine the strongest checked Paper B scalar candidate, conditionally.

PR #1886, commit 376d25b5f2c011f6d8bba97a6c6cb15ed6c7ed77, sharpens
the one-distortion credit to >0.0443915125. Use that rational floor with
the actual interval hexagon price, and check every other #1891 row against
the SAME new B. No short-face, shell-recognition or disk-allocation premise
is discharged here. This is not a sharp or unconditional theorem certificate.
"""
from fractions import Fraction as Fr
import json

from pb_interval import Iv
from pb_geometry import PI, CAP_R, L0, R0IV, disk_area, phi_upper, lens_from_cos
from pb_rows import all_rows
from pb_transfer import c_of_B
from pb_wheel import check_credit, check_two_distortion_cases, check_multiplicity

B_BEST = Fr(19031878, 10**7)
BETA_BEST = Fr(443915125, 10**10)


def run():
    # Preserve all source wheel checks, including the full two-distortion cases.
    check_credit()
    check_two_distortion_cases()
    check_multiplicity()
    # One, two and at least three distortions: the latter two conservative
    # floors were proved by the original wheel comparison; they exceed beta.
    credit_one = disk_area(Fr(32, 27))/2
    assert credit_one.gt(BETA_BEST)
    assert Fr(3, 100)+Fr(1725, 100000) > BETA_BEST
    assert 3*Fr(1725, 100000) > BETA_BEST
    G = 4*PI-7*CAP_R+11*L0+lens_from_cos(Fr(11, 27))
    price = R0IV*R0IV*phi_upper(G)/5
    effective = price-Iv.of(BETA_BEST)/5
    assert effective.lt(B_BEST)
    rows = all_rows()
    other = [r for r in rows if not (r['degree'] == 7 and r['shape'] == (6,))]
    assert all(r['price'].lt(B_BEST) for r in other)
    assert Fr(1811, 1000) < B_BEST  # native-six certificate's existing threshold
    c = c_of_B(B_BEST)
    assert c.gt(Fr(4033565773, 10**9)) and c.lt(Fr(4033565774, 10**9))
    return {
        'status': 'PASS_CONDITIONAL_BEST',
        'proof_status': 'conditional_on_imported_geometry',
        'B': str(B_BEST), 'beta': str(BETA_BEST),
        'credit_one_lower': credit_one.dec(18)[0],
        'hex_contact_price_upper': price.dec(18)[1],
        'effective_hex_price_upper': effective.dec(18)[1],
        'other_rows_checked': len(other),
        'largest_other_price_upper': max(other, key=lambda r: r['price'].hi)['price'].dec(18)[1],
        'coefficient_interval': c.dec(18),
    }


if __name__ == '__main__':
    print(json.dumps(run(), indent=2, sort_keys=True))
