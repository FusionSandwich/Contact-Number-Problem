"""Exact finite gates for WHEEL_PROOF.md; stdlib only, no geometry admission.

The classical pi enclosures are explicit mathematical inputs. Taylor cosine
envelopes are justified in the proof. No floating-point values are used.
"""
from fractions import Fraction as F
import json
from pathlib import Path


def require(condition, name):
    if not condition:
        raise ValueError(name)


def c6(x):
    return 1-x*x/2+x**4/24-x**6/720


def c8(x):
    return c6(x)+x**8/40320


def run():
    gates = []

    def check(condition, name):
        require(condition, name)
        gates.append(name)

    # C6 <= cos <= C8, obtained by repeated integrations of cos <= 1.
    check(c6(F('1.23')) > F(1, 3), 'theta_lower')
    check(c8(F('1.232')) < F(1, 3), 'theta_upper')
    check(c6(F('1.4')) > F(1, 6), 'weak_rim_angle_lower')
    check(c8(F('1.46')) < F(1, 9), 'largest_rim_angle_upper')
    check(0 < c8(F('1.172')) and c8(F('1.172'))**2 < F(5, 33),
          'spoke_normal_angle_upper')
    check(0 < c8(F('1.389')) and c8(F('1.389'))**2 < F(49, 1485),
          'spoke_rim_angle_upper')
    pi_lo, pi_hi = F('3.14'), F(22, 7)
    check(5*F('1.232') < 2*pi_lo, 'all_rims_contact_cannot_close')
    check(3*F('1.23')+2*F('1.4') > 2*pi_hi, 'two_weak_rims_cannot_close')
    check(3*F('1.232')+F('1.172')+F('1.389') < 2*pi_lo,
          'incident_weak_spoke_rim_cannot_close')
    check(2*F('1.232')+F('1.46')+2*F('1.172') < 2*pi_lo,
          'nonincident_weak_spoke_rim_cannot_close')
    cos_2theta = 2*F(1, 3)**2-1
    cos_4theta = 2*cos_2theta**2-1
    check(cos_4theta == F(17, 81), 'four_theta_identity')
    check((1+3*cos_4theta)/4 == F(11, 27), 'one_rim_product')
    check(2-2*F(11, 27) == F(32, 27), 'one_rim_squared_length')
    check(F(4, 3) < F(49, 36), 'all_distorted_short_pairs_are_eligible')
    check(355**2 < 5*161**2, 'five_common_contacts_excluded_at_split')

    r = F(158731, 100000)
    k = r*r-1
    beta = F(443915125, 10**10)
    check(r*F(7, 6) < 2, 'disk_area_monotonicity_domain')
    pi_precise_lo = F('3.14159265358979323846')
    rows = [
        (F(32,27), '1.0886621079036348', '2.0681538622431145', 2*beta),
        (F(5,4), '1.1180339887498949', '2.0442042092890329', F(3,50)),
        (F(4,3), '1.1547005383792516', '2.0129931519009200', F(69,2000)),
        (F(256,225), '1.0666666666666667', '2.0854971752008361', F(111,1000)),
    ]
    for v, ts, us, floor in rows:
        t, u = F(ts), F(us)
        check(t >= 0 and t*t >= v, f'disk_{v}_sqrt_upper')
        check(u >= 0 and u*u >= (4-v)*k, f'disk_{v}_second_sqrt_upper')
        Q = (t+u)/(2*r)
        check(Q <= 1, f'disk_{v}_cos_upper_le_one')
        check(2*pi_precise_lo*r*r*(1-Q) >= floor, f'disk_{v}_area_floor')
    check(F(3551321,40000000) == 2*beta, 'tight_disk_floor_equals_twice_beta')
    check(F(111,5000) > beta/2, 'small_pair_full_beta')
    check(F(111,5000) >= F(3,200), 'small_pair_strong_floor')
    check(F(111,5000) >= F(69,8000), 'small_pair_ordinary_floor')
    check(2*F(3,200)+2*F(69,8000) > beta, 'two_distortion_income')
    check(6*F(69,8000) > beta, 'three_distortion_income')
    check(F(3,200)-F(69,8000) == F(51,8000), 'strong_floor_is_increment')
    slots = [(0,i) for i in range(1,6)] + [(1,2),(2,3),(3,4),(4,5),(5,1)]
    directed = [(x,z) for x,z in slots]+[(z,x) for x,z in slots]
    check(len(set(directed)) == 20, 'twenty_distinct_directed_slots')
    # Meaningful negative control: the tight one-pair floor does NOT support
    # this inflated beta. The ordinary gate must fail even under python -O.
    v, ts, us, floor = rows[0]
    Q = (F(ts)+F(us))/(2*r)
    inflated_beta = F('0.0444')
    rejected = False
    try:
        require(2*pi_precise_lo*r*r*(1-Q) >= 2*inflated_beta,
                'counterfeit_inflated_beta')
    except ValueError:
        rejected = True
    check(rejected, 'counterfeit_beta_rejected')
    return {
        'status': 'PASS_EXACT_SCALAR_GATES_ONLY',
        'count': len(gates), 'gates': gates,
        'beta': str(beta),
        'external_premises': ['3.14 < pi < 22/7',
                             '3.14159265358979323846 < pi',
                             'C6(z) <= cos(z) <= C8(z) for z>=0'],
        'not_certified': ['actual embedding admission', 'global P*',
                          'the whole analytic proof', 'a transcendental price interval'],
    }


if __name__ == '__main__':
    report = run()
    target = Path(__file__).with_name('wheel_gates_receipt.json')
    target.write_text(json.dumps(report, indent=2)+'\n', encoding='utf-8')
    print(json.dumps({'status': report['status'], 'count': report['count'],
                      'receipt': str(target)}, indent=2))
