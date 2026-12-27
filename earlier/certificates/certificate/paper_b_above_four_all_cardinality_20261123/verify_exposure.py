"""Outward-rational gates for the six-contact exposure reductions."""

from fractions import Fraction as Q
from itertools import product
from pathlib import Path
import sys


TARGET = Q('1.919')
if not __debug__:
    raise RuntimeError('The imported interval library requires enabled assertions')

code = (Path(__file__).resolve().parent.parent /
        'paper_b_split_wheel_candidate_20261116/verification/code')
sys.path.insert(0, str(code))
from pb_geometry import ALP, A_ISO, CAP_R, GAM, L0, PI, R0, TMIN, T_ANG, phi_upper
from pb_interval import Iv, acos, acos_any, imax


def lens(cos_radius, dot):
    c = Iv.of(cos_radius)
    p = Iv.of(dot)
    c2 = c*c
    angle = acos((((1-p)/(1+p))*c2/(1-c2)).sqrt())
    corner = acos_any((p-c2)/(1-c2))
    return 2*PI - 2*corner - 4*c*angle


def check_price(name, p):
    if not p.lt(TARGET):
        raise ArithmeticError(f'{name} price gate failed: {p.dec(12)}')
    print(f'{name}: price <= {p.dec(12)[1]} < {TARGET}', flush=True)


def check_intermediate_caps():
    c = Q(791, 1000)
    # Intermediate graph cut at dot cos(2s) > 1/4.
    assert Q(1, 4) < 2*c*c-1 < Q(1, 3)
    t = acos(Q(1, 4))
    discriminant = 4*PI*PI-16*t*t
    assert discriminant.gt(0)
    quad = 2*PI-discriminant.sqrt()
    assert (6*TMIN).gt(quad) and quad.lt(PI)
    delta = ALP-acos(c)
    gamma = (6*PI*(2*c-1) - 2*PI + 8*lens(c,Q(1,2)) + 2*lens(c,Q(1,3)))
    # gamma = 4*pi-12*pi*(1-c)+8 L(1/2)+2 L(1/3).
    upper = gamma.upper()
    assert 0 < upper < (4*PI).lower()
    hole_angle = acos_any(1-Iv.of(upper)/(2*PI))-delta
    assert hole_angle.gt(0)
    # Use the exact sin/cos of the difference of the two angles instead of Taylor series.
    cr = Iv.of(c)
    ca = Iv.of(1/R0)
    sa, sr = (1-ca*ca).sqrt(), (1-cr*cr).sqrt()
    cd, sd = ca*cr+sa*sr, sa*cr-ca*sr
    u = 1-Iv.of(upper)/(2*PI)
    p = R0**2*(2*PI*(1-u*cd-(1-u*u).sqrt()*sd))/6
    check_price('At most eight short edges',p)


def check_hexagon():
    alpha_cos = Q(1)/R0
    assert Iv.of(Q(3,8)).sqrt().lt(alpha_cos) and 2*alpha_cos**2-1 > -Q(1,4)
    # Both projected-coordinate quadratic forms are convex in the two
    # spoke products and, at each rectangle corner, convex in anchor product.
    for p,x,y in product((Q(1,3),Q(1,2)), repeat=3):
        assert (x*x+y*y-2*p*x*y)/(1-p*p) <= Q(3,8)
    # cos(2*pi-3*acos(1/9)) = 4/9^3 - 3/9.
    p_skip = Q(1,4)+Q(3,4)*(4*Q(1,9)**3-3*Q(1,9))
    assert p_skip == Q(1,243)
    base = alpha_cos*(4*PI-4*TMIN)-4*PI*(1-alpha_cos)+3*lens(alpha_cos,Q(1,2))
    skip = lens(alpha_cos,p_skip)
    for name, remainder in (('Hexagon central-triangle',3*skip),
                            ('Hexagon triangle-path',2*skip+lens(alpha_cos,Q(0)))):
        check_price(name, R0**2*(base+remainder)/6)


def check_quad_pentagon():
    ca = Q(1)/R0
    assert Q(3,5) < ca and ca*ca < Q(5,12)
    assert Q(32,729) > Q(1,25)  # area derivative lower, squared
    quad_small = 2*PI-(4*PI*PI-16*T_ANG*T_ANG).sqrt()
    pent_small = 2*PI-(4*PI*PI-25*T_ANG*T_ANG).sqrt()
    tri_max = 3*acos(Q(1,4))-PI
    pent_floor = (3*PI*(1-GAM)-Q(5,2)*L0)/GAM
    assert (pent_floor+3*TMIN).gt(quad_small)
    assert (quad_small+pent_small+3*tri_max).lt(4*PI)
    assert (3*quad_small+2*tri_max).lt(4*PI)
    assert (4*A_ISO+2*TMIN).gt(quad_small)

    H = acos(Q(1,9))
    cos_phi = 1/(4*Iv.of(2).sqrt())
    phi = acos(cos_phi)
    assert (3*acos(Q(7,16))).gt(PI)
    assert (2*phi).lt(PI) and (H+phi).lt(PI)
    assert (2*PI-3*H).gt(phi)
    assert (2*PI-2*H-phi).gt(PI/2)
    sin_phi = (1-cos_phi*cos_phi).sqrt()
    cos_lower_turn = -Q(79,81)*cos_phi-2*Iv.of(80).sqrt()*sin_phi/81
    assert (Q(1,6)+GAM*cos_lower_turn).lt(-Q(3,20))

    pent = (ca*(4*PI-3*TMIN-2*A_ISO)-3*PI*(1-ca)
            +Q(5,2)*lens(ca,Q(1,2))+2*lens(ca,-Q(3,20)))
    worst = Q(0)
    for i in range(55):
        lo, hi = Q(i,200), Q(i+1,200)
        perimeter = 4*acos(Q(1,2)-hi/4)
        quad_area = 2*PI-(4*PI*PI-perimeter*perimeter).sqrt()
        quad_free = GAM*quad_area-2*PI*(1-GAM)+(2-3*lo)*L0
        upper = R0**2*(pent-Q(3,25)*lo+phi_upper(quad_free))/6
        worst=max(worst,upper.upper())
    check_price('Nine-edge quadrilateral/pentagon, surviving graph', Iv.of(worst))


def panel_width_lower(z, h):
    if z in (-1,1):
        return Q(0)
    cosine = (1/R0-z*h) / Iv.of((1-z*z)*(1-h*h)).sqrt()
    upper = cosine.upper()
    return acos_any(upper).lower() if upper < 1 else Q(0)


def check_open_wheel():
    # Distortion >= .275 is paid directly by the fixed-R chord.
    far = R0**2 * phi_upper(4*PI-6*CAP_R+(9-6*Q('.275'))*L0)/6
    check_price('Nine edges, distortion >= .275', far)
    l = acos(Q(7,16))
    h = acos(Q(1,9))
    H = Q(49,120)
    # At least three spokes are above H, since 2*.5 + 3*H = 2.225.
    assert 1+3*H == Q(5,2)-Q('.275')
    enhanced = acos((Q(1,2)-H/3)/Iv.of((1-H*H)*Q(8,9)).sqrt())
    long_low = acos(Q(1,4)).lower()
    long_high = (2*PI-l-3*enhanced).upper()
    short_limits = (l.lower(),h.upper())
    bounds = [short_limits]*4 + [(long_low,long_high)]
    total = (2*PI).upper()
    vertices = set()
    for free in range(5):
        others = [i for i in range(5) if i != free]
        for endpoint in product((0,1),repeat=4):
            v = [Q(0)]*5
            for i,j in zip(others,endpoint,strict=True):
                v[i] = bounds[i][j]
            v[free] = total-sum(v)
            if bounds[free][0] <= v[free] <= bounds[free][1]:
                vertices.add(tuple(sorted(v)))
    assert vertices and total < sum(hi for _,hi in bounds)

    integrals = {v:Q(0) for v in vertices}
    panels = 2048
    for start,end,heights in ((Q(-1),Q(0),(Q(1,2),)), (Q(0),1/R0,(Q(1,3),Q(1,2)))):
        width = (end-start)/panels
        prev = min(panel_width_lower(start,h) for h in heights)
        for i in range(1,panels+1):
            nxt = min(panel_width_lower(start+i*width,h) for h in heights)
            diameter = 2*min(prev,nxt)
            for v in vertices:
                integrals[v] += width*sum(max(0,g-diameter) for g in v)
            prev = nxt
    check_price('Nine-edge open five-spoke wheel', Iv.of(R0**2*max(integrals.values())/6))


if __name__ == '__main__':
    check_intermediate_caps()
    check_hexagon()
    check_open_wheel()
    check_quad_pentagon()
