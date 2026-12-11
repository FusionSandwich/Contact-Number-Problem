"""Exact, independent endpoint checks. Use Python 3.11+ with assertions."""
from check_flux import I, Q, PI, r, k, vd, vf, prices_final

if not __debug__:
    raise RuntimeError("Enable assertions")

# Positive cubes can be compared directly. These endpoints, including
# the integer-test decimals, do not depend on a numerical library.
B = Q(37807, 20000)
a = I('4.06095864295503585394', '4.06095864295503585395')
a3 = 144 * PI / B**3
(a3 - a.lo**3).positive()
(a3 - a.hi**3).negative()
assert B == max(prices_final)
assert 2*Q(3,200) + 2*Q(69,8000) == Q(189,4000) == Q("0.04725")
assert 6*Q(69,8000) > Q(189,4000) > Q("0.0443915125")
print("c_B", a.text(20), "beta_2 = 189/4000")
for value, low, high, label in [
    (a3*13**2, "22.452125864561", "22.452125864562", "13^(2/3) c_B"),
    (I(Q(135,2)), "4.071626424892", "4.071626424893", "3 (5/2)^(1/3)")]:
    (value-Q(low)**3).positive()
    (value-Q(high)**3).negative()
    print(low, "<", label, "<", high)
(Q(135,2)-a3).positive()
(a3*13**2-22**3).positive()
for n in range(1, 5):
    ((6*n-n*(n-1)//2)**3-a3*n*n).positive()
assert sum(6-min(5, m-1) for m in range(1,6)) == 20
assert k >= Q('0.264') and PI.lo > Q('3.14') and vd.lo > Q('5.55')
assert Q('2.2360679775')**2 > 5
assert 13000-5800*Q('2.2360679775') > Q('5.55')**2
for m in range(7,13):
    u = 2*B*(m+10)
    assert u < 84 and u <= Q('9.25')*m
    assert u < Q('0.863')**2 * 36 * Q('3.14')
assert Q('0.599') * Q('9.25') < Q('5.55')
print("small-size and empty-core inequalities passed")
L = 4*Q("1.259")**2
assert 3*L/8 < r**2 and 2 < r**2
for m in (4,L):
    assert m - m*m/(4*r*r) > L/3
    print("sector", m, "margin", m - m*m/(4*r*r) - L/3)

zeta = vd/vf
for n, u, printed in [(38,Q(1),"0.000095522916"),
                      (38,Q(11,20),"0.003017708180"),
                      (46,Q(11,20),"0.001786954872"),
                      (46,Q(0),"0.000257049928")]:
    margins = []
    for j,b in enumerate(prices_final,6):
        theta = I((b/B)**3).sqrt()
        mu = 2*k*b/vf
        lam = (1-zeta)*Q(j+2,12-j)
        margin = (1-u)+u*zeta-theta-a*((1-u)*lam-mu)/n
        margin.positive()
        margins.append(margin)
        print("n", n, "u", u, "degree", j, "margin", margin.text(16))
    assert min(m.lo for m in margins) >= Q(printed)
    assert min(m.hi for m in margins) < Q(printed)+Q(1,10**12)
assert prices_final[0] == B and all(b < B for b in prices_final[1:])
print("PASS: 24 finite tests, four rounded minimum margins, infinity endpoint")
