"""Outward interval gates for the proposed split marked-wheel argument.

Geometry must independently establish that the single-distortion triangle's
R-free area is unavailable to the epsilon-neighborhood of alpha-free points.
This program checks numerical inequalities only.
"""
from pathlib import Path
from fractions import Fraction as F
import hashlib, json, sys
if not __debug__:
    raise RuntimeError('Split-wheel certificates require enabled assertions')
root = Path(__file__).resolve().parent
sys.path.insert(0,str(root/'verification/code'))
from pb_interval import Iv
import pb_geometry as g
from pb_transfer import c_of_B

B, beta1, beta2 = F('1.9026161'), F('0.0443915125'), F('0.04725')
Lstar = g.lens_from_cos(F(11,27))
Gstar = 4*g.PI-7*g.CAP_R+11*g.L0+Lstar
triangle_area = g.TMIN+g.H_PAY
triangle_free = g.GAM*triangle_area-g.PI*(1-g.GAM)+(2*g.L0+Lstar)/2
single_area = g.R0IV*g.R0IV*g.phi_upper(Gstar-triangle_free)
multiple_area = g.R0IV*g.R0IV*g.phi_upper(Gstar)
assert triangle_free.gt(F('0.002954289484'))
assert (Gstar-triangle_free).gt(0) and Gstar.lt(4*g.PI)
assert single_area.lt(F('9.553434849474'))
assert single_area.lt(5*B+beta1)
assert multiple_area.lt(F('9.560330404205'))
assert multiple_area.lt(5*B+beta2)
assert (g.disk_area(F(32,27))/2).gt(beta1)
assert 2*F(3,200)+2*F(69,8000) == beta2
assert 6*F(69,8000) > beta2
assert g.R0*F(7,6) < 2
lo,hi=F('4.034777783447775947286097'),F('4.034777783447775947286098')
assert lo**3 < 144*g.PI.lower()/B**3 and 144*g.PI.upper()/B**3 < hi**3
assert multiple_area.gt(5*B+beta1), 'Single-credit branch must use the triangle improvement'
result={'status':'PASS_SPLIT_WHEEL_INTERVAL_GATES', 'scope':'Numerical gates only; the triangular-pocket exclusion is a separate geometric proof obligation.',
        'B':str(B),'beta_single':str(beta1),'beta_multiple':str(beta2),
        'triangle_R_free':triangle_free.dec(22), 'single_physical_upper':single_area.dec(20)[1],
        'single_budget':str(5*B+beta1), 'multiple_physical_upper':multiple_area.dec(20)[1],
        'multiple_budget':str(5*B+beta2), 'coefficient':c_of_B(B).dec(24),
        'control_single_credit_without_triangle_rejected':True,
        'code_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}
(root/'SPLIT_WHEEL_INTERVAL_RECEIPT.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps(result,indent=2))
