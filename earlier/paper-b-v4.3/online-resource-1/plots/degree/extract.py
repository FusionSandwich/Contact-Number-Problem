"""Optional reconstruction. Pass the certificates directory of Online Resource 1."""
from pathlib import Path
import sys,hashlib,csv,inspect
from fractions import Fraction as F
sys.dont_write_bytecode=True
out=Path(__file__).resolve().parent
root=Path(sys.argv[1]).resolve()
sys.path[:0]=[str(root),str(root/'evidence')]
sys.argv[1:] = ['D']
import verify as a
rows=[]
assert len(a.R)==66
for j in range(6,12):
    _,b,_,(_,k,i,u,h)=max((r for r in a.R if r[-1][0]==j),key=lambda r:r[1])
    m=12-j
    rec=a.site[j-5]
    area=F(rec[1+2*k].split(' / ')[i])*u*m
    eta=F('.90' if j==11 else '.97')
    top=F('.98' if k==2 else '1')
    K=F(rec[7])
    z=F('.164')*[-i,F(5,2) if u<=eta else 2,2*(K-(K-2)*u/top)][k]
    assert area/m+z/m-m*(area/(m*u))**2*(2*u-1)/a.S==b
    rows.append(['A',j,k,i,u,h,'',area/a.r**2,z/m,b,a.B])
import linked5 as d
source=inspect.getsource(d.aggregate5)
needle='                    if best is None or blended>best[0]:'
assert source.count(needle)==1
# Record the largest tested charge for each degree without changing any tests.
source=source.replace(needle,'''                    if p==0 and 5<=j<=11 and (j not in winners or winners[j][0]<blended):
                        winners[j]=(blended,k,i,z0,mult,rate)
'''+needle)
d.winners={}
exec(source,vars(d))
d.arc_checks()
d.lc.reflection=d.polygon
d.extension_prices()
d.aggregate5()
assert d.winners[9][:5]==(123405728,0,1742,-8400000,7)
assert d.Q==10**8
for j in range(5,12):
    charge,k,i,z,mult,rate=d.winners[j]
    rows.append(['D',j,k,'','',mult,i,F(i+1,1000),F(z*rate,10**6*d.Q*(12-j+mult)),F(charge,d.Q),F(d.beta5,d.Q)])
with (out/'degree.csv').open('w',newline='') as f:
    w=csv.writer(f)
    w.writerow(['route','j','k','receipt','u','upper_piece_or_incidence_count','bin','angular_endpoint','signed_transfer_before_rounding_per_denominator','tested_charge','target'])
    w.writerows(rows)
