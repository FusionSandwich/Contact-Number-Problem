#!/usr/bin/env python3
"""Exact six-direction equilateral disk enumeration + conservative cap-grid interval certificate.

Not a global physical-shell optimizer: limited to simple-hexagon faces with all
nine short edges of angular length pi/3. Independent of historic shell checkers.
"""
from fractions import Fraction as F
from itertools import permutations
from math import factorial,isqrt
import json
from pathlib import Path

S=10**42

def ceildiv(n,d):
    assert d>0
    return -((-n)//d)
class I:
    __slots__=('lo','hi')
    def __init__(self,lo,hi):
        self.lo=int(lo);self.hi=int(hi);assert self.lo<=self.hi
    @staticmethod
    def q(num,den=1):
        num,den=int(num),int(den);assert den>0
        return I((num*S)//den,ceildiv(num*S,den))
    @staticmethod
    def cast(x):
        if isinstance(x,I):return x
        x=F(x)
        return I.q(x.numerator,x.denominator)
    def __add__(self,x):
        x=I.cast(x);return I(self.lo+x.lo,self.hi+x.hi)
    __radd__=__add__
    def __neg__(self):return I(-self.hi,-self.lo)
    def __sub__(self,x):return self+(-I.cast(x))
    def __rsub__(self,x):return I.cast(x)+(-self)
    def __mul__(self,x):
        x=I.cast(x);a=[p*q for p in (self.lo,self.hi) for q in (x.lo,x.hi)]
        return I(min(a)//S,ceildiv(max(a),S))
    __rmul__=__mul__
    def __truediv__(self,x):
        x=I.cast(x)
        assert x.lo>0 or x.hi<0
        z=[F(a*S,b) for a in (self.lo,self.hi) for b in (x.lo,x.hi)]
        return I(min(z).__floor__(),ceildiv(max(z).numerator,max(z).denominator))
    def __rtruediv__(self,x):return I.cast(x)/self
    def sqrt(self):
        assert self.lo>=0
        l=isqrt(self.lo*S);h=isqrt(self.hi*S)
        return I(l,h+(h*h<self.hi*S))
    def low(self):return F(self.lo,S)
    def up(self):return F(self.hi,S)

def atan_series(x,n=90):
    x=I.cast(x);assert 0<=x.lo and x.hi*5<=S
    acc=I.q(0);term=x;x2=x*x
    for j in range(n):
        val=term/I.q(2*j+1)
        acc=acc+val if j%2==0 else acc-val
        term=term*x2
    tail=term/I.q(2*n+1)
    return I(acc.lo-tail.hi,acc.hi+tail.hi)

PI=16*atan_series(I.q(1,5))-4*atan_series(I.q(1,239))

def sincos(x,n=53):
    x=I.cast(x)
    assert 0<=x.lo and x.hi<=7*S
    x2=x*x
    cos=I.q(1);sin=x
    ct=I.q(1);st=x
    for k in range(1,n):
        ct=ct*x2/I.q((2*k-1)*(2*k))
        st=st*x2/I.q((2*k)*(2*k+1))
        cos=cos-ct if k%2 else cos+ct
        sin=sin-st if k%2 else sin+st
    # Taylor remainder: every derivative of sin/cos is <=1,
    # with |x| <=7, hence the omitted term <=7^n/n!.
    rc=I.q(7**(2*n),factorial(2*n))
    rs=I.q(7**(2*n+1),factorial(2*n+1))
    return I(cos.lo-rc.hi,cos.hi+rc.hi),I(sin.lo-rs.hi,sin.hi+rs.hi)

# vector v=(x, sqrt(3)y, sqrt(6)z), every coefficient rational

def dot(a,b):return a[0]*b[0]+3*a[1]*b[1]+6*a[2]*b[2]
def cross_equi(a,b):
    return ((a[0]+b[0])/3+4*(a[1]*b[2]-a[2]*b[1]),
            (a[1]+b[1])/3+F(4,3)*(a[2]*b[0]-a[0]*b[2]),
            (a[2]+b[2])/3+F(2,3)*(a[0]*b[1]-a[1]*b[0]))

def triangulations(v):
    if len(v)<3:return [()]
    if len(v)==3:return [(tuple(v),)]
    out=[]
    for k in range(1,len(v)-1):
        for a in triangulations(v[:k+1]):
            for b in triangulations(v[k:]):
                out.append(((v[0],v[k],v[-1]),)+a+b)
    return out

def cyclic(t):return (t,(t[1],t[2],t[0]),(t[2],t[0],t[1]))
def develop(T):
    V={0:(F(1),F(0),F(0)),1:(F(1,2),F(1,2),F(0))}
    for t in T:
        for i,j,k in cyclic(t):
            if i==0 and j==1:
                V[k]=cross_equi(V[0],V[1]);break
        if len(V)==3:break
    assert len(V)==3
    for unused in range(4):
        if len(V)==6:break
        found=False
        for t in T:
            for i,j,k in cyclic(t):
                if i in V and j in V and k not in V:
                    V[k]=cross_equi(V[i],V[j]);found=True;break
            if found:break
        assert found
    assert len(V)==6
    vv=tuple(V[k] for k in range(6))
    assert all(dot(v,v)==1 for v in vv)
    return vv

def gram_type(v):
    g=[[dot(v[i],v[j]) for j in range(6)] for i in range(6)]
    return min(tuple(g[p[i]][p[j]] for i in range(6) for j in range(i+1,6)) for p in permutations(range(6)))

def acos_interval(x):
    """Rigorous acos for 0 <= x < 1 using arctan half-angle reduction."""
    x=I.cast(x);assert 0<=x.lo and x.hi<S
    z=((I.q(1)-x)/(I.q(1)+x)).sqrt()
    factor=1
    while z.hi*5>S:
        z=z/(I.q(1)+(I.q(1)+z*z).sqrt())
        factor*=2
        assert factor<=32
    return 2*factor*atan_series(z)

def check_impossible_three_quadrilaterals():
    # Degree 6, 9 short edges, face partition [4,4,4] and 2 triangles.
    # Each quadrilateral has area <=Q4 or >= 4pi-Q4, by its perimeter.
    # A quadrilateral on the small branch has area >=2Aiso (#115).
    # With one large quad the other two must be small, and their lower
    # areas exceed the total sphere; if all are small, their upper
    # areas plus two maximal triangles are below the total sphere.
    theta=acos_interval(I.q(1,3))
    amin=3*theta-PI
    amax=3*acos_interval(I.q(1,4))-PI
    aiso=acos_interval(I.q(1,9))+2*acos_interval(1/I.q(6).sqrt())-PI
    q4=2*PI-(4*PI*PI-16*theta*theta).sqrt()
    large_impossible=4*aiso+2*amin-q4
    allsmall_impossible=4*PI-3*q4-2*amax
    assert large_impossible.lo>0 and allsmall_impossible.lo>0
    return {'large_quadrilateral_contradiction_margin_lower':str(large_impossible.low()),
            'all_small_quadrilaterals_contradiction_margin_lower':str(allsmall_impossible.low()),
            'status':'EXCLUDED_WITH_INTERVAL_PROOF'}

NY,NX=90,180
R=F(1590163065285,10**12)
SQ3=I.q(3).sqrt();SQ6=I.q(6).sqrt()
RR=I.cast(R)
DELTA=PI*(F(1,2*NY)+F(1,NX))
cd,sd=sincos(DELTA)
T=1/RR
THRESH=T*cd+(I.q(1)-T*T).sqrt()*sd # cos(alpha-delta)
assert 0<THRESH.lo<THRESH.hi<S

# Spherical cell area dphi(cos theta_lo - cos theta_hi).
DP=2*PI/NX
lat=[sincos(PI*F(2*i+1,2*NY)) for i in range(NY)]
lon=[sincos(PI*F(2*j+1,NX)) for j in range(NX)]
endcos=[sincos(PI*F(i,NY))[0] for i in range(NY+1)]

# Every cell has diameter bounded by delta from its midpoint by going along
# one meridian then along a latitude: ds<=dtheta+|sin theta| dphi.
# If midpoint dot(v)>cos(alpha-delta), the entire cell is covered by v.

def grid_bound(v):
    unknown_cells=0;covered_cells=0;area=I.q(0)
    for i in range(NY):
        cth,sth=lat[i]
        area_i=DP*(endcos[i]-endcos[i+1])
        assert area_i.lo>=0
        for j in range(NX):
            cph,sph=lon[j]
            ux=sth*cph;uy=SQ3*sth*sph;uz=SQ6*cth
            is_covered=False
            for x,y,z in v:
                val=x*ux+y*uy+z*uz
                if val.lo>THRESH.hi:
                    is_covered=True;break
            if is_covered:covered_cells+=1
            else:
                unknown_cells+=1;area=area+area_i
    b=RR*RR*area/6
    return {'unknown_cells':unknown_cells,'covered_cells':covered_cells,
            'physical_charge_upper_rational':str(b.up()),
            'physical_charge_upper_decimal':format(float(b.up()),'.12f'),
            'passes_1_86':b.hi<I.q(186,100).lo}


def main():
    excluded_three_quadrilaterals=check_impossible_three_quadrilaterals()
    T=triangulations(tuple(range(6)))
    assert len(T)==14
    counts={};legal_groups={};cases=[]
    for i,ts in enumerate(T):
        v=develop(ts)
        e={tuple(sorted((x,y))) for t in ts for x,y in ((t[0],t[1]),(t[1],t[2]),(t[2],t[0]))}
        assert len(e)==9
        for a,b in e:assert dot(v[a],v[b])==F(1,2)
        others=[(a,b,dot(v[a],v[b])) for a in range(6) for b in range(a+1,6) if (a,b) not in e]
        assert all(d<=F(1,2) for a,b,d in others)
        extra=sum(d>F(1,3) for a,b,d in others)
        assert extra in (0,1)
        counts[extra]=counts.get(extra,0)+1
        if extra==0:
            typ=gram_type(v)
            legal_groups.setdefault(typ,[]).append((i,ts,v))
        cases.append({'triangulation':i,'extra_short_edges':extra,
                      'nonedge_dots':sorted([str(x[2]) for x in others])})
    assert counts=={1:6,0:8}
    assert len(legal_groups)==2
    grids=[]
    for typ,items in legal_groups.items():
        v=items[0][2]
        grids.append({'triangulation_indices':[k for k,_,_ in items],
                      'gram_upper_triangle':[str(t) for t in typ],
                      'grid':grid_bound(v)})
    assert all(g['grid']['passes_1_86'] for g in grids)
    receipt={'status':'PASS','scope':'simple six-vertex hexagon with four equilateral spherical triangles and nine contact edges',
             'radius':str(R),'triangulations':14,
             'with_extra_short_edge':counts[1],'exactly_nine_short_edges':counts[0],
             'physical_gram_orbits':len(grids),'grid':{'latitudes':NY,'longitudes':NX,
             'classification':'outward signed integer intervals; only fully covered cells removed'},
             'uniform_physical_B_upper':'93/50',
             'degree_six_partition_444':excluded_three_quadrilaterals,
             'types':grids,'cases':cases}
    Path(__file__).with_name('physical_shell_receipt_20261029.json').write_text(json.dumps(receipt,indent=2)+'\n')
    print(json.dumps({k:v for k,v in receipt.items() if k!='cases'},indent=2))

if __name__=='__main__':main()
