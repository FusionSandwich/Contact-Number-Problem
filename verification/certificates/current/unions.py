"""Exact check of the unions of patterns (Lemma E.1), of the shell cells and of the two-square link.
Run with python -IB unions.py. Integer arithmetic, no tolerances."""
import json
from fractions import Fraction as F
from itertools import product,combinations,permutations
from functools import lru_cache
from math import isqrt
from pathlib import Path
assert __debug__
data=json.loads((Path(__file__).parent/'unions.json').read_text())
stars=[[tuple(x) for x in s] for s in data['stars']]
B=stars[0]
def dot(x,y):return sum(a*b for a,b in zip(x,y))
def cross(x,y):return tuple(x[i-2]*y[i-1]-x[i-1]*y[i-2] for i in range(3))
def det(x,y,z):return dot(x,cross(y,z))
def plus(A):return tuple(map(sum,zip(*A)))
def gram(A):return tuple(tuple(dot(x,y) for y in A) for x in A)
def key(G):return tuple(sorted(tuple(sorted(r)) for r in G))
def iso(G,H):
    def match(f):
        i=len(f)
        if i==len(G):return True
        return any(j not in f and sorted(G[i])==sorted(r)
                   and all(G[i][k]==r[t] for k,t in enumerate(f))
                   and match(f+[j]) for j,r in enumerate(H))
    return key(G)==key(H) and match([])
lookup={key(gram(s)):i for i,s in enumerate(stars)}
assert len(lookup)==10
@lru_cache(None)
def identify(G):
    k=lookup[key(G)]
    assert iso(G,gram(stars[k]))
    return k
def patterns(S):
    assert all(dot(x,x)==18 for x in S) and all(dot(x,y)<=9 for x,y in combinations(S,2))
    for x in S:
        for ring in combinations([y for y in S if dot(x,y)==9],4):
            if iso(gram((x,)+ring),gram(B)):
                yield (x,)+ring
fcc=[p for p in product((-3,0,3),repeat=3) if dot(p,p)==18]
hcp=[p for p in fcc if sum(p)<=0]+[tuple(x+4 for x in p) for p in fcc if sum(p)<0]
def cells(S):
    # Work at scale sqrt(18), so face equations are p.v=9.
    assert len(S)==12 and all(any(tuple(-t for t in x)==y for y in S)
        for x in (S if S==fcc else [q for q in S if not sum(q)]))
    assert plus(S)==(0,0,0) and any(det(*t) for t in combinations(S,3))
    vs=set()
    for x,y,z in combinations(S,3):
        D=det(x,y,z)
        if not D:continue
        v=tuple(F(9*t,D) for t in plus((cross(x,y),cross(y,z),cross(z,x))))
        if all(dot(p,v)<=9 for p in S):vs.add(v)
    O=(0,0,0)
    for v in vs:
        R=dot(v,v)
        assert R in (9,F(27,4))
        near=[q for q in S if dot(q,v)==9]
        assert len(near)==(4 if R==9 else 3)
        quad=near if R==9 else near+[O]
        assert plus(quad)==tuple(4*t for t in v)
    vol=0
    for p in S:
        face=[v for v in vs if dot(p,v)==9]
        assert len(face)==4
        mid=tuple(F(t,2) for t in p)
        # verify shared neighbours suffice to bound the face
        edges=[]
        for q in S:
            if dot(p,q)!=9: continue
            x,y=[v for v in face if dot(q,v)==9]
            edges.append(frozenset([x,y]))
            vol+=abs(det(mid,x,y))/6
        assert len(set(edges))==len(edges)==4
    assert vol==54
    print('vertices',len(vs),'scaled volume',vol)
seen=set()
for S in (fcc,hcp):
    ps=list(patterns(S))
    C=[p[0] for p in ps]
    assert len(C)==len(set(C))==(12 if S==fcc else 6) and plus(C)==(0,0,0)
    assert gram(list(zip(*C)))==tuple(tuple((72 if i==j else 0) if S==fcc
        else (36 if i==j else 18) for i in range(3)) for j in range(3))
    sets={frozenset()}
    for p in ps:sets|={s.union(p) for s in sets}
    ids={identify(gram(sorted(s))) for s in sets if 0<len(s)<12}
    print('FCC' if S==fcc else 'HCP','unions',sorted(ids),'rectangle rays',len(C))
    seen|=ids
    cells(S)
assert seen==set(range(10))
# u components in the ordered basis p, r=a-(p.a)p/18, p cross r
def frame(A,p,a):
    c=dot(p,a)
    return c,324-c*c,[(dot(p,u),18*dot(a,u)-c*dot(p,u),det(p,a,u)) for u in A]
def sign(x,y,D):
    if y<0:return -sign(-x,-y,D)
    if y==0 or D==0:return (x>0)-(x<0)
    if x>=0:return 1
    return (D*y*y>x*x)-(D*y*y<x*x)
def attach(A,one):
    G,H=gram(A),gram(B)
    total=ok=0
    ids=set()
    for p in A:
      for q in B:
        cuts=0
        for a in A:
          c,E,L=frame(A,p,a)
          if not E:continue
          for b in B:
            d,J,M=frame(B,q,b)
            if not J or (not one and c!=d):continue
            h=(162 if one else 324)-c*d
            D=18*(E*J-h*h)
            if D<0:continue
            if D>0:cuts+=1
            for orient,side in product((-1,1),(-1,1) if one else (1,)):
                total+=1
                den=18*E*J
                X=[]
                slopes=set()
                bad=False
                for u,l,r in L:
                    row=[]
                    for v,m,n in M:
                        n*=orient
                        P=l*m+18*r*n
                        Q=r*m-l*n
                        t=u*v*E*J+P*h
                        z=side*Q
                        if not one and t==18*den:
                            row.append(18)
                            continue
                        cmp=sign(t-9*den,z,D)
                        if cmp>0 and not (one and u==v==18):
                            bad=True
                            break
                        if one and cmp==0:
                            slopes.add(sign(18*Q*h,-side*P,D))
                        row.append((t,z))
                    if bad:break
                    X.append(row)
                if bad:continue
                if one:assert {-1,1}<=slopes
                R=isqrt(D)
                def exact(x):
                    if x==18:return x
                    t,z=x
                    assert (not z or R*R==D) and (t+z*R)%den==0
                    return (t+z*R)//den
                X=[[exact(x) for x in row] for row in X]
                new=[i for i,r in enumerate(zip(*X)) if 18 not in r]
                if one:assert len(new)==4
                if len(A)+len(new)>11:continue
                T=[list(r)+[X[i][j] for j in new] for i,r in enumerate(G)]
                T+=[[r[j] for r in X]+[H[j][k] for k in new] for j in new]
                ids.add(identify(tuple(map(tuple,T))))
                ok+=1
        if one:assert cuts
    return total,ok,ids
connected={0}
for i,A in enumerate(stars):
    if i==7:continue
    for one in (False,True):
        if one and len(A)>7:continue
        n,m,ids=attach(A,one)
        print(i,'one' if one else 'multi',n,m,sorted(ids))
        assert 7 not in ids and i in connected
        connected|=ids
assert connected==seen-{7}
special=list(map(tuple,data['special']))
assert not list(patterns(special))
assert all(dot(p,q)<=0 or dot(p,q)==9 for p,q in combinations(special,2))
axis=special[6]
assert special[7]==tuple(-t for t in axis)
pairs={}
for x in special[:6]:
    h=dot(x,axis)
    assert abs(h)==9
    pairs.setdefault(tuple(2*t-h//9*u for t,u in zip(x,axis)),set()).add(h)
assert len(pairs)==3 and all(s=={-9,9} for s in pairs.values())
assert sorted(dot(x,y) for x,y in combinations(pairs,2))==[-42,18,18]
for x,y in product((F(1)-F(126,100)**2/2,F(1,2)),repeat=2):
    assert (1-2*x*y)**2<(1-x*x)*(1-y*y)
assert (2-F(10515,10000)**2)**2<F(4,5)
squares=[]
for i,A in enumerate(stars):
    C=[p[0] for p in patterns(A)]
    assert set(A)==set().union(*patterns(A))
    q=dot(plus(C),plus(C))
    if i==7:assert len(C)==2
    squares.append(q)
print('sizes',[len(s) for s in stars],'18 nu^2',squares)
assert squares==[18,54,144,24,108,72,162,0,24,162]
print('PASS unions of patterns, shell cells, two-square link')
