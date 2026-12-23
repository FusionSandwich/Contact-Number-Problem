#!/usr/bin/env python3
"""Independent exact graph/coordinate classification for the [4,5] six-shell.

Enumerates 5005 labeled nine-edge graphs, *all* orientable rotation
systems, and legal equilateral coordinate developments using Fraction.
No networkx, scipy, floating point, random fitting or outside data.
"""
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import isqrt
from collections import Counter
from functools import cmp_to_key

EDGES = list(combinations(range(6), 2))
# All six and only six [4,5]-admissible planar abstract types.
REPS = [
 [(0,1),(0,2),(0,4),(0,5),(1,2),(1,3),(1,4),(3,4),(4,5)],
 [(0,2),(0,3),(0,4),(0,5),(1,2),(1,3),(2,3),(3,4),(4,5)],
 [(0,1),(0,2),(0,4),(0,5),(1,2),(1,5),(2,3),(2,5),(3,4)],
 [(0,1),(0,4),(0,5),(1,2),(2,3),(2,5),(3,4),(3,5),(4,5)],
 [(0,1),(0,3),(0,4),(0,5),(1,2),(1,5),(2,3),(2,5),(3,4)],
 [(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,5),(2,4),(4,5)],
]
ORDERS = [
 (0,1,2,4,3,5), (0,2,3,1,4,5), None,
 (0,4,5,3,2,1), (0,1,5,2,3,4), (0,1,2,3,4,5),
]

def adj(edges):
    a = {j:set() for j in range(6)}
    for u,v in edges:
        a[u].add(v); a[v].add(u)
    return a

def biconnected(a):
    for removed in range(6):
        others = [v for v in a if v != removed]
        seen = {others[0]}; stack = [others[0]]
        while stack:
            u = stack.pop()
            for v in a[u] - {removed} - seen:
                seen.add(v); stack.append(v)
        if len(seen) != 5:
            return False
    return True

def face45_possible(a):
    # A 2-connected planar graph may have *several* inequivalent plane
    # embeddings: enumerating just one arbitrary embedding is incorrect.
    choices = []
    for v in range(6):
        nei = sorted(a[v]); root = nei[0]
        choices.append([(root,)+q for q in permutations(nei[1:])])
    for rots in product(*choices):
        nxt = {(u,v):(v,rot[(j+1)%len(rot)])
               for v,rot in enumerate(rots) for j,u in enumerate(rot)}
        seen = set(); lengths = []
        for edge in nxt:
            if edge in seen: continue
            cur = edge; count = 0
            while cur not in seen:
                seen.add(cur); count += 1; cur = nxt[cur]
            lengths.append(count)
        if sorted(lengths) == [3,3,3,4,5]:
            return True
    return False

def isomorphic(a, templ):
    edges = {(u,v) for u in a for v in a[u] if u<v}
    target = set(templ)
    for p in permutations(range(6)):
        mapped = {(min(p[u],p[v]),max(p[u],p[v])) for u,v in edges}
        if mapped == target:
            return True
    return False

# Rational coordinates (x,y,z) mean physical (x,sqrt3*y,sqrt6*z).
def dot(a,b):
    return a[0]*b[0] + 3*a[1]*b[1] + 6*a[2]*b[2]

def cross_basis(a,b):
    return (3*(a[1]*b[2]-a[2]*b[1]),
            a[2]*b[0]-a[0]*b[2],
            F(1,2)*(a[0]*b[1]-a[1]*b[0]))

def sqrt_fraction(q):
    assert q>=0
    n,d = isqrt(q.numerator), isqrt(q.denominator)
    assert n*n==q.numerator and d*d==q.denominator
    return F(n,d)

def add_two_unit_contacts(u,v):
    p = dot(u,v)
    if p in (-1,1) or p < F(-1,2):
        return []
    n = cross_basis(u,v)
    base = [(a+b)/(2*(1+p)) for a,b in zip(u,v)]
    t = sqrt_fraction((2*p+1)/(1-p))/(1+p)
    return [tuple(base[i]+sgn*t*n[i] for i in range(3))
            for sgn in ((-1,1) if t else (-1,))]

def develop(edges,order):
    E = {tuple(sorted(e)) for e in edges}
    i,j,k = order[:3]
    V = {i:(F(1),F(0),F(0)), j:(F(1,2),F(1,2),F(0))}
    V[k] = add_two_unit_contacts(V[i],V[j])[0] # reflection fixed
    states = [(V,())]
    for new in order[3:]:
        out=[]
        for known,signs in states:
            ports = [p for p in order if p in known and
                     tuple(sorted((p,new))) in E]
            assert len(ports)>=2
            for sign,w in enumerate(add_two_unit_contacts(known[ports[0]],
                                                           known[ports[1]])):
                now = known.copy(); now[new]=w
                out.append((now,signs+(sign,)))
        states=out
    legal=[];invalid=[]
    for V,signs in states:
        assert len(V)==6 and all(dot(v,v)==1 for v in V.values())
        gram={(u,v):dot(V[u],V[v]) for u,v in EDGES}
        bad=[(u,v,w) for (u,v),w in gram.items()
             if ((u,v) in E and w!=F(1,2)) or
                ((u,v) not in E and w>F(1,3))]
        if bad: invalid.append((signs,bad[0]))
        else: legal.append((V,signs,gram))
    return legal,len(states),invalid

def det(a,b,c):
    return (a[0]*(b[1]*c[2]-b[2]*c[1])
            -a[1]*(b[0]*c[2]-b[2]*c[0])
            +a[2]*(b[0]*c[1]-b[1]*c[0]))

def physical_faces(V, edges):
    a=adj(edges); rotations={}
    for c in range(6):
        ne=sorted(a[c]); root=ne[0]
        positive=[];negative=[]
        for other in ne[1:]:
            t=det(V[c],V[root],V[other])
            assert t!=0
            (positive if t>0 else negative).append(other)
        def compare(x,y):
            d=det(V[c],V[x],V[y]); assert d
            return -1 if d>0 else 1
        rotations[c]=[root]+sorted(positive,key=cmp_to_key(compare))+sorted(
                              negative,key=cmp_to_key(compare))
    assert all(det(V[i],V[j],V[k])!=0 for i,j,k in combinations(range(6),3))
    nxt={(u,c):(c,rot[(j+1)%len(rot)])
         for c,rot in rotations.items() for j,u in enumerate(rot)}
    seen=set();faces=[]
    for start in nxt:
        if start in seen:continue
        cur=start;face=[]
        while cur not in seen:
            seen.add(cur);face.append(cur[0]);cur=nxt[cur]
        assert cur==start
        faces.append(face)
    return sorted(map(len,faces)),faces

def main():
    counters=Counter();matches=Counter()
    for E in combinations(EDGES,9):
        a=adj(E)
        if min(map(len,a.values()))<2 or max(map(len,a.values()))>4:continue
        if not biconnected(a):continue
        counters['degree_filtered_biconnected']+=1
        if not face45_possible(a):continue
        counters['face45_labeled']+=1
        matched=[i for i,g in enumerate(REPS) if isomorphic(a,g)]
        assert len(matched)==1,(E,matched)
        matches[matched[0]]+=1
    assert counters['face45_labeled']==2100
    assert matches==Counter({0:120,1:360,2:180,3:360,4:360,5:720})
    assert sum(matches.values())==2100
    seen=[]
    for i,(edges,order) in enumerate(zip(REPS,ORDERS)):
        if i==2:
            assert all((u,v) in edges for u,v in combinations((0,1,2,5),2))
            # K4 short: Gram=(2/3)I+(1/3)J+E, ||E||<=1/2,
            # hence rank 4, impossible for actual rays in R^3.
            continue
        legal,total,invalid=develop(edges,order)
        assert len(legal)==(1 if i in (0,1) else 0)
        print('class',i,'developed',total,'legal',len(legal),
              'invalid',len(invalid))
        for V,sgn,gram in legal:
            shape,faces=physical_faces(V,edges)
            assert shape==[3,3,3,3,6]
            seen.append((i,tuple(gram.values())))
            print('  legal signs',sgn,'actual physical face type',shape)
    assert len(seen)==2 and seen[0][1]!=seen[1][1]
    print('PASS: 5005 labeled graphs, 2100 face45 supports, six abstract types,')
    print('      two exact legal equilateral Gram types, both physical [6].')

if __name__=='__main__':
    main()
