"""Certificate for the alternating four-ring. Standard library + C++17."""
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
from fractions import Fraction as F
from itertools import combinations,product,permutations
templates=[[(0,0,1),*[(2*i,j,3) for i,j in product([-1,1],repeat=2)], (0,-1,1), (0,1,1)], [(1,0,1),(2,-3,11),(2,3,11),(-2,-1,3),(-2,1,3),(0,-1,1),(0,1,1)]]
def lin(t):
  t=[(F(x,z),F(y,z)) for x,y,z in t]
  rows=[]
  for i,(x,y) in enumerate(t):
    assert abs(x)+abs(y)<=1
    for sx,sy in product([-1,1],repeat=2):
      if sx*x+sy*y==1:
       r=[0]*14;r[2*i],r[2*i+1]=-sx,-sy;rows.append(r)
  for i,j in combinations(range(7),2):
    x,y=t[i];z,w=t[j]
    a=1+x*x/2+y*y;b=1+z*z/2+w*w
    g=2*(x-z)**2+4*(y-w)**2-a*b
    assert g>=0
    if not g:
      r=[0]*14
      r[2*i],r[2*i+1]=4*(x-z)-x*b,8*(y-w)-2*y*b
      r[2*j],r[2*j+1]=4*(z-x)-z*a,8*(w-y)-2*w*a
      rows.append(r)
  return rows
def dot(x,y):
    return sum(a*b for a,b in zip(x,y))
def transpose(x):
    return list(zip(*x))
def mult(a,b):
    cols=transpose(b)
    return [[dot(x,y) for y in cols] for x in a]
def identity(n):
    return [[F(i==j) for j in range(n)] for i in range(n)]
def inverse(a):
    n=len(a)
    old=[[F(v) for v in row]+u for row,u in zip(a,identity(n))]
    for i in range(n):
        h=next(j for j in range(i,n) if old[j][i])
        old[h],old[i]=old[i],old[h]
        old[i]=[v/old[i][i] for v in old[i]]
        for j in range(n):
            if j!=i:
                old[j]=[v-old[j][i]*w for v,w in zip(old[j],old[i])]
    return [row[n:] for row in old]

def stress(t):
    A=lin(t)
    assert len(A)==18
    T=transpose(A)
    L=mult(inverse(mult(T,A)),T)
    assert mult(L,A)==identity(14)
    w=[1-sum(col) for col in transpose(mult(A,L))]
    assert min(w)>0 and mult([w],A)==[[0]*14]
    for r in L:
        for sign in [1,-1]:
            a=min(sign*x/y for x,y in zip(r,w))
            z=[sign*x-a*y for x,y in zip(r,w)]
            assert min(z)>=0 and sum(z)<7
    assert 28*7<200

def gram(p,metric):
    return [[sum(x*y*z for x,y,z in zip(u,v,metric)) for u in p] for v in p]

def shell(t):
    p=[(0,0,1)]+[(F(i,2),F(j,2),F(1,2)) for i,j in product([-1,1],repeat=2)]
    for a,b,z in t:
        u,v=F(a,z),F(b,z)
        d=1+u*u/2+v*v
        p.append((u/d,2*v/d,1-2/d))
    return gram(p,[2,1,1])

def chart(g,i,j,k):
    assert len(g)==12
    return sorted((r[i],r[j],r[k]) for r in g)
def identify(t,hcp):
    g=shell(t)
    assert all(g[i][i]==1 for i in range(12))
    assert max(g[i][j] for i,j in combinations(range(12),2))==F(1,2)
    assert all(g[i][j]==F(1,2) for i,j in combinations(range(3),2))
    if hcp:
        p=[(2,0,0),(1,3,0),(-1,3,0),(-2,0,0),(-1,-3,0),(1,-3,0)]
        p += [(x,y,z) for z in (1,-1) for x,y in ((1,1),(-1,1),(0,-2))]
        h=gram(p,[F(1,4),F(1,12),F(2,3)])
    else:
        p=sorted({w for i,j in product([-1,1],repeat=2)
                  for w in permutations((i,j,0))})
        h=gram(p,[F(1,2)]*3)
    assert any(chart(g,0,1,2)==chart(h,i,j,k)
               for i,j,k in permutations(range(12),3)
               if all(h[a][b]==F(1,2) for a,b in combinations((i,j,k),2)))

def run():
    if not __debug__:
        raise RuntimeError('Enable assertions')
    src=Path(__file__).with_name('alternating.cpp')
    code=src.read_text()
    tokens=''.join(code.split()).split('Q P[2][7]'.replace(' ', '')+'=',1)[1].split(';')[0]
    assert tokens==str(templates).replace(' ','').replace('[','{').replace(']','}').replace('(','{').replace(')','}')
    for k,t in enumerate(templates):
        identify(t,k)
        stress(t)
    print('[P] FCC and HCP charts and exact linear certificates.', flush=True)
    with TemporaryDirectory() as work:
        exe=Path(work)/'alternating'
        subprocess.run([os.environ.get('CXX','c++'),'-std=c++17','-O3',str(src),'-o',str(exe)],check=True)
        subprocess.run([str(exe)],check=True)
if __name__=='__main__':
    run()
