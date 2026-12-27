"""Check that receipts.txt covers every triple and every part, and that each largest bound is at most the required one.
Each line reads: DONE triple part parts nodes leaves largest-bound"""
import re
from pathlib import Path
from fractions import Fraction as F
from run_search import parts
here=Path(__file__).resolve().parent
cases=[list(map(int,m)) for m in re.findall(r'\{(\d+), (\d+), (\d+), (\d+), (\d+)\}',(here/'data.h').read_text().split('cases[]')[1])]
assert len(cases)==50
seen={}
for l in (here/'receipts.txt').read_text().splitlines():
    a=l.split(); assert a[0]=='DONE' and len(a)==7
    key=tuple(map(int,a[1:4])); assert key not in seen; seen[key]=(int(a[4]),int(a[5]),F(float(a[6])))
assert set(seen)=={(i,p,parts(i)) for i in range(49) for p in range(parts(i))}
for i,(c,j,k,s,n) in enumerate(cases[:49]):
    r=[v for key,v in seen.items() if key[0]==i]; bound=F(123000*(12-j)-s,100000); top=max(v[2] for v in r)
    assert top<=bound and all(v[1]>0 for v in r)
    print((c,j,k),'nodes',sum(v[0] for v in r),'largest bound %.9f <= %.5f'%(top,bound))
print('PASS',len(seen),'runs, nodes',sum(v[0] for v in seen.values()))
