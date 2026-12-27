"""Which triples (class, contacts, extras) the net tables of compare.py leave open for the flow, and the input of search.cpp.
Condition: |a| + lam*z + kappa*nu <= beta*(12-j), with kappa rounded up to .06082. python -B rows.py [--write]"""
import json,sys,io,contextlib
from pathlib import Path
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent/'evidence'))
with contextlib.redirect_stdout(io.StringIO()):
    from compare import *
    pentagon(); prefix(); arc_checks(); lc.reflection=polygon; extension_prices(); cut()
    nets=dict(multiple(faces(net5())))
row=list(nets[8,0])                                 # the ordinary list for eight contacts, as in limit()
for i in range(1901,ceilings[8][0]+1): row[i]=min(row[i],-min(need_plain[8,i],fees[5]*step))
require(all(x>=y for x,y in zip(row,row[1:])),'ordinary eight')
nets[8,0]=row
KAPPA=6082                                          # units 1e-5
require(2*43**2*10**4<=KAPPA**2,'sqrt(2)*.043 <= .06082')
stars=json.loads((here/'unions.json').read_text())['stars']
nu2=[18,54,144,24,108,72,162,0,24,162]              # 18 nu^2, checked in unions.py
def slack(j,k):
    best=max(up(r2*(u:=max(i*step,min(T1,(i+1)*step)))*(2*T1-u),2*T1*Q)+up(rate*z,10**6) for i,z in enumerate(nets[j,k]))
    return (beta*(12-j)-best)//1000
S={(j,k):slack(j,k) for j in range(12) for k in range(6)}
require(min(S.values())>=0,'sites without a rectangle contact')
def ceil_root(n): return isqrt(n)+1 if n else 0   # an upper bound, one unit more at squares
def req(m): return ceil_root(up(KAPPA**2*m,18))
open_rows={}
for c,m in enumerate(nu2):
    for j in range(len(stars[c]),12):
        for k in range(6):
            if S[j,k]<req(m): open_rows[c,j,k]=req(m)
for j in (10,11):                                   # two disjoint patterns, nu<=2
    for k in range(6):
        if S[j,k]<2*KAPPA: open_rows[0,j,k]=max(2*KAPPA,open_rows.get((0,j,k),0))
rows=[[*key,s] for key,s in sorted(open_rows.items())]
c=lambda x:json.dumps(x).replace('[','{').replace(']','}')
text=(f'static const long long LAM={rate};\nstatic const double stars[10][11][3]='+c(stars)+f';\nstatic const int NF={len(bands)};\nstatic const int fees[{len(bands)}][2]='
 +c([list(b) for b in bands])+';\nstatic const struct Case{int cls,j,k,s,n;} cases[]='+c([[a,b,e,s,len(stars[a])] for a,b,e,s in rows+[[2,8,0,200000]]])+f';\nstatic const int NC={len(rows)+1};\n')
if '--write' in sys.argv: (here/'data.h').write_text(text)
require((here/'data.h').read_text()==text,'data.h')
for i,(a,b,e,s) in enumerate(rows): print(i,'class',a,'contacts',b,'extras',e,'slack',s,'bound',123000*(12-b)-s)
print('PASS',len(rows),'open triples. All others follow from the net tables.')
# The net tables of Proposition 4.3 as runs of equal entries. Entries are net payments in units 1e-8.
import itertools
lines=['contacts,extras(5=five or more),first_bin,last_bin,net_payment_1e-8']
for (j,k) in sorted(nets):
    i=0
    for z,g in itertools.groupby(nets[j,k]):
        n=len(list(g)); lines.append(f'{j},{k},{i},{i+n-1},{z}'); i+=n
csv='\n'.join(lines)+'\n'; f=here.parent/'evidence'/'net_tables.csv'
if '--write' in sys.argv: f.write_text(csv)
require(f.read_text()==csv,'net_tables.csv'); print('PASS net_tables.csv',len(lines)-1,'runs')
