"""Scalar and coverage checks for the two profiles. Python 3.11+, standard library.
Read only the evidence/ directory next to this file.
No configuration enumeration, interval-geometry run, or assertion of geometric applicability.
"""
from pathlib import Path
from fractions import Fraction as Q
import re,json,hashlib
if not __debug__: raise RuntimeError("Keep assertions enabled.")
base=Path(__file__).resolve().parent
p=base/'evidence'
def read(f):return (p/f).read_text(encoding='utf8')
def table(s):
    return [[v.strip() for v in l.strip('|').split('|')] for l in s.splitlines() if re.match(r'^\| \d',l)]
def root(x,k):
    a,b=0,1
    while b**k<=x:b*=2
    while b-a>1:
        c=(a+b)//2
        if c**k<=x:a=c
        else:b=c
    return a
def floor(n,b):return root(Q(b)**3*n*n,3)
def need(n,b):return floor(n,b)+1
assert need(8,'6')==25 and need(1,'6.136')==7
def check_bounds(x,k,b):return Q(b)**k<=x<(Q(b)+Q(1,10**len(b.split('.')[1])))**k
def atan(x,n):
    z=sum(Q((-1)**i,(2*i+1)*x**(2*i+1)) for i in range(n))
    return z,z+Q(1,(2*n+1)*x**(2*n+1))
a,b=atan(5,100); c,d=atan(239,100)
PL,PH=16*a-4*d,16*b-4*c
assert PL>Q('3.141592653589793238462643383279502884197')
def bracket(x,n):
    scale=10**72
    h=root(x*scale**n,n)
    return Q(h,scale),Q(h+1,scale)
A=Q("5.535"); S=Q("39.716"); r=Q(16,9)
B=Q('1.62')-3*Q('1.62')**2/S
for pi in [PL,PH]:
    assert check_bounds(9*pi*A*A/(2*B**3),3,"5.321558240208")
    assert check_bounds(144*pi/Q('1.23405740')**3,3,"6.220645142")
print("Machin bounds and both exact limit brackets pass.")
sv=read('SharedVolume.md')
tab=table(read('Uniform5229.md').split('## 5.')[1].split('## 6.')[0])
site=tab[:7]; lag={(int(k),int(j)):(I.split(' / '),P.split(' / ')) for k,j,v,I,P in tab[7:]}
def rows(low,lam):
    for rec in site:
        j=int(rec[0]);m=12-j
        if j<low:continue
        for k in range(3):
            K=Q(rec[7])
            v0=Q('5.372' if k<=1 else '4.914 5.063 5.184 5.275 5.275 5.335 5.335'.split()[j-5])
            for i,(b,v1) in enumerate(zip(*[list(map(Q,h.split(' / '))) for h in rec[1+2*k:3+2*k]])):
                top=Q('.9931' if (j,k,i)==(6,0,0) else '.98' if k==2 and j>=6 else '1')
                split=(k,j) in lag
                eta=Q('.90' if j==11 else '.97')
                for high in range(1+split):
                    l=Q('.94') if high else Q(0)
                    h=Q('.94') if split and not high else top
                    ends=[l,h]
                    if k==1 and j>=6 and l<eta<h:ends+=[eta]
                    for u in ends:
                        z=lam*[-i,Q(5,2) if j==5 or u<=eta else 2,2*(K-(K-2)*u/top)][k]
                        q0=2*u-1;q1=16*q0/9
                        if high:
                            I,P=[Q(v[i]) for v in lag[k,j]]
                            q1=(8*q0-4*(I-P*(1-u)))/3
                        L=2*(v0+(v1-v0)*u-A)/m
                        b0=b*u+z/m-m*b*b*q0/S
                        J=m*b*b*r*q1/S
                        yield L,b0,J,(j,k,i,u,high)
def test(x0,x1,c,d,lam,eps,short=False):
    lo,hi=(5 if x0==3 else 6),0
    M,g=map(Q,('14.13716','.349066') if short else ('14.137','.3491'))
    assert M<9*PL/2 and g>PH/9 and lam*x0/2>Q('.0263')
    assert d**3*x0**2>(8*r/3)**3
    a,b=(1/x1 if x1 else 0),1/x0
    assert (g*d*d)**3*b*b<M*A*A
    cnt=0
    for L,B0,J,key in rows(lo,lam):
        cnt+=1
        L*=c;B0*=c;H=g*d*d+c*J/d
        for x in (a,b):
            u=root(x*x*10**21,3)
            h=Q(u+(H>=0 and u**3!=x*x*10**21),10**7)
            assert A+L*x>0 and (B0+H*h+eps)**3<M*(A+L*x)**2,(x,key)
        f=lambda x:(M*L**3-L*H**3)*x-A*H**3
        if L>0 and H>0 and f(a)<0<f(b):
            assert (B0+eps)**3<A*A*(M-H**3/L**2)
            hi+=1
    assert cnt==(76 if lo==5 else 66)
    return 2*cnt,hi
main=table(sv.split('## 5.')[1].split('### Using')[0])
counts=[]
for interval,c,d,lam,eps,interior in main:
    x,y=interval.replace(' upward','–0').split('–')
    res=test(*map(Q,(x,y,c,d,lam,eps)))
    assert res[1]==int(interior)
    counts.append(res)
assert [sum(t) for t in zip(*counts)]==[680,45]
short=table(sv.split('### Using')[1].split('## 6.')[0]); total=0; ns=[]
for interval,band,c,d,lam,eps,seq in short:
    l,h=map(int,interval.split('–')); x,y=map(Q,band.split('–'))
    assert x**3<=l<=h<=y**3
    tar='5.32156' if l<1100 else '5.30125'
    ns+=list(range(l,h+1))
    assert [floor(n,c) for n in range(l,h+1)]==list(map(int,seq.split()))==[floor(n,tar) for n in range(l,h+1)]
    trials,more=test(x,y,*map(Q,[c,d,lam,eps]),True)
    total+=trials
    assert not more
assert total==792 and ns==list(range(1022,1045))+list(range(1546,1573))
assert 1021<Q('10.07')**3<1022 and 1545<Q('11.561')**3<1546
print("5.261 transfer: 680 main endpoint cubes, 45 interior tests, 792 extension cubes and 50 integer joins pass.")
R=list(rows(6,Q('.164')))
assert len(R)==66
cm,cp=Q('5.261'),Q('5.322')
for d,q,l,t,eps in [map(Q,x.split()) for x in ('1.75 2.8 7 .25 .00104','1.684 2.10 6.8 .1 .000146')]:
    for L,b,J,key in R:
        a=cm*(B-b); g=q*B-Q('.3491')*d*d-max(cm*J,cp*J)/d
        e=min(Q('.90')*cm*L,Q('.94')*cp*L)-l*B
        assert a>=0 and (a or g>0) and a+g*t*t+e*t**3>eps
        assert not (g<0<e and -2*g/(3*e)<t)
print("Two closed lower estimates pass on 66 endpoint rows each.")
oldB=Q('1.775')-4*Q('1.775')**2/S-Q('.035')
def old(pi):return 9*pi*Q('5.5087')**2/(2*oldB**3)
def gap(N,c,row,dc,sign):
    L,b,J,key=row
    u=bracket(Q(1,N),9)
    w=bracket(9*(PL,PH)[sign]*(A+c*L*u[sign]**3)**2/2,3)[sign]
    return w-c*b-(Q('.3491')*dc[1-sign]**2+c*J/dc[sign])*u[1-sign]**2
real=table(sv.split('## 7.')[1].split('### Earlier permanent')[0])
real.insert(0,['C_o','8','109844489','1.7414','.128'])
starts=table(sv.split('### Earlier permanent')[1].split('## 8.')[0])
starts.insert(0,['C_o','1215893','109843827, 109843962, 109844097, 109844233, 109844368'])
assert len(real)==len(starts)==5
for a,s in zip(real,starts):
    t,j,N=a[:3]; N=int(N); assert s[0]==t
    cl,ch=(bracket(old(PL),3)[0],bracket(old(PH),3)[1]) if t=='C_o' else (Q(t),Q(t))
    row,=[x for x in R if x[3]==(int(j),0,0,1,int(j=='8'))]
    J=row[2]; opt=lambda x:bracket(x*J/Q('.6982'),3)
    dc=(opt(cl)[0],opt(ch)[1])
    assert gap(N,ch,row,dc,0)>0 and gap(N-1,cl,row,dc,1)<0
    nums=list(map(int,s[2].split(', ')))+[N]
    for i,(l,h) in enumerate(zip(nums,nums[1:])):
        K=int(s[1])+i
        assert floor(l,cl)==floor(h-1,ch)==K
        assert gap(l,bracket(Q(K**3,l*l),3)[1],row,dc,0)>0
    l=nums[0]-1
    assert floor(l,cl)==floor(l,ch)==int(s[1])
    v=bracket(Q(int(s[1])**3,l*l),3)
    assert gap(l,v[0],row,(opt(v[0])[0],opt(v[1])[1]),1)<0
    print("Selected row, integer extension and real cutoff",t,nums[0],N)
pg=read('PolygonProfile.md')
ranges=table(pg.split('### Guaranteed')[0]);assert len(ranges)==34
ledger=[(int(a),int(b) if b.isdigit() else None,Q(c)) for a,b,c in ranges]
assert ledger[0][0]==2 and ledger[-1][1] is None and min(v for a,b,v in ledger)==Q('6.136')
assert all(b+1==a for (_,b,_),(a,_,_) in zip(ledger,ledger[1:]))
def coeff(n):return next(c for a,b,c in ledger if a<=n and (b is None or n<=b))
def panels(f):
    for line in read(f).splitlines():
        if re.fullmatch(r'\d+( \d+){9}',line):
            l,h,a,b,t,g,*_=map(int,line.split())
            if l>=2660:
                assert a==(l**3+10**9-1)//10**9 and b==(h**3-1)//10**9 and g>0
                yield a,b,Q(t,1000)
P=list(panels("linked4.txt"))[:7]+list(panels("linked5.txt"))
assert len(P)==39 and P[0][0]==19 and P[-1][1]==10**12-1
for a,b,c in P:
    assert c==coeff(a)==coeff(b)
    assert not any(a<start<=b for start,_,_ in ledger)
assert all(b+1==a for (_,b,_),(a,_,_) in zip(P,P[1:]))
ds=[11,15,18,20,21,23,27,27,29,31,33,35,37,39,40,42,43]
for n,d in enumerate(ds,2):
    assert d==6*n-min(n*(n-1)//2-2*(n==7),(1000*n+42700)*n//16688,21 if n==8 else 1000)
    assert d>=need(n,coeff(n))
assert need(74,coeff(74))==need(74,coeff(75))==110
assert (2*coeff(75))**3<74*27
assert all(need(n,coeff(n))>=need(n,'6.220645142') for n in range(2,115))
for n,expected in [(115,(147,148)),(8000,(2455,2489))]:
    assert (need(n,coeff(n)),need(n,'6.220645142'))==expected
    print("B5 strict demand vs fixed 6.220645142",n,*expected)
Klo=bracket(144*PL,3)[0];Khi=bracket(144*PH,3)[1]
def compare(n,b,positive):
    assert n>=7**9
    M=Q('.285' if n<13**9 else '.268')
    k,pi=(Klo,PH) if positive else (Khi,PL)
    diff=n*n*(k-b*Q('1.23405740'))**9-(pi*Q('1.89')**2/9+16*b*Q(100,63)*M/(9*Q('1.89')))**9
    assert diff>0 if positive else diff<0
thresholds=table(pg.split('### Guaranteed')[1].split('## End')[0])
assert len(thresholds)==14
for b,n,t in thresholds:
    b=Q(b);n=int(n);t=int(t)
    compare(t,b,True)
    if t>7**9:compare(t-1,b,False)
    assert n<=t and all(c>=b for a,h,c in ledger if n<t and a<t and (h is None or h>=n)),(b,n,t)
compare(125000000000,Q('6.210'),True)
print("34 B5 ranges, 7 + 32 recorded panels, 14 tail cutoffs and overlap pass.")
print("Scalar checks only. No geometry or formalization is certified by this output.")
