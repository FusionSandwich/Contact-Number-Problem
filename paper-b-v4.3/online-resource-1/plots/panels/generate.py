"""Run with CPython and PyMuPDF. inputs.json preserves all relevant v4.1 rows.
The first three panel fields are 1000 times the n endpoints and coefficient.
Only rendered coordinates use floating point. All range tests are rational."""
from pathlib import Path
from fractions import Fraction as F
from math import log10, pi
import csv,json,fitz
root=Path(__file__).resolve().parent
u=json.loads((root/'inputs.json').read_text())
B=u['B5']
def step(n):return next(b for a,b in reversed(B) if n>=a)
def ceilcube(a):return (a**3+10**9-1)//10**9
pan=[(ceilcube(a),ceilcube(b),c) for a,b,c,*_ in u['panels']]
end=10**12
assert len(pan)==39 and len(B)==34 and pan[0][0]==19 and pan[-1][1]==end
assert all(p[1]==q[0] for p,q in zip(pan,pan[1:]))
assert all(step(a)==c and not any(a<x<b for x,_ in B) for a,b,c in pan)
assert all(1000**3*h**3>6240**3*n**2 for n,h in enumerate(u['prefix_D'],2))
assert 109**3*1000**3<=6220**3*74**2<6224**3*74**2<110**3*1000**3
def csvfile(name,header,rows):
 with (root/name).open('w',newline='') as f:
  w=csv.writer(f);w.writerow(header);w.writerows(rows)
csvfile('panels.csv',['panel','inclusive_N','exclusive_N','1000c','1000(c-6.136)','1000(c-B5)'],[(i,a,b,c,c-6136,c-step(a)) for i,(a,b,c) in enumerate(pan,1)])
# Machin's identity and alternating series enclosures, followed by integer cubing.
def atan(k,n):return sum(F((-1)**i,(2*i+1)*k**(2*i+1)) for i in range(n))
pl=16*atan(5,30)-4*atan(239,31)
pu=16*atan(5,31)-4*atan(239,30)
def kbound(x):
 a,b=7*10**25,8*10**25
 while b-a>1:
  c=(a+b)//2
  if c**3*x.denominator<=144*x.numerator*10**75:a=c
  else:b=c
 return F(a,10**25),F(b,10**25)
kl,ku=kbound(pl)[0],kbound(pu)[1]
beta=F('1.23405740');d=F('1.89');r=F(100,63)
from functools import lru_cache
@lru_cache(None)
def threshold(b,m):
 return ((pl*d*d/9+16*b*r*m/(9*d))/(ku-b*beta))**9,((pu*d*d/9+16*b*r*m/(9*d))/(kl-b*beta))**9
def exact(n):
 b=F(step(n),1000);m=F(285 if n<13**9 else 268,1000)
 low,high=threshold(b,m)
 assert n*n<low or n*n>high
 return n*n>high
def delta(n):
 v=n**(2/9);m=.285 if n<13**9 else .268
 return 1000*((144*pi)**(1/3)*v-pi*float(d)**2/9)/(float(beta)*v+16*float(r)*m/9/float(d))-step(n)
cuts=sorted({7**9,13**9,end}|{a for a,b in B if 7**9<a<end})
changes=[]
for a,b in zip(cuts,cuts[1:]):
 if a>cuts[0] and exact(a-1)!=exact(a):changes.append(a)
 if not exact(a) and exact(b-1):
  l,h=a,b-1
  while h-l>1:
   mid=(l+h)//2
   if exact(mid):h=mid
   else:l=mid
  changes.append(h)
print('winner changes',changes)
assert changes==[3003755294,8000000000,10572904375]
doc=fitz.open();p=doc.new_page(width=350,height=246)
for name,base in [('R','tiro'),('B','tibo')]:
 p.insert_font(fontname=name,fontbuffer=fitz.Font(base).buffer)
def txt(x,y,t,size=8.4,anchor=0,bold=False):
 w=fitz.Font('tibo' if bold else 'tiro').text_length(t,fontsize=size)
 p.insert_text((x-anchor*w,y),t,fontsize=size,fontname='B' if bold else 'R')
def ln(x,y,a,b,width=.55,g=.1,dash=None):p.draw_line((x,y),(a,b),color=(g,),width=width,dashes=dash)
def pt(x,y,r=1.5,fill=0):p.draw_circle((x,y),r,color=(0,),fill=(fill,),width=.6)
L=28;R=338
def X(n):return L+(R-L)*log10(n/start)/log10(end/start)
def Y(z):return bottom-(bottom-top)*(z-lo)/(hi-lo)
def frame(ticks,orders):
 for z in ticks:
  y=Y(z);txt(L-4,y+2.5,str(z),8.4,1)
  ln(L,y,R,y,.62 if z==0 else .28,.15 if z==0 else .7)
 ln(L,top,L,bottom);ln(L,bottom,R,bottom)
 for n in orders:
  x=X(n);ln(x,bottom,x,bottom+3)
  if n<10:txt(x,bottom+12,str(n),8.5,.5)
  else:txt(x-7,bottom+12,'10');txt(x+1.5,bottom+8,str(len(str(n))-1),6.4)
start=2;top=19;bottom=99;lo=-7;hi=110
txt(L,10,'A   Finite coefficient above 6.136',9,bold=True)
txt(R,10,'thousandths',8.5,1)
frame([0,40,80,104],[2,100,10**4,10**6,10**8,10**10,10**12])
ln(L,Y(104),X(19),Y(104),1,.15,'[2 2] 0')
for i,(a,b,c) in enumerate(pan):
 y=Y(c-6136)
 ln(X(a),y,X(b),y,1.55)
 ln(X(a),bottom-3.3,X(a),bottom,.45)
 if i and c!=pan[i-1][2]:ln(X(a),Y(pan[i-1][2]-6136),X(a),y,.45,.45)
pt(R,Y(71),1.6,1)
txt(31,48,'2 to 18');ln(44,39,42,Y(104)+2)
pt(X(74),Y(88),1.75);ln(X(74)+1,Y(88)-1,85,23)
txt(88,25,'boost at 74')
txt(108,72,'5,832 to 13,823');ln(132,75,X(8500),Y(0)-2)
txt(194,36,'all 39 panels');ln(240,37,X(10**9),Y(60)-2)
txt(183,124,'Order N  (log scale)',8.5,.5)
start=7**9;top=145;bottom=221;lo=-26;hi=11
txt(L,138,'B   Tail formula minus the active step',9,bold=True)
txt(R,138,'thousandths',8.5,1)
frame([-20,-10,0,10],[10**8,10**9,10**10,10**11,10**12])
points=[]
for a,b in zip(cuts,cuts[1:]):
 ns=sorted({a,b-1}|{round(a*((b-1)/a)**(i/240)) for i in range(241)}|{n for h in changes for n in [h-1,h] if a<=n<b})
 for n in ns:
  points.append((n,step(n),int(exact(n)),delta(n)))
  pt(X(n),Y(delta(n)),.18)
 if a!=start:ln(X(a),Y(delta(a-1)),X(a),Y(delta(a)),.5,.4,'[1 1] 0')
for i,h in enumerate(changes,1):
 x=X(h);pt(x,Y(0),1.45)
 label=x+(-4 if i==2 else 4 if i==3 else 0);ln(x,Y(0)+2,label,181);txt(label,190,str(i),9,.5,True)
txt(41,156,'tail higher');txt(240,189,'step higher')
txt(183,244,'Order N  (log scale)',8.5,.5)
csvfile('tail.csv',['N','1000B5','P5_above_B5_exact','1000(P5-B5)_display_only'],points)
doc.save(root/'panels.pdf',garbage=4,no_new_id=True,deflate=True)
