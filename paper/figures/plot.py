"""Plot integer samples, Python 3.12 and PyMuPDF. Frozen inputs saved next to the output."""
from pathlib import Path
from decimal import Decimal as D, getcontext
import re, csv, hashlib, math, fitz, shutil
getcontext().prec=48
d=Path(__file__).resolve().parent
out=d/'plot'
out.mkdir(exist_ok=True)
cut=(d.parent/'source/cutoffs.tex').read_text(encoding='utf8').replace('\\,','')
stepfile=(d.parents[1]/'verification/certificates/evidence/Steps.md').read_text(encoding='utf8')
# Constants and exact rational powers correspond to the displayed equations of the hashed source.
pi=D('3.14159265358979323846264338327950288419716939937510582')
def W(a):return (9*pi*D(a)**2/2)**(D(1)/3)
S=D('39.716')
C=W('5.5395')/(D('1.62')-3*D('1.62')**2/S)
Co=W('5.5087')/(D('1.775')-4*D('1.775')**2/S-D('.035'))
K=(144*pi)**(D(1)/3)
beta=D('1.23')
d0=D('1.89')
r0=D('1.588')
pats=re.findall(r'^(\S+?)\s*&\s*(\d+)\s*&\s*\d+\\',cut[:cut.index('tab:thresholds')],re.M)
assert len(pats)==5
perms=[(int(n),D(a) if a!='$C_o$' else Co,a) for a,n in pats]
steps=[(int(a),D(c)) for a,b,c in re.findall(r'^\| (\d+) \| (\d+) \| (\S+) \|',stepfile,re.M)]
assert len(steps)==31 and sorted(steps)==steps
base=[(2,'5.322'),(64,'5.32156'),(1045,'5.30125'),(1573,'5.264')]
def F(n):
    v=next(x for a,x in reversed(base) if n>=a)
    vals=[(D(v),v)]+[(x,f) for a,x,f in perms if n>=a]
    if n>=64**3:
        t=D(n)**(-D(1)/9)
        vals.append((C-D('2.8')*t*t+7*t**3,'C-2.8*N^(-2/9)+7*N^(-1/3)'))
        vals.append((C-D('2.09')*t*t+D('3.8')*t**3,'C-2.09*N^(-2/9)+3.8*N^(-1/3)'))
        if n>=1000**3:vals.append((C-D('2.10')*t*t+D('6.8')*t**3,'C-2.10*N^(-2/9)+6.8*N^(-1/3)'))
    return max(vals)
def G(n):
    b=next(x for a,x in reversed(steps) if n>=a)
    if n<11**9:return b,str(b)
    u=D(n)**(D(2)/9)
    return (K-pi*d0*d0/(9*u))/(beta+D('.27')*16*r0/(9*d0*u)),'large-order formula'
assert F(1044)[0]==D('5.32156') and F(1045)[0]==D('5.30125') and F(1573)[0]==D('5.264')
assert G(74)[0]==D('6.220') and G(75)[0]==D('6.224') and G(115)[0]==D('6.214')
assert str(C).startswith('5.324442162930') and str(K/beta).startswith('6.241165179')
cuts={F:[a for a,v in base]+[a for a,v,k in perms]+[64**3,1000**3],G:[a for a,v in steps]+[11**9]}
doc=fitz.open()
p=doc.new_page(width=382,height=201)
font=fitz.Font('tiro')
p.insert_font(fontname='NimbusR',fontbuffer=font.buffer)
p.insert_font(fontname='NimbusB',fontbuffer=fitz.Font('tibo').buffer)
def txt(x,y,s,size=8.5,align=0,bold=False):
    w=(fitz.Font('tibo') if bold else font).text_length(s,fontsize=size)
    p.insert_text((x-align*w,y),s,fontname='NimbusB' if bold else 'NimbusR',fontsize=size,color=(0,))
def line(x,y,X,Y,w=.45,c=.2,dash=None):
    p.draw_line((x,y),(X,Y),color=(c,),width=w,dashes=dash)
def pt(x,y,r):
    p.draw_circle((x,y),r,color=None,fill=(0,),width=0)
txt(39,9,'Small orders',9,bold=True)
txt(158,9,'Orders from 100 onward',9,bold=True)
line(39,13,111,13)
line(158,13,311,13)
records=[]
def draw(fn,top,small,low,high,ticks):
    left,right=(39,111) if small else (158,311)
    a,b=(2,100 if fn==F else 150) if small else (100,10**18)
    floor=top+54
    def X(n):return left+(right-left)*((n-a)/(b-a) if small else (math.log10(n)-2)/16)
    def Y(z):return floor-54*(float(z)-low)/(high-low)
    line(left,top,left,floor)
    line(left,floor,right,floor)
    for z in ticks:
        line(left-2,Y(z),left,Y(z))
        txt(left-3,Y(z)+2.8,z,8.45,1)
    for n in ([2,64,100] if fn==F else [2,75,150]) if small else [10**j for j in (2,5,8,11,14,18)]:
        x=X(n)
        line(x,floor,x,floor+2.5)
        if small:txt(x,floor+11,str(n),8.5,.5)
        else:
            txt(x-7,floor+12,'10')
            txt(x+1,floor+8.5,str(len(str(n))-1),6.4)
    for z,dash in [(C if fn==F else K/beta,'[4 2] 0'),(5.264 if fn==F else 6.137,'[1 1.7] 0')]:
        if not small and low<float(z)<high:
            yy=Y(z)
            line(left,yy,right+6,yy,.85,.36,dash)
            if dash.startswith('[4'):
                txt(right+9,yy-1,'Limit',8.6,bold=True)
                txt(right+9,yy+8.5,format(z,'.6f'),9)
            else:
                txt(right+9,yy-4,'Uniform',8.6,bold=True)
                txt(right+9,yy+5.5,str(z),9)
    ns=set(range(a,b+1)) if small else {round(10**(2+i/12)) for i in range(193)}
    for n in cuts[fn]:
        if a<=n<=b:ns.update([n,n-1])
    ns=sorted(n for n in ns if a<=n<=b)
    prev=None
    start=None
    for n in ns:
        z,k=fn(n)
        records.append((fn.__name__,'small' if small else 'log',n,k,z))
        x,y=X(n),Y(z)
        if prev:
            nx,ny,nk=prev
            if nk!=k and nk[0].isdigit():line(start,ny,x if n in cuts[fn] else nx,ny,1.15,0)
            if n in cuts[fn] and abs(y-ny)>.1:
                line(x,ny,x,y,.43,.38)
                pt(x,y,.88)
        if not k[0].isdigit():pt(x,y,.47)
        if not prev or prev[2]!=k:start=x
        prev=(x,y,k)
    if k[0].isdigit():line(start,y,x,y,1.15,0)
txt(1,23,'F',10,bold=True)
txt(1,116,'G',10,bold=True)
draw(F,26,True,5.3215,5.3221,['5.32156','5.322'])
draw(F,26,False,5.255,5.328,['5.28','5.30','5.32'])
draw(G,119,True,6.195,6.245,['6.201','6.225','6.240'])
draw(G,119,False,6.125,6.25,['6.16','6.19','6.22'])
txt(75,103,'N',9,.5)
txt(234,103,'N  (log scale)',9,.5)
txt(75,196,'N',9,.5)
txt(234,196,'N  (log scale)',9,.5)
doc.save(out/'profile.pdf',garbage=4,deflate=True,no_new_id=True)
with (out/'profile.csv').open('w',newline='') as f:
    w=csv.writer(f)
    w.writerow(['profile','panel','N','active expression','decimal for display only'])
    w.writerows(records)
