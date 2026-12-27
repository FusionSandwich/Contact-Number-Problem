"""Directed checks of the scalar inequalities in the spherical arguments.
Uses integer fixed point routines from the supplied certificate, without running its driver."""
from pathlib import Path
import sys
base=Path(__file__).resolve().parent
p=base/'evidence'
sys.path.insert(0,str(p))
from intervals import box,Box,root,ac,asi,sn,cs,at,pi,T,rat,lt,B
from fractions import Fraction
def q(x):
    if isinstance(x,Box):return x
    a=Fraction(str(x))
    return rat(a.numerator,a.denominator)
n=0
def test(*a):
    global n
    for x,y in zip(a,a[1:]):
        lt(q(x),q(y),sys._getframe(1).f_lineno);n+=1
def lo(x,y):
    return Box(min(x.l,y.l),min(x.h,y.h))
def hi(x,y):return -lo(-x,-y)
def pos(x):return hi(box(0),x)
def tan(v):return sn(v)/cs(v)
def A(x,y,b):return ac((b-x*y)/root((1-x*x)*(1-y*y)))
def E(x,y,b):return 2*at(root(1+2*x*y*b-x*x-y*y-b*b)/(1+x+y+b))
def lens(g,x):
    return T-4*g*ac(g*root((1-x)/(1+x)/(1-g*g)))-4*asi(root((1-x)/(2*(1-g*g))))
def mixed(x,y,z):
    a,b,c=cs(x),cs(y),cs(z)
    return T-2*(a*A(a,c,b)+b*A(b,c,a)+A(a,b,c))
def H(y):return root(y*(2*T-y))
def F(v):return T-root(T*T-v*v)
def cap(v):return T*(1-cs(v))
def phi(f,d):
    if f.h<=cap(d).l:return box(0)
    test(cap(d),f)
    return T-(T-f)*cs(d)-H(f)*sn(d)
b=q('.5');p0=q('.125');z=q('.5625');g=q('.75')
t=ac(q('1/3'));a=3*t-pi;eta=T-5*t
C=T*(1-g);L=lens(g,b);Lz=lens(g,z);ep=E(z,z,b)
test(2*T-22*a,'.4381');test((C-3*L)/(2*g),a)
test('.2353',(C-2*L)/g-2*a);test((Lz-L)/g,'.1014')
test('.0597',a-ep,'.0598')
A0=A(z,z,b);U0=A(z,z,p0);U=A(b,b,p0)
test('.06792',A0-t,'.06794');test('.62362',U0-t,'.62364')
test('.3788',U-t-eta);test('.211',5*A0-T);test('.0237',2*A0+2*U0-T)
test('.766',4*A0+U0-T);test('-.533',3*A0+U0-T)
test('.316',(E(p0,b,b)-a)/(b-p0));test('.202',(E(p0,z,z)-ep)/(b-p0))
test('.2898',(E(p0,z,b)-ep)/(z-p0));test('.46',(E(z-q('.05'),z,b)-ep)/q('.05'))
test('.504',L/(2*g*(b-p0)));test('.548',Lz/(2*g*(z-p0)))
for x,y,v,c in [(z,z,b,'.64'),(z,z,p0,'1.10'),(b,b,b,'.52'),(b,b,p0,'.79'),(b,z,z,'.64'),(z,b,z,'.50'),(b,z,p0,'.96'),(z,b,p0,'.96')]:
    test((A(x,y,v)-A(p0,y,v))/(x-p0),c)
    if y.l>=v.h:
        test((y-v*x)/((1-x*x)*root(1+2*x*y*v-x*x-y*y-v*v)),c)
test(t-q('.064'),A(b,z,z));test(U+q('.052'),A(b,z,p0))
for x,y,v,deg in [(b,b,b,59),(z,z,b,58),(b,z,z,53),(z,z,p0,82)]:
    for i in (p0,x):
        for j in (p0,y):test(deg*pi/180,A(i,j,v))
def corner(k,v):return 2*at(k*sn(v)/(1+k*cs(v)))
k=root((1-z)/(3*(1+z)))
test('.0198',corner(k,t)-ep);test('.0557',corner(k,t+eta)-ep)
test('.1276',2*t+A0-pi-ep);test('.04',corner(q('1/3'),t+eta)-a)
test(q('.04')/eta,'.312')
test('.974',6*t-T-q('.128'));test('.679',q('.45')*(6*A0-T))
test('.669',q('.632')*(6*t-T)/q('1.04'))
test('.04',q('.192')*(q('.2898')-q('.081')));test(q('.081')*q('.192'),'.0157')
test('.4381',q('.4706')+q('.24')+q('.081')*q('.211')/q('.64')-5*q('.0598'))
for v in (box(0),2*eta):
    cost=q('.04')*v/eta
    test(cost,(q('.2898')-q('.081'))*(q('.1276')+v)/q('.9298'))
    test(cost+q('.015'),q('.2898')*(q('.1276')+v)/q('.9298'))
print('Pole inequalities',n)
s=root(q('1.5'));R=t/2;g=1/s;L=lens(g,b);h=q('9/8')
for d,bd in [(box(1),'5.3727'),(h,'6.695')]:
    j=(2-d*d)/root(4-d*d)
    w=ac(j/root(s*s-d*d))
    area=T*(1-asi(d*sn(w)/root(d*d+j*j))/w)
    vol=T*d*j*j*tan(w)/(6*w)
    test(bd,2*T*vol/area,2*T*(d*d+j*j)*root(d*d+j*j)/3)
    if d.l==B:test('.93797',area,'.938')
av=1-at(tan(R)/s)/R;bv=(s*s-1)*sn(2*R)/(12*R)
a1=1-s/(1+(s*s-1)*cs(R)**2);b1=(s*s-1)*cs(2*R)/6
test('6.677',2*T*(bv-b1)/(av-a1));test(T*av,'.937976')
test('5.37275',2*T*bv/av);test('5.5087',q('6.677')-q('1.30425')*12*q('.937976')/(2*T))
test('.0842467',L,'.0842468');test('1.1529859',cap(R))
Z=q('47/128');test(lens(g,Z),'.007633')
test('5.505802',2*T*s**3/3-12*pi*(s-1)**2*(2*s+1)/3)
test('.0035653',(s**3*L-2*(s*s-1)*(R-sn(R)*cs(R)))/3)
v=ac(h/s)
test(2*v,ac(1-1/(2*s*s)));test('.521',cs(R+v))
test(mixed(R,v,ac(h/2)),'.010264');test('.51171',cap(v))
test(q('.53')*(1-h/s),1-cs(ac(s/2)-R));test(root((s*s-h*h)/(4-h*h)),'.293')
# Angular exclusion for five intersecting caps, then two area prices.
x0,x1,cut=map(q,('.5217','.55','.8'))
p8=s-cut*(s-h)
test(x0,cs(R+v));test(s/2,'.613')
test(T+q('1.23'),6*A(x0,x0,b))
test(T+q('.00829'),2*A(x0,x1,b)+3*A(x0,x0,b))
test('.5583',cs(R+ac(p8/s)))
test('.47481',cap(v)-5*mixed(R,v,ac(x1))/cut)
test('.470656',cap(v)-4*mixed(R,v,ac(h/2)))
test('.50121',cap(v)-4*mixed(R,ac(p8/s),ac(p8/2))/cut)
def K(y):
    v=(s-h)*y
    return pi*v*v*(3*s-v)/3
for j in range(13,25):
    f=2*T-12*q('1.1529859')+q('.0842468')*j+q('.007633')*((30 if j<24 else 28)-j)
    if j==13:test(f,0);continue
    u=f/q('.47065')
    test(0,u,2)
    if j<=19:
        test(u,1);loss=K(u)
    else:
        test(1,u)
        loss=K(box(1))+K((f-q('.47065'))/q('.501'))
        if j<24:test(u,2*cut)
        else:
            test(2*cut,u)
            loss=hi(loss,K(u-cut)+K(cut))
    test('5.53979' if j<24 else '5.5395009',q('5.505802')+q('.0035653')*j-loss)
print('Through clean and unclean volume tests',n)
r=q('16/9');alpha=ac(z);sa=sn(alpha);c=z
def D(u):return 2*at(c*tan(u/2))-c*u
def chord(u):return 2*asi(sa*sn(u/2))
v=q('.91');lv=lens(cs(v),b);tr=3*t*cs(v)-pi+3*lv/2
for j,top in [(6,'3.61839'),(7,'2.51927')]:
    y=phi(2*T-j*cap(v)+(2*j-3)*lv-(j-2)*tr,alpha-v)
    test(y,top,q('.94')*(12-j)*q('2.028' if j==6 else '1.848')/r**2)
th=2*asi(b/sa)
test('7.7933',6*th);test('6.88',3*th+4*asi(h/(2*sa)))
test(2*sa*sn((q('6.766')-4*th)/2),'1.170')
test((2*sa*sn((q('6.766')-4*th)/2))**2,2-2*q('.316'))
test(ac(q('.316')), '1.250');test(4*pi/3+q('1.250'),'5.44')
test(F(q('5.44')),'3.14');test(b/root(1-q('1.170')**2/4),cs(q('.90')))
test('-.25',cs(q('1.82')))
test(A(b,b,q('.316'))+2*A(b,Z,b)+2*t,'6.279',T)
test(A(b,Z,q('.316'))+A(b,Z,b)+3*t,'6.266')
test(T,'6.337',4*t+A(b,b,Z))
test(F(q('5.7'))+F(q('.630')),'3.672');test(F(q('.630')),'.032')
test(F(q('6.330')-q('.34')*q('1.3')),'4.10')
test(4*chord(q('6.33')/(4*sa)),'5.95')
test('.765',4*D(q('5.7')/(4*sa)));test(F(q('5.95'))-q('.765'),'3.51')
print('Through winding and strip tests',n)

test(q('.4381')+2*q('.1612')-q('.4706'), q('.22')*(4*q('.3788')-4*q('.064')+4*q('.052'))-4*q('.000152'))
for radius in (q('1.588'),):
    cc=1/radius;ss=root(1-cc*cc)
    for per,vv,upper in [('5.85','1.508','1.19'),('6.28','1.619','1.49')]:
        test(q(per)/(5*ss),vv)
        test(10*(2*at(q('.63')*tan(q(vv)/2))-q('.6297')*q(vv)),upper)
    test('1.28',2*pi*(1-q('1.26')/radius))
test('.90',q('.590')*q('5.26')/root(T*T-q('5.26')**2))
print("Replacement charge and mixed long arc pass",n)
def motion(ff,Y,mixed=False,better=False,kk=8):
    mu=q('.48') if mixed else b
    def th(v):return 2*asi(mu/sn(v))
    def rho(v):return 2*tan(th(v)/2)/th(v)
    def BB(v):return th(v)-cs(v)*(pi-2*ac(mu*cs(v)/(sn(v)*root(1-mu**2))))
    def d(v):return g*(BB(alpha)/c-BB(v)/cs(v))
    def e(v):return 4*g/(3*rho(alpha))*(root(sa*sa-b*b)/c-root(sn(v)**2-b*b)/cs(v))
    h=q('.82') if better==8 else R
    def Dh(v):return e(hi(v,h))+pos(d(v)-d(h))*rho(h)/rho(alpha)
    delta=d(R)
    def zo(y):return (ff-T-g*(y-T)/c)/delta
    def Z(y):return 5+(zo(y)-5)*delta/Dh(R) if better else zo(y)
    def J(y):return th(alpha)*Z(y)
    def P(y):return sa/c*(J(y)-T+y)
    if better:test((Z(Y)-5)*rho(h)/rho(alpha),1)
    mass=q('.854' if mixed else '1.1529')
    lower=H(mass)+lo(H(mass+Y),H(mass+ff))
    for i in range(kk):
        v=R+i*(alpha-R)/kk
        if better:
            ell=lo(rho(v),rho(h))/rho(alpha)
            jy=th(v)*(5+(Z(Y)-5)*ell)
            yc=T+cs(v)/g*((Y-T)*g/c+5*d(v)+(Z(Y)-5)*Dh(v))
        else:
            jy=th(v)*Z(Y)
            yc=T+cs(v)/g*((Y-T)*g/c+Z(Y)*d(v))
        test(sn(v+(alpha-R)/kk)/cs(v)*(jy-T+yc),lower)
    return P,J
for j,f0,b0,ind in [(5,'7.392','2.264',0),(6,'6.331','2.028',6),(6,'6.432','2.0875',6),(7,'5.3465','1.848',7),(7,'5.448','1.909',7),(8,'4.454','1.719',8),(8,'4.541','1.775',8),(9,'3.5452','1.620',0),(9,'3.622','1.676',0),(10,'2.722','1.534',0),(11,'1.822','1.407',0)]:
    f=q(f0);M=(12-j)*q(b0)/r**2
    P,J=motion(f,M*q('.94' if j in (5,6) else '1'),False,ind,8 if ind else 4)
    if j in (7,8):motion(f,M*q('.94'),False,False,4)
    phi0=phi(f,alpha-R)
    test(J(M)+pos(phi0-c/sa*H(phi0)),6*th)
    p1=P(M)
    test(p1,T)
    if j==6:
        test(10*asi(cs(pi/5)/cs(chord(p1/(5*sa))/2))-3*pi-5*D(p1/(5*sa)),M)
        if b0=='2.028':
            test(J(q('.9931')*M),'6.7659');test(P(q('.9931')*M),'6.3295')
    else:test(F(p1)-10*D(p1/(5*sa)),M)
delta=alpha-ac(h/r)
hh=R-delta
test('.85473',cap(hh));test(mixed(R,hh,alpha),'.07137');test(mixed(R,hh,ac(q('.526'))),'.04629')
test('.4811',root((cs(delta)-z)*sa/(2*sn(alpha-delta))))
test(cs(alpha-delta)/sn(alpha-delta)-z/sa,'.137')
for j,(f,b0) in enumerate(zip('7.392 6.432 5.507 4.607 3.791 2.975 2.075'.split(),'2.039 1.882 1.729 1.575 1.459 1.333 1.079'.split()),5):
    for split in range(1+(j>=6)):
        f0=q(f)-q('.623' if split else '.497')
        M=(12-j)*q(b0)/r**2*(q('.97' if j<11 else '.90') if split else 1)
        P,J=motion(f0,M*(q('.94') if j<=7 and not split else 1),True,False,8 if split else 4)
        top=phi(f0,alpha-R)
        test(J(M)+q('.138')*P(M)+pos(top-c/sa*H(top)),14*asi(q('.48')/sa))
        test(P(M),T);test(F(P(M))-12*D(P(M)/(6*sa)),M)
print('Through all ordinary and single-extra terminal bounds',n)

# Remaining hand rows. Input columns are the rational entries of the printed site and lag tables.
def entries(name,section):
    import re
    lines=(p/(name+'.md')).read_text(encoding='utf8').split('## '+section+'.')[1].split('## ')[0]
    return [[e.strip() for e in line.strip('|').split('|')] for line in lines.splitlines() if re.match(r'^\| [0-9]',line)]
data=entries('LocalTables','5')
lags={(int(k),int(j)):(q(v),I.split(' / '),cost.split(' / ')) for k,j,v,I,cost in data[7:]}
for line in data[:7]:
    j=int(line[0]);m=12-j
    for k in range(3):
        for i,(bstr,vstr) in enumerate(zip(*[v.split(' / ') for v in line[1+2*k:3+2*k]])):
            bb=q(bstr); M=m*bb/r**2
            if k==2:
                count=8+4*root(3);u=q('1.04 1.06 1.08 1.10 1.10 1.12 1.12'.split()[j-5])
                intercept=q('4.914 5.063 5.184 5.275 5.275 5.335 5.335'.split()[j-5])
                gj=2*T-j*cap(R)+(3*j-6)*L
                test(q(line[-1]),gj/q('.601'),q(line[-1])+q('.25'))
                test(phi(gj-q('1.202')-(q('.0842467') if j>=6 else 0),alpha-R),M*q('.98' if j>=6 else '1'))
            else:
                count=box(j+k);u=h;intercept=q('5.372')
            d=r*r-1;w=u*u-1
            l=(d-w)/2;B2=(d*root(d)-w*root(w))/3
            J0=(r**3-u**3)/3;J1=(l+root(d)*B2)/r;J2=(root(d)*l-B2)/r
            base0=pi/3*(4*u**3-count*(u-1)**2*(2*u+1))+T*(J0-J1)
            test(intercept,base0);test(vstr,base0+J1*M+J2*H(M))
            if (k,j) not in lags:continue
            v,iv,cp=lags[k,j]
            ff=q(('7.392 6.331 5.3465 4.454' if not i else '7.392 6.432 5.448 4.541').split()[j-5] if not k else '6.895 5.935 5.010'.split()[j-5])
            P,J=motion(ff,q('.94')*M,k,6 if (j,k)==(6,0) else False)
            aa=q('.116' if j>5 else '0');bbb=q('.177' if j>5 else '0')
            x=cs(v)
            Bv=2*(1-x)-8*sn(v/2)**3/3
            Cv=v*Bv-2*(v-sn(v))+8*(rat(4,3)-2*cs(v/2)+2*cs(v/2)**3/3)/3
            G=(1-x*x)*(5*x*x-1)/8
            BV=Bv-aa*(1-x)-bbb*G
            CV=Cv-aa*(sn(v)-v*x)-bbb*(v*G-(v/8+2*sn(v)*cs(v)/4-5*4*sn(v)*cs(v)*(2*x*x-1)/32)/8)
            test(iv[i],aa+T*(M*BV-P(M)*CV/pi)/M**2)
            test(2*aa+T*(2*M*BV+(P(0)-P(M))*CV/pi)/M**2,cp[i])
print('Through all volume, multiple-extra and lag endpoints',n)

# Face tests at the hand radius. Here s0 is a unit arc.
C0=cap(R);s0=pi/3
loss=L-lens(g,(1+3*cs(t+eta))/4)
test('.0594',loss)
def GG(j,e):return 2*T-j*C0+e*L
def Bl(l):return ((l-2)*C0-l*L)/(2*g)
def fface(j,ll):
    k=sum(l-3 for l in ll)
    sub=(2*j-4-len(ll)-k)*a+q('.04')*max(0,j-sum(ll))
    z0=box(0)
    for l in ll:
        ymax=2*T-sub-sum(Bl(l) for l in ll)+Bl(l)
        if l==6: z0=hi(z0,g*(ymax-Bl(l)))
        elif l in (4,5):
            for y0 in (box(0),ymax):
                z0=hi(z0,g*(y0-Bl(l))-L/(2*(t-s0))*(H(y0)-l*s0))
    return z0
for j,(e0,em,fg,fo) in enumerate(zip([7,9,11,14,17,20,23],[7,10,12,15,19,23,26],'7.392 6.432 5.507 4.607 3.791 2.975 2.075'.split(),'7.392 6.432 5.448 4.541 3.622 2.722 1.822'.split()),5):
    test(GG(j,e0),fo)
    test(GG(j,em)-(loss if j==6 else 0),fg)
    for e in range(e0+1,em+1):
        k=3*j-6-e
        for ls in {1:[[4]],2:[[5],[4,4]],3:[[6],[4,5],[4,4,4]]}[k]:
            if ls in ([4,4],[4,4,4]):continue
            if (j,ls) in [(6,[5]),(7,[6])]:test(GG(j,e)-loss,fo)
            else:test(fface(j,ls),fo)
test(fface(9,[4,5]),'3.467');test(fface(9,[5]),'3.420')
test('5.020',9*a+q('.12'));test(F(5*t),'5.020');test(F(4*t),'2.39')
for i,bnd in enumerate(['.04513','.05057','.05545'],1):
    test(bnd,g*(E(*([Z]*i+[b]*(3-i)))-a)/i)
for v0 in [q('1.052'),q('1.125')]:
    x=alpha-ac(v0/r)
    test(q('.601')*(q('1.25') if v0.h<h.l else 1),cap(R-x)-3*L)
    for other in (box(1),q('1.052'),q('1.125')):
        test(s0-x-(alpha-ac(other/r)),ac((v0*v0+other*other-1)/(2*v0*other)))
test('1.1696',root(2-2*q('.316')))
test(2*sa*sn((q('6.766')-4*th)/2),'1.1696')
test('1.374',pi*(1-z));test(5*D(T/(5*sa)),'1.374');test(6*D(T/(6*sa)),'1.15')
for nu,x0,lim in [(5,4,'.128'),(5,T,'.247'),(6,T,'.155')]:
    w=tan(x0/(2*nu*sa));test(2*z*w*(1+w*w)/(nu*(1+z*z*w*w)**2),lim)
print("Through initial faces, mixed lenses and reflection",n)

