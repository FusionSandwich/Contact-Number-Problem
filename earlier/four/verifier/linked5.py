"""Linked caps V. Plain Python, run in separate processes with C and D."""
from linked4 import *
import linked4 as prev
import refine as rr
import check as lc
from functools import lru_cache
from math import isqrt
from check import R, theta

prior_reflection=lc.reflection
prior_profiles=lc.profiles


def F(p):
    return T-root(T*T-p*p)


def arc_checks():
    low=ac(rat(1260)/r)
    for h in (a,low):
        lt(rat(590),pi*sn(h)-2*h,'semicircle deficit')
    lt(rat(640),pi*(1-cs(low)),'semicircle gain')
    lt(2*sa/ca,rat(2480),'gain vs deficit')
    lt((1-ca)/sa,rat(480),'gain vs perimeter')
    lt(rat(4900),2*T*ca**2,'component absorption')
    lt(rat(6800)-rat(590),T,'long arc chord')
    lt(rat(4900)+rat(480)*rat(6800)+F(rat(5800)),2*T,'wrap A')
    for x in (rat(5800),T):
        val=F(x) if x.h<T.l else T
        lt(rat(4900)+rat(2480)*(rat(6800)-x)+val,2*T,'wrap B')
    lt(rat(6800)/(10*sa),pi/2,'mean arc')


@lru_cache(None)
def minor(b):
    # Each entry at p (units .002) majorizes Y_i/P_i for 0<P_i<=p.
    values=[(F(4)/4).hi()]
    k=cs(pi/b)
    for n in range(2001,3401):
        p=rat(n,500)
        q=rat(n-1,500)
        u=q/(2*b*sa)
        gain=b*(2*at(ca*sn(u)/cs(u))-2*u*ca)
        half=asi(sa*sn(p/(2*b*sa)))
        if (2*b*half).h>=T.l:
            break
        top=T-2*b*ac(k/cs(half))
        short=(top-gain)/q
        long=(F(p-rat(590))-rat(640))/q
        values.append(max(values[-1],short.hi(),long.hi()))
    limit=[(2000+i)*v//500+1 for i,v in enumerate(values)]
    require(all(x<y for x,y in zip(limit,limit[1:])),'ratio order')
    print('Arcs, last perimeter index, last area upper',b,1999+len(values),limit[-1])
    return [0 if i*step<=limit[0] else (1999+bisect_left(limit,i*step))*Q//500
            for i in range(4901)]


@lru_cache(None)
def polygon(b):
    a0=prior_reflection(b)
    if b==9:
        return a0
    return [max(q,v) for q,v in zip(a0,minor(b))]


def one_extra(dmin,dmax,mode,g):
    # g common contact rays, or a lower bound on their number.
    rho=ac(rat(dmax,10000)/r)
    co,si=cs(rho),sn(rho)
    t=ac((rat(dmax,20000)-ca*co)/(sa*si))
    lt(t,pi,'mixed turn')
    turn=min(t.lo(),theta(a,rat(500)).lo())
    u=rat(dmin,20000)
    gap=2*asi(1/(2*root(1-u*u)))
    ang=ac((ca-u*co)/(si*root(1-u*u)))
    lt(gap,2*ang,'nearby interval')
    span=si*(T-(g-1)*gap-2*ang) if g else T*si
    excess=up(max(0,span.hi())*(co/si-ca/sa).hi(),Q)
    cot=(ca/sa).hi()
    kappa=(co/si).hi()
    nodes=[(b,polygon(b)) for b in (5,6,7)]
    cap=motion(mode)
    d,e,h=start_data(0,mode)[3:6]
    base=prior_profiles_cache(0,mode)
    f=base.copy()
    for i in range(1,4900):
        p=0
        for b,table in nodes:
            z=(b+1)*turn-T1+i*step
            q=max(z*Q//kappa,(z-excess)*Q//cot)
            p=max(p,min(q,table[i]))
        p=min(p,cap[i//100])
        f[i]=max(f[i],d+(e*i*step+h*p)//Q)
    for i in range(4899,0,-1):
        f[i]=min(f[i],f[i+1])
    return f


prior_profiles_cache=lru_cache(None)(prior_profiles)


def net5():
    values=improved_net()
    ext=[]
    dmin=10000
    for drop,o,mode,dmax,b,area in extras():
        for g in range(2,6 if dmax<=10520 else 5):
            pr=one_extra(dmin,dmax,mode,g if g>2 else 0)
            price=g*b*step//2
            cost=four(dmax,drop) if g>=4 else drop
            ring=min(fees[:6])*step if g==5 and dmax<=10514 else 0
            ext.append((pr,price,cost,ring))
        dmin=dmax
    for j in (6,7,8,9):
        row=values[j,1]
        base=(2*T-j*C+(maxe[j]-(1 if j<9 else 0))*L).hi()
        for i in range(len(row)):
            mx=sat[j,i] if j<9 else -100*Q
            # Keep previous full-neighbour bounds (no deduction here).
            for pr,price,cost,ring in ext:
                need=max(need_plain[j,i] if j<9 else 0,ring,(pr[i]-base+cost)*1000//lam)
                mx=max(mx,price-need)
            row[i]=min(row[i],mx)
        require(all(x>=z for x,z in zip(row,row[1:])),('one extra',j))
    return values


def punched():
    tabs=tables()
    lower=10000
    angles=[]
    for upper,b in bands+[(14143,0)]:
        p=1-rat(lower,10000)**2/2
        g=ac((4*p-1)/3)+ac((-4*p/(1+p)-1)/3)
        A=ac((4*p-1)/3)
        D=ac((-4*p/(1+p)-1)/3)
        if upper==14143:
            a1=d1=pi-tau
        else:
            q=1-rat(upper,10000)**2/2
            a1=ac((4*q-1)/3)
            d1=ac((-4*q/(1+q)-1)/3)
        angles.append((g,b,lower,((A,a1),(d1,D))))
        lower=upper
    pairs=[]
    for i,(_,_,_,a1) in enumerate(angles):
        for j,(_,_,_,a2) in enumerate(angles[:i+1]):
            if any((l1+l2).l<=(T-2*tau).h and (h1+h2).h>=(T-2*tau).l
                   for l1,h1 in a1 for l2,h2 in a2):
                pairs.append((i,j))
    print('Possible seven-ray diagonal band pairs',len(pairs))
    cuts=[]
    for name,(cap,lens0,tr,prof,K0) in zip(
            (0,1170,1190,1200,1210,1215,1220,1225,1230,1235,1240,1245,1250,1255,1258),tabs):
        x=R if not name else asi(rat(name,2000))
        lt(cs(R),1,'radius')
        lt(1/root(3),cs(x),'outer edge')
        lt(x,pi/4,'acute caps')
        lt(root(rat(3,8)),ca,'opposite edge')
        lt(ca,1/root(2),'quad terminal')
        cost=[]
        for g,b,lo,_ in angles:
            loss=lens(x,rat(lo,10000)).hi() if lo*lo<(name*10)**2 or not name and 3*lo**2<400000000 else 0
            cost.append((b,max(-loss,(2*g*cs(x)-T+2*lens0).lo())))
        K=[K0[:1201]]
        for _ in range(3):
            K.append([max(K[-1][i-b]-h for b,h in cost if b<=i) for i in range(1201)])
            require(all(x<=y for x,y in zip(K[-1],K[-1][1:])), 'quad budget')
        costs=[(cost[i][0]+cost[j][0],cost[i][1]+cost[j][1]) for i,j in pairs]
        K[2]=[max(K[0][i-b]-h for b,h in costs if b<=i) for i in range(1201)]
        cuts.append((cap,lens0,tr,prof,K))
    return cuts


def faces(values):
    tabs=punched()
    for j,t,f,q in [(7,10,2,2),(8,12,2,3),(9,15,4,3)]:
        row=values[j,0]
        def lines(t,f,q):
            return [((2*T-j*c+t*l-f*tr).hi(),y,w[q]) for c,l,tr,y,w in tabs]
        cases=[lines(t,f,q),lines(t,f+1,0),lines(t-1,0,0)]
        for i in range(len(row)):
            b=min(max(bisect_left(w,y[i]-a0) for a0,y,w in sub) for sub in cases)
            if j in (7,8):
                need_plain[j,i]=max(need_plain[j,i],b*step)
                if i<=ceilings[j][0] and not (j==8 and Dmode):
                    continue
                if i<=ceilings[j][1]:
                    b=min(b,fees[5]+(fees[9] if j==8 and i>=2400 else 0))
            row[i]=min(row[i],-b*step)
        require(all(x>=y for x,y in zip(row,row[1:])),'face rows')
    return values


def multiple(values):
    data=extras()
    mix=prior_profiles_cache(0,460)
    for j in (5,6,7,8):
        for k in (2,3,4):
            if (j,k) not in values:
                continue
            row=values[j,k]
            base=(2*T-j*C+maxe[j]*L).hi()+k*(k-1)*L.hi()//2
            lines=[]
            for s in [350,450,550,650,750,850,950,1050,1200,1500,2000,3000]:
                sat0=k*max(up(s*b*step,1000)-d for d,o,mode,d0,b,area in data)
                general=rr.line(data,s,j,k)-L.lo()
                lines.append((s,base+max(sat0,general)))
            for i in range(len(row)):
                row[i]=min(row[i],min(up(1000*(A-mix[i]),s) for s,A in lines))
            require(all(x>=y for x,y in zip(row,row[1:])),'multi')
    return values


def triple_conflict():
    from profile3 import d,o,square_maps
    P={}
    for i in range(2,8):
        y=X[i]
        c=[o]+[q for q in X if d(q,y)==18]
        require(len(c)==4,'common contacts')
        offered={tuple(sorted(set(shell)-set(c))) for shell in square_maps(c,y)
                 if all(d(u,o)>18 for u in set(shell)-set(c))}
        require(len(offered)==1,'square alternatives')
        P[i]=offered.pop()
    # Orthogonal reindexing of the two pairs of corners.
    perm=(0,1,4,5,2,3,6,7)
    require(all(d(X[i],X[j])==d(X[perm[i]],X[perm[j]])
                for i,j in combinations(range(8),2)),'symmetry')
    for i,j,k in [(2,4,6),(3,5,7)]:
        for h in (i,j):
            require(any(0<d(x,y)<18 for x in P[h] for y in P[k]),'conflict')
        x,=[u for u in P[i] if d(u,X[k])==18]
        y,=[u for u in P[j] if d(u,X[k])==18]
        require(d(x,y)*3==64,'forced gap')
        print('Forced receipt at pole',k,'squared distance 32/27')
    lt(rat(1070)**2,rat(32,27),'fan price low')
    lt(rat(32,27),rat(1090)**2,'fan price high')
    require(dict(bands)[10900]==fees[5],'fan tariff')
    lt(rat(585)+rat(190)*rat(400)**2/sa,ca,'extended move')
    lt(rat(3700,10**6),rat(190)*rat(780)**3/24,'three pieces')
    lt(rat(3700,10**6),rat(190)*rat(400)**3*4/6,'long outer piece')


beta5=123405740
target5=6220645142
prices5=[(0,1022803,0),(4,1023187,268),(10,1023756,268),(40,1011764,285)]


def aggregate5():
    squares()
    seam()
    triple_conflict()
    values=multiple(faces(net5()))
    angular=squarearea(r)
    sb=(angular-angular**2/(2*T*r*r)).hi()
    sw=(angular**2/(2*T*r*r)).hi()
    small=angular-r*r*rat(37,10000)
    lt(angular,T*r*r,'area monotonicity')
    A=4*root(2)
    radial12=radial(12)
    vol=[5550*step]
    for i in range(1,12567):
        l=i*step
        H=min(hlow(l),hlow(min(l+step,2*T0)))
        vol.append(max(5550*step,max(z+(s*l+t*H)//Q for z,s,t in radial12)))
    require(min(vol[1500:2433])>=A.hi(),'square radial')
    lt(angular/r**2,rat(2432),'square top')
    for p,rate,M in prices5:
        cap=beta5+p*M*100
        cheap=(small-(1000-p)*small**2/(2000*T*r*r)).hi()
        require(cheap<=4*cap,'discounted square')
        lt(rat(1500)*r*r+rat(10)*(A-rat(5550)),rat(4*cap,Q),'small square')
        square=sb+up(p*sw,1000)
        use_conflict=square>4*cap
        best=None
        for (j,k),net in values.items():
            m=12-j
            H=min(j,5*k)
            for i,z in enumerate(net):
                t=(i+1)*step
                u=max(i*step,min(T1,t))
                b=up(r2*u*(2*T1-u),2*T1*Q)
                w=up(r2*t*t,2*T0*Q)
                if j==8 and k==0 and i<=1900:
                    z=max(z,0)
                cases=[(z,j-2)] if z<0 else [(0,j)]+([(z,j-1)] if z else [])
                cases=[(z0,u0*(2 if k else 1)) for z0,u0 in cases]
                if not k:
                    cases.append((min(z,-fees[5]*step),2*(j-2)))
                cost=max(0,up(2*(A.hi()-vol[i])+H*(A.hi()-5550*step),200))
                for z0,num in cases:
                    mult=max(0,num) if use_conflict else 0
                    charge=b+up(rate*z0,10**6)+up(p*w,1000)+cost
                    blended=up(4*charge+mult*square,4*(m+mult))
                    if best is None or blended>best[0]:
                        best=(blended,j,k,i,z0,mult,cost)
        print('p cap square discounted maximum j k i z mult loss',p,cap,square,cheap,*best)
        require(best[0]<=cap,'aggregate price')
    beta=rat(beta5,Q)
    lt((rat(target5,10**9)*beta)**3,144*pi,'limit low')
    lt(144*pi,(rat(target5+1,10**9)*beta)**3,'limit high')
    print('Limit times 1e9 strictly between',target5,target5+1)
    # Handle v/A below one by a secant valid down to 5.55/A.
    lt((1-rat(675)*(1-rat(5550)/A))**3,(rat(5550)/A)**2,'volume secant')
    lt(144*pi*(2*rat(675))**3,(A*216*rat(10))**3,'volume loss price')
    lt(16*r/(9*49*rat(1890)),rat(40),'first price')
    lt(16*r/(9*169*rat(1890)),rat(10),'second price')
    lt(16*r/(9*400*rat(1890)),rat(4),'third price')
    # A higher-precision enclosure is needed only to test N-1 at large N.
    scale=10**100
    def arctan_inv(x):
        lo=hi=0
        for i in range(100):
            y=(-1)**i*scale
            den=(2*i+1)*x**(2*i+1)
            lo+=y//den
            hi+=up(y,den)
        return lo,hi+up(scale,201*x**201)
    a,b=arctan_inv(5)
    f,g=arctan_inv(239)
    lp,hp=16*a-4*g,16*b-4*f
    require(pi.l*scale<lp*B<hp*B<pi.h*scale,'Machin')
    lo,hi=7*scale,8*scale
    while hi-lo>1:
        mid=(lo+hi)//2
        if mid**3<144*lp*scale**2:
            lo=mid
        else:
            hi=mid
    hi+=10000
    require(lo**3<144*lp*scale**2 and hi**3>144*hp*scale**2,'K')
    for target in (6150000000,6170000000,6175000000,6180000000,6185000000,6190000000,6200000000,6210000000,
                   6215000000,6217691120,6219000000,6220000000,6220600000,target5):
        sub=target*beta5*scale//10**17
        require(lo>sub,'tail gap')
        def cost(n,top):
            M=285 if n<13**9 else 268
            # scaled pi*d0^2/9 + scaled target*16*r*M/(9*d0)
            den=9*10000*10**9*63*1890
            val=(hp if top else lp)*189**2*10**9*63*1890+scale*target*16*100*M*10000
            return up(val,den) if top else val//den
        left,right=7**9-1,10**50
        while right-left>1:
            mid=(left+right)//2
            if mid**2*(lo-sub)**9>cost(mid,True)**9:
                right=mid
            else:
                left=mid
        require(right**2*(lo-sub)**9>cost(right,True)**9,'upper bracket')
        require(left==7**9-1 or left**2*(hi-sub)**9<cost(left,False)**9,'lower bracket')
        print('Fixed target, first N on tail',target,right)
    print('PASS D')


@lru_cache(None)
def moments(mode,x):
    d,e,h=start_data(x,mode)[3:6]
    alpha=rat(810 if x else lam)
    new=[]
    quad=[]
    levels=[1370,1500,1600,1710,1800,1900,2000,2100,2200,2350,2450]
    for j in levels:
        v=rat(j)
        s,c=sn(v/2),cs(v/2)
        w,t=sn(v),cs(v)
        A=4*s*s-8*s**3/3
        D=v*A-2*(v-w)+rat(8,3)*(rat(4,3)-2*c+2*c**3/3)
        one=1-t
        three=(-1-5*t**4+6*t**2)/8
        j1=w-v*t
        j3=v*three-(v/8+w*t/2-5*w*t*(t*t-w*w)/8)/8
        # sin(4v) = 4 sin(v) cos(v) cos(2v)
        lhs=A-rat(115)*one-rat(160)*three
        rhs=D-rat(115)*j1-rat(160)*j3
        qa=(1-t**3)/3
        qd=v*qa-(v-w+w**3/3)/3
        for r0,r1,cap,ary in ((lhs,rhs,rat(1910),new),(qa,qd,rat(230),quad)):
            lt(0,r0,'kernel area')
            lt(0,r1,'kernel derivative')
            scale=rat(4,3) if ary is new else rat(16,7)*rat(3,8)**3
            if (rat(e,h)*r1).l>(pi*r0).h and (
                   2*r1*alpha/rat(h,Q)*r**2/(2*T)*scale).h<cap.l:
                ary.append(((T*r0).lo(),(2*r1).hi()))
    require(new and quad,'lags exist')
    return new,quad


def harmonic():
    # 2-d-.115-.16 P3(1-d^2/2) on the full chord interval.
    for i in range(10000):
        d=Box(i*B//5000,(i+1)*B//5000)
        x=1-d*d/2
        lt(rat(1,10000),2-d-rat(115)-rat(80)*(5*x*x*x-3*x),'residual')
    for m in (460,477,489,495,500):
        for x in ((0,1250) if m==500 else (0,)):
            j,k=moments(m,x)
            print('Lag counts',m,x,len(j),len(k))


def seven_loss(n=144):
    # Certified midpoint test on the negative hub hemisphere.
    unit=Q
    cx=box(1)
    sx=box(0)
    pts=[(box(1),box(0),box(0))]
    for _ in range(5):
        pts.append((rat(500),root(3)*cx/2,root(3)*sx/2))
        cx,sx=(cx-2*root(2)*sx)/3,(sx+2*root(2)*cx)/3
    choices=[]
    for i in range(1,6):
        u,v=pts[i],pts[1+i%5]
        w=sub(mul(1/(1+dot(u,v)),add(u,v)),pts[0])
        equal=dot(sub(u,v),sub(u,v))
        lt(equal,rat(1300),'rim pair')
        choices.append(w)
    for i in (1,2):
        u,v=pts[i],pts[i+3]
        w=sub(mul(1/(1+dot(u,v)),add(u,v)),pts[0])
        require(any(dot(w,p).l>B//2 for p in pts),'nonconsecutive')
    def fixed(v):
        require(all((x.hi()-x.lo())<=2 for x in v),'component error')
        return tuple(x.lo() for x in v)
    def ph(i):
        a1=i%n
        c,s=cs(pi*rat(2*a1+1,4*n)),sn(pi*rat(2*a1+1,4*n))
        return [(c,s),(-s,c),(-c,-s),(s,-c)][i//n]
    trig=[ph(i) for i in range(4*n)]
    high=ca.hi()+(pi/(2*n)).hi()+12
    ordinary=[fixed(p) for p in pts]
    ext=[fixed(p) for p in choices]
    sums=[[0,0,0,0] for _ in ext]
    for i in range(n):
        c,s=trig[i]
        w=(pi/(2*n)*(cs(pi*rat(i,2*n))-cs(pi*rat(i+1,2*n)))).hi()
        for u,v in trig:
            x,y,z=fixed((-c,s*u,s*v))
            if any(x*q+y*b+z*f>high*Q for q,b,f in ordinary):
                continue
            for a0,(q,b,f) in enumerate(ext):
                if x*q+y*b+z*f<=high*Q:
                    a0=sums[a0]
                    a0[0]+=w
                    a0[1]+=w*x
                    a0[2]+=w*y
                    a0[3]+=w*z
    delta=(pi/(2*n)).hi()+6
    hi=max(up(m*(Q+delta)-isqrt(x*x+y*y+z*z),Q) for m,x,y,z in sums)
    print('Seven fan directional loss upper',hi)
    return hi


def finite_rows(values,width=10):
    # Tuple fields after the labels are volume increment, q, a^2/S,
    # coefficient of r/ell from crossings, and signed transfer. Per missing ray.
    out=[]
    loss=fan_loss()
    loss7=seven_loss()
    sq=square_loss()
    data=extras()
    mixed=profiles(0,460)
    near=profiles(0,489)
    gain1=savings(1090)
    far=max(o for _,o,_,d0,_,_ in data if d0>10900)
    inner=max(max(o-min(fees[:6])*step,2*b*step) if d0<=10514 else o
              for _,o,_,d0,b,_ in data)
    gains=gains4()
    ordinary=profiles(0,500)
    ring=profiles(0,495)
    drop=min(d for d,_,_,d0,_,_ in data if d0<=10520)
    lt(rat(300),-sa*cs(tau+ac(2/(r*root(3)))),'projection')
    near_limit=max(o for _,o,_,d,_,_ in data if d>10900)+max(
        o if d>10514 else max(2*b*step,o-min(fees[:6])*step)
        for _,o,_,d,b,_ in data)
    ux=asi(rat(1250,2000))
    lx=lens(ux,box(1))
    for (d,_),(_,b) in zip([(10000,0)]+bands,bands):
        if d<12500:
            lt(lens(ux,rat(d,10000)),rat(717)*rat(b),'wide tariff')
            if b<89:
                lt(lens(ux,rat(d,10000)),rat(588)*rat(b),'small receipt')
    fx=(2*T-7*T*(1-cs(ux))+10*lx-2*(3*tau*cs(ux)-pi+3*lx/2)).hi()
    fx6=(2*T-6*T*(1-cs(ux))+8*lx-2*(3*tau*cs(ux)-pi+3*lx/2)).hi()
    for (j,k),net in values.items():
        m=12-j
        lines=radial(12 if k==5 else min(j+k,12))
        if 5<=j<=9:
            mode=500 if k==0 else 460
            F0=(2*T-j*C+maxe[j]*L).hi()+line(data,lam,j,k)+L.hi()*k*(k-1)//2
            if k in (1,2,3,4):
                narrow=F0-line(data,lam,j,k)+line(data,lam,j,k,only=10900)
                slopes=[(s,(2*T-j*C+maxe[j]*L).hi()+line(data,s,j,k,only=10900)+L.hi()*k*(k-1)//2) for s in (lam,500,650,750,850,950,1100,1350,1600,1900,2300,3000)]
            if k==5:
                require(all(lam*o<=1000*(area-3*L.hi()) for _,o,_,_,_,area in data),'five planar')
                F0=(2*T-j*C+max(maxe[j],3*j-6)*L).hi()+line(data,lam,j,k,True)
            if k==1:
                high=[(mode,(2*T-j*C+maxe[j]*L).hi()+line(data,lam,j,1,only=upto),
                       max(o for _,o,_,d,_,_ in data if d>upto))
                      for mode,upto in [(477,12000),(489,10900),(495,10520)]]
            # terminal parent Y is below 6.2 by the global area comparison
            u,v,w=start_data(0,mode)[:3]
            require(u+v*62//10+w*hlow(6200*step)//Q>(2*T-5*C+9*L).hi(),'parent size')
        inc=1 if (k==0 and 5<=j<=9) or (j==7 and k in (1,2)) else width
        for i in range(0,len(net),inc):
            l=i*step
            t=min((i+inc)*step,2*T1)
            Z=net[i]
            V0=5550*step
            if i:
                H0=min(hlow(l),hlow(min(t,2*T0)))
                V0=max(V0,max(z+(p*l+q*H0)//Q for z,p,q in lines))
            u=max(l,min(t,T1))
            b=up(r2*u*(2*T1-u),2*T1*Q*m)
            w=up(r2*t*t,2*T0*Q*m)
            label=(j,k,i,(V0-5550*step)//m,b,w)
            M=min(j,5*k)
            if not (5<=j<=9 and 1000<=i<6100):
                if k in (1,2,3,4) and Z>0 and j>=5:
                    p=max(0,2*Z//(max(fees)*step)-1)
                    count=min(5*k-p-1,j-up(p+1,k))
                    require(0<=count<=M,'discount')
                    out.append(label+(2*w,up(p*max(fees)*step,2*m),M))
                    M=count
                out.append(label+(2*w,up(Z,m),M))
                continue
            if k==0 and j>=6:
                # Fewer than t0 edges requires substantial receipts.
                for t0 in range(maxe[j],0,-1):
                    small=(F0-(maxe[j]+1-t0)*L.lo()-ordinary[i])*1000//lam
                    if small<=Z-(850 if j==6 else 550 if j==7 else 330)*step:
                        out.append(label+(2*w,up(small,m),0))
                        V0=max(V0,max(z+(p*l+q*H0)//Q+t0*gain
                                      for (z,p,q),gain in zip(lines,gains)))
                        label=(j,k,i,(V0-5550*step)//m,b,w)
                        break
            if k in (1,2,3,4) and j+k<=12:
                # Lower bound on the actual number of unit edges.
                for t0 in range(maxe[j],0,-1):
                    small=(F0-(maxe[j]+1-t0)*L.lo()-mixed[i])*1000//lam
                    if small<=Z-1650*step:
                        out.append(label+(2*w,up(small,m),M))
                        lines1=[(z+t0*g,p,q) for (z,p,q),g in zip(lines,gains)]
                        V0=max(V0,max(z+(p*l+q*H0)//Q for z,p,q in lines1))
                        label=(j,k,i,(V0-5550*step)//m,b,w)
                        break
                else:
                    lines1=lines
            if k==1 and j in (6,7):
                allow=(2*T-j*C+(maxe[j]-(2 if j==6 else 1))*L).hi()-drop
                upper=min(0,Z,(allow-ring[i])*1000//lam)
                out.append(label+(2*w,up(upper,m),5))
                M=4
            # Each variant (mode, initial allowance, net ceiling) covers
            # a subclass, with overestimates allowed outside that subclass.
            mode=500 if k==0 else 460
            F=F0
            ceiling=ceilings.get(j) if k<5 else None
            if ceiling and i>ceiling[1]:
                F-=L.lo()
            if j==5 and i>5273 and k<5:
                F-=L.lo()
            variants=[(mode,F,Z)]
            if k==0 and ceiling and ceiling[0]<i<=ceiling[1] and Z>-fees[5]*step:
                variants=[(500,F,-fees[5]*step),(500,F-L.lo(),Z)]
            if j==8 and not k and 2200<=i<=2428:
                # Saturated nonfan can only be the two-square configuration.
                nu=max(0,l-sq)
                slope=up(16*(5*l*l-3*nu**2)*w,45*l*l)
                out.append(label+(slope,up(Z,m),0))
                variants=[(500,F,-fees[5]*step),(500,F-L.lo(),min(Z,-need_plain[j,i]))]
            if j==7 and not k and 3010<i<=3395:
                nu=max(0,l-loss7)
                slope=up(16*(5*l*l-3*nu**2)*w,45*l*l)
                out.append(label+(slope,up(min(Z,-210*step),m),0))
                variants=[(500,F-L.lo(),min(Z,-need_plain[j,i]))]
            if j==6 and not k and 4142<i<=4485:
                nu=max(0,l-loss)
                slope=up(16*(5*l*l-3*nu**2)*w,45*l*l)
                out.append(label+(slope,up(min(Z,-210*step),m),0))
                variants=[(500,F-L.lo(),min(Z,-need_plain[j,i]))]
            if j==8 and not k and 2400<=i<=2561:
                variants=[(500,F,-299*step),(500,F-L.lo(),min(Z,-need_plain[j,i]))]
            if k==1:
                variants=[]
                z=Z
                for mm,ff,limit in reversed(high):
                    if z>limit:
                        variants.append((mm,ff-(F0-F),z))
                        z=limit
                variants.append((460,F,z))
            if k==2 and Z>near_limit:
                variants=[(489,F,Z),(460,F,near_limit)]
            if ceiling and i<=ceiling[1] and k:
                bound=sat[j,i] if k==1 else k*max(fees)*step
                variants=[v for mm,ff,zz in variants for v in (
                         [(mm,ff-L.lo(),zz),(mm,ff,bound)] if zz>bound
                         else [(mm,ff,zz)])]
            ordered=[]
            for mode,F,z in variants:
                if k==1 and z>with_full[j,i]:
                    ordered.append((mode,F,z,0))
                    z=with_full[j,i]
                if 1<=k<=4 and z>0 and M>0:
                    ordered.append((mode,F,0,M))
                    cap=max(fees)*step//2
                    for p in range(1,up(z,cap)+1):
                        count=min(M,5*k-p,j-up(p,k))
                        if count<0:
                            break
                        if count==0 or count!=min(M,5*k-p-1,j-up(p+1,k)) or p*cap>=z:
                            ordered.append((mode,F,z if count==0 else min(z,p*cap),count))
                        if not count:
                            break
                    continue
                ordered.append((mode,F,z,M))
            new=[]
            if k in (1,2,3,4) and j+k<=12:
                adj=max(V0,max(c0+(p*l+q*H0)//Q+credit for (c0,p,q),credit in zip(lines1,gain1)))
                farlabel=(j,k,i,(adj-5550*step)//m,b,w)
                for mode,F,z,hfull in ordered:
                    adjust=F0-F if mode==460 else 0
                    bound=min(z,min(up(1000*(A-adjust-near[i]),s) for s,A in slopes))
                    new.append((max(489,mode),min(F,narrow-adjust),bound,hfull,label))
                    if mode!=495 and mode!=489:
                        cap=far if k==1 else far+inner if k==2 else z
                        if j==5 and k==2:
                            cap=min(cap,7405*step//10)
                        if k==1 and hfull==4 and min(z,cap)>0:
                            new.append((mode,F,0,4,farlabel))
                            hfull=3
                        new.append((mode,F,min(z,cap),hfull,farlabel))
            else:
                new=[tup+(label,) for tup in ordered]
            cuts=[]
            for mode,F,z,hfull,label in new:
                if k==0 and j in (6,7) and i>ceilings[j][0] and F<F0 and z>-89*step:
                    cuts.append((mode,F,-89*step,hfull,label))
            for mode,F,z,hfull,label in new+cuts:
                x=0
                if k==0 and j==7 and i>ceilings[j][0] and F<F0 and z>=-450*step:
                    x,F=1250,fx
                if k==0 and j==6 and i>ceilings[j][0] and F<F0 and z>=-450*step:
                    x,F=1250,fx6
                gamma=(588 if z>-89*step else 717) if x else lam
                cut=motion(mode)
                d,e,h=start_data(x,mode)[3:6]
                z0=up(1000*(F-d-(e*l+h*cut[i//100])//Q),gamma)
                slope=2*w
                quad=0
                if z>z0:
                    P=max(0,up(1000*Q*(F-d)-gamma*Q*z-1000*e*l,1000*h))
                    arr,second=moments(mode,x)
                    I=max((A*l-D*P)//Q for A,D in arr)+115*l*l//(1000*Q)
                    M2=max((A*l-D*P)//Q for A,D in second)-up(t*t,3*Q)
                    quad=max(0,r2*M2//(2*T1*m))
                    if I>0:
                        slope=max(0,up(8*w-4*(r2*I//(2*T1*m)),3))
                        if slope<2*w:
                            out.append(label+(2*w,up(z0,m),hfull))
                out.append(label+(slope,up(z,m),hfull,quad if slope<2*w else 0))
    return [x if len(x)==10 else x+(0,) for x in out]


def corner_test(rows,left,right,target,ell,rate,bonus):
    # c in thousandths, ell in hundredths, rate in thousandths.
    # Endpoints are thousandths of the cube root of N (zero denotes infinity).
    h=rat(radius,100*ell)
    lt(8*h,3,'lag sign')
    lt(h*rat(2150),rat(rate),'transfer slope')
    p=(16*(h-h**4)/9).hi()
    g=(h-5*h**4/2).hi()
    fourth=(8*h**4/3).hi()
    qq=(16*h**4/7).lo()
    endpoints=[]
    for n in (left,right):
        den=n or 1
        pen=up(3490660000*ell**2,den**2) if n else 0
        require(pen<7*Q and 7**3*10**6*10000<14137166*555**2,'zero endpoint')
        endpoints.append((2000*target if n else 0,1000*den,pen))
    require(0<=bonus<=106854,"full bonus")
    best=None
    for j,k,i,u,b,w,l,z,hfull,quad in rows:
        u-=up(100*bonus*(2+hfull),2*(12-j))
        bill=b+up(min(p*w,g*l+fourth*w-qq*quad),Q)+up(z*rate,1000)
        term=up(bill*target,1000)
        for num,den,pen in endpoints:
            v=5550*step+100*bonus+num*u//den
            require(v>0,"volume proxy")
            q=term+pen
            delta=(14137166*(Q//10**6)*v**2-q**3)//Q**2
            if best is None or delta<best[0]:
                best=(delta,j,k,i,pen)
    return best


def cuts99():
    ds=[0,6]
    for n in range(2,99):
        if n<=18:
            d=6*n-min(n*(n-1)//2-2*(n==7),(1000*n+42700)*n//16688,21 if n==8 else 1000)
        else:
            target=next(c for l,u,c,*_ in prev.panels if l**3<=n*10**9<u**3)
            d=strict_floor(n,target)
        ds.append(d)
    cuts=[ds[k]+ds[99-k]-133 for k in range(1,50)]
    print('LC IV deficit floors 1..98',*ds[1:])
    print('Original cut minima for 1..49',*cuts)
    require(cuts[:3]==[6,10,13] and cuts[26]==32 and cuts[-1]==36,'cuts')
    require(cuts[0]==6 and strict_floor(99,target5,10**9)==134,'site cut')
    require(132**3*10**9<=6213**3*99**2 and ds[-1]==133,'least case')
    return ds


panels5=[
    (4200, 4600, 6224, 642, 676, 63407),
    (4600, 4700, 6222, 652, 683, 67540),
    (4700, 4800, 6219, 661, 690, 71698),
    (4800, 4950, 6214, 676, 699, 78069),
    (4950, 5100, 6209, 691, 707, 84528),
    (5100, 5200, 6207, 700, 713, 88859),
    (5200, 5500, 6201, 732, 728, 102317),
    (5500, 6000, 6195, 762, 776, 106850),
    (6000, 7000, 6185, 807, 864, 106850),
    (7000, 8000, 6180, 885, 879, 106850),
    (8000, 10000, 6165, 961, 902, 106850),
    (10000, 12000, 6153, 1057, 945, 106850),
    (12000, 14000, 6144, 1174, 975, 106850),
    (14000, 16000, 6139, 1277, 987, 106850),
    (16000, 18000, 6137, 1375, 992, 106850),
    (18000, 20000, 6136, 1457, 996, 106850),
    (20000, 22000, 6136, 1534, 1000, 106373),
    (22000, 24000, 6136, 1607, 1003, 106850),
    (24000, 28000, 6138, 1710, 1002, 106850),
    (28000, 32000, 6141, 1865, 1004, 106850),
    (32000, 40000, 6145, 2039, 1004, 106850),
    (40000, 55000, 6153, 2367, 1003, 106850),
    (55000, 70000, 6163, 2626, 1008, 106850),
    (70000, 100000, 6163, 3010, 968, 106849),
    (100000, 150000, 6167, 3646, 1029, 106849),
    (150000, 250000, 6172, 4710, 989, 106850),
    (250000, 400000, 6179, 6621, 1017, 106850),
    (400000, 650000, 6186, 9057, 1027, 106850),
    (650000, 1000000, 6192, 12518, 1007, 106850),
    (1000000, 2000000, 6196, 16683, 1026, 106850),
    (2000000, 5000000, 6202, 26483, 1026, 106850),
    (5000000, 10000000, 6207, 48781, 1014, 106850),
]


def finite5():
    ds=cuts99()
    harmonic()
    require(74*10**9<4200**3<75*10**9,'prefix join')
    require(strict_floor(74,panels5[0][2])<=ds[74],'integer boost')
    require((2*panels5[0][2])**3<74*3000**3,'deletion')
    values=multiple(faces(net5()))
    rows=finite_rows(values,2)
    six=[row for row in rows if row[0]>=6]
    print('All and six-degree rows',len(rows),len(six))
    print('left right minN maxN target margin j k i penalty')
    last,c0=4200,panels5[0][2]
    for l,u,c,e,s,b in panels5:
        require(l==last and u>l and c>=6136 and (l>=24000 or c<=c0),'joins')
        best=corner_test(six if l<24000 else rows,l,u,c,e,s,b)
        print(l,u,up(l**3,10**9),up(u**3,10**9)-1,c,*best)
        require(best[0]>0,'finite panel')
        last,c0=u,c
    require(last==10000000 and 7**9<=last**3//10**9,'tail join')
    worst=next(z for z in panels5 if z[0]==20000)
    print('Same panel trial 6137',*corner_test(six,*worst[:2],6137,*worst[3:]))
    for g in (6217691120,6220000000,target5):
        for n in range(2,1000):
            d=ds[n] if n<75 else strict_floor(n,next(c for l,u,c,*_ in panels5
                                                 if l**3<=n*10**9<u**3))
            needed=strict_floor(n,g,10**9)
            if n in (27,57,99,110) or d<needed:
                print('Fixed goal N D required E-cap needed',g,n,d,needed,6*n-d,6*n-needed)
            if d<needed:
                print('First gap',g,n)
                break
        print('8000',g,strict_floor(8000,6136),strict_floor(8000,g,10**9))
    print('PASS C')


if __name__=='__main__':
    arc_checks()
    lc.reflection=polygon
    extension_prices()
    if Dmode:
        aggregate5()
    else:
        finite5()
