"""Supplement to LinkedCaps.md. Run alongside the unchanged check.py."""
import sys
from itertools import combinations
import check as old
from check import (Box, Q, B, step, lt, require, up, root, box, rat, T, pi,
                   sn, cs, at, ac, asi, tau, R, C, L, lens, corner, maxe, hlow, T0, T1,
                   start_data, profiles, motion, combinations_with_replacement,
                   bisect_left, lru_cache, radial)

require(sys.argv[1:] in (['C'],['D']), 'run separately with C and D')
Dmode=sys.argv[1]=='D'
radius=15880  # only in the finite chain
r=rat(100,63) if Dmode else rat(radius,10000)
a=ac(1/r)
sa,ca=sn(a),cs(a)
cot=ca/sa
r2=(r*r).hi()
if not Dmode:
    require(r2==(r*r).lo(),'exact radius square')
    lt(2/r,rat(1260),'coverage')
else:
    require(2*63*1000==1260*100,'coverage by continuity')

lt(rat(2518)*root(rat(3,8)),r,'truncation containment')
lt(root(2),r,'native containment')
# Reuse the original functions with one common radius for the entire run.
old.r,old.r2,old.a,old.sa,old.ca,old.cot=r,r2,a,sa,ca,cot

if Dmode:
    lt(2-2/root(5),rat(10515,10000)**2,'circle switch')
    lt(2*root(1-rat(10515,10000)**2/4)*sn(pi/5),1,'four common')
    fees=[269,247,224,195,197,213,151,133,112,85,60,42,28,18,10,8,6,0]
    bands=[(d,b) for (d,_),b in zip(old.bands,fees)]
    bands[3]=(10515,fees[3])
    bands[-1:]=[(12550,3),(12580,1),(12600,0)]
    bands=sorted(bands+[(12150,23),(12250,14),(12350,9),(12450,7)])
    require(len(bands)==24 and min(fees)>=0,'fee order')
    ceilings={6:(4146,4490),7:(3016,3402),8:(2431,2564)}
else:
    fees=[257,242,222,190,190,210,151,135,113,89,63,45,32,23,15,10,6,0]
    bands=[(d,b) for (d,_),b in zip(old.bands,fees)]
    bands[-1:]=[(12550,3),(12580,1),(12600,0)]
    require(len(bands)==20 and min(fees)>=0,'fee order')
    ceilings={6:(4142,4485),7:(3010,3395),8:(2428,2561)}
require(max(b for _,b in bands)==fees[0] and fees[5]==dict(bands)[10900],'rates')
lt(cs(tau/2)*root(3),2,'azimuth domain')
lt(rat(1260),cs(tau/2)*root(3),'middle sector excluded')
require(all(0<=b<=fees[0] and d<=12600 for d,b in bands),'endpoints')
require(all(u<v for (u,_),(v,_) in zip(bands,bands[1:])), 'band order')
print(sys.argv[1], 'bands', bands)
lam=350
small_cot=old.small_cot


def extras():
    data=[]
    for d0, b in bands:
        d=rat(d0,10000)
        delta=a-ac(d/r)
        h=R-delta
        area=T*(1-cs(h))
        t=ac(d/2)
        lt(pi/3-t,delta,'slide')
        lt(0,h,'small initial')
        lt(2*h,2*R,'small upper')
        w=T-2*(cs(R)*corner(R,t,h)+cs(h)*corner(h,t,R)+corner(R,h,t))
        X=cs(R+h)
        lt(d/4,X,'azimuth monotonicity')
        bound=(rat(1,2)-X**2)/(1-X**2)
        v=4 if bound.h<cs(T/5).l else 5
        lt(bound,cs(T/(v+1)),'mixed overlap count')
        o=rat(b*(5 if d0<=10520 else 4),2000)
        drop=area-v*w
        if b:
            lt(rat(260)*o,rat(800)*(rat(1260)-d),'annulus budget')
        lt(rat(195)+3*L,area,'planar drop')
        lt(rat(448),area,'split minimum')
        lt(rat(460)**2*(cs(delta)-cot*sn(delta)),(cs(delta)-d/2)/2,'mixed turn')
        lt(cs(a-delta)/sn(a-delta),small_cot,'mixed cotangent')
        if d0<=10900:
            lt(rat(489)**2*(cs(delta)-cot*sn(delta)),(cs(delta)-d/2)/2,'inner turn')
            lt(cs(a-delta)/sn(a-delta),rat(946),'inner cot')
            lt(rat(894),area,'inner split')
        if d0<=12000:
            lt(rat(477)**2*(cs(delta)-cot*sn(delta)),(cs(delta)-d/2)/2,'middle turn')
            lt(cs(a-delta)/sn(a-delta),rat(1155),'middle cot')
            lt(rat(598),area,'middle split')
        if d0<=10520:
            lt(rat(495)**2*(cs(delta)-cot*sn(delta)),(cs(delta)-d/2)/2,'ring turn')
            lt(cs(a-delta)/sn(a-delta),rat(885),'ring cot')
            lt(rat(1002),area,'ring split')
        mode=495 if d0<=10520 else 489 if d0<=10900 else 477 if d0<=12000 else 460
        data.append((drop.lo(),o.hi(),mode,d0,b,area.lo()))
    lt(1-1/(2*rat(1200)**2), cs(R)**2,'low crossing')
    lt(1-1/(2*rat(1260)**2), cs(R)*cs(R-(a-ac(rat(1200)/r))/2),'high crossing')
    # Verify directly on the finite bands.
    lt(2*(a-ac(rat(1260)/r)),pi/3,'slide range')
    for (d0,_),(d1,_) in combinations_with_replacement(bands,2):
        d,e=rat(d0,10000),rat(d1,10000)
        lt((d*d+e*e-1)/(2*d*e),cs(pi/3-2*a+ac(d/r)+ac(e/r)),'two slides')
        v1=ac(d/r)
        v2=ac(e/r)
        diff=v1-v2 if d0<d1 else box(0)
        lt(2*rat(489 if d1<=10900 else 460)**2*sn(v1)*sn(v2)/sa**2,
           cs(diff)-(d*d+e*e-1)/(2*d*e),'extra-extra turn')
    return data
def tables():
    tabs=[]
    for which in (0,1170,1190,1200,1210,1215,1220,1225,1230,1235,1240,1245,1250,1255,1258):
        x=R if not which else asi(rat(which,2000))
        b=T*(1-cs(x))
        l=lens(x,box(1))
        t=box(0) if not which else 3*tau*cs(x)-pi+3*l/2
        lt(2*t,l,'edge dominance')
        lt(x,pi/4,'fourfold exclusion')
        lt(x,ac(1/root(3)),'unit triangle')
        costs=[0]*8201
        last=10000
        for i,(s,fee) in enumerate(bands):
            d=rat(last,10000)
            last=s
            if d.l>=(2*sn(x)).h or (which and d.l>=rat(which).h):
                continue
            loss=lens(x,d)
            if not which:
                lt(loss,rat(lam)*rat(fee),'initial link slope')
            if which==1250:
                lt(loss,rat(950 if Dmode else 810)*rat(fee),'wide lens')
            h=loss.hi()
            for p in range(fee,len(costs)):
                costs[p]=max(costs[p],costs[p-fee]+h)
        require(all(u<=v for u,v in zip(costs,costs[1:])),'knapsack order')

        tabs.append((b,l,t,profiles(which,500),costs))
    return tabs


def four(d0,drop):
    # In the sixth band with four common neighbours, a fifth ordinary
    # overlap is outside projection .490, by its five angular gaps.
    if 11100<=d0<=12600:
        # Lower endpoint per band, including half-steps in D.
        prev=dict((d,bands[i-1][0]) for i,(d,b) in enumerate(bands))
        d=rat(d0,10000)
        u=rat(prev[d0],20000)
        h=R-a+ac(d/r)
        X=cs(R+h)
        def angle(x,y):
            return ac((rat(1,2)-x*y)/root((1-x*x)*(1-y*y)))
        lt(X,u,'common overlap')
        if (3*angle(u,u)+2*angle(X,u)).l>T.h:
            sep=ac(d/2)
            w=T-2*(cs(R)*corner(R,sep,h)+cs(h)*corner(h,sep,R)+corner(R,h,sep))
            return max(drop,(T*(1-cs(h))-4*w).lo())
        return drop
    if d0!=10900:
        return drop
    d=rat(d0,10000)
    u=rat(535)
    t=rat(490)
    def gap(x,y):
        return ac((rat(1,2)-x*y)/root((1-x*x)*(1-y*y)))
    lt(T,3*gap(u,u)+2*gap(t,u),'four common bearings')
    h=R-a+ac(d/r)
    lt(cs(R+h),u,'four touch')
    lt(cs(R+h),t,'fifth bound')
    sep=ac(t)
    w=T-2*(cs(R)*corner(R,sep,h)+cs(h)*corner(h,sep,R)+corner(R,h,sep))
    sep=ac(d/2)
    w4=T-2*(cs(R)*corner(R,sep,h)+cs(h)*corner(h,sep,R)+corner(R,h,sep))
    return max(drop,(T*(1-cs(h))-4*w4-w).lo())


def line(data,s,j,k,planar=False,only=None):
    # s in thousandths. Bound on s O minus the sum of individual costs, in Q.
    def vals(row):
        drop,o,mode,d0,b,area=row
        if planar:
            drop=area-3*L.hi()
        v=up(s*o,1000)-drop
        return (v if d0>10520 else up(s*2*b*step,1000)-drop,v)
    d=[vals(r) for r in data if only is None or r[3]<=only]
    u,w=map(max,zip(*d))
    five=min(k,1 if j<8 else k) if j>=5 else 0
    # If any first-three payments have five common sites, the payer receives
    # the ring price. Even for multiple rings take this credit only once.
    low=0 if planar else lam
    if five==1:
        w=max(max(vals(r)[1]-(s-low)*min(fees[:6])*step//1000
                  if r[3]<=10514 else vals(r)[1] for r in data
                  if only is None or r[3]<=only),u)
    return k*u+five*(w-u)


sat={}
with_full={}
def net_table():
    data=extras()
    tabs=tables()
    mix=profiles(0,460)
    prof={m0:profiles(0,m0) for m0 in (477,489,495)}
    prof[460]=mix
    ext=[(four(d0,d),o,prof[mode],min(fees[:6])*step if d0<=10514 else 0,d0)
         for d,o,mode,d0,b,area in data]+[
         (d,2*b*step,prof[mode],0,d0) for d,o,mode,d0,b,area in data if d0<=10514]
    ext+=[(d,3*b*step//2,prof[mode],0,d0) for d,o,mode,d0,b,area in data if 10900<=d0<=12600]
    fee=dict(bands)
    values={}
    outside=max(o for _,o,_,d,_,_ in data if d>10900)
    inside=max(o if d>10514 else max(2*b*step,o-min(fees[:6])*step)
               for _,o,_,d,b,_ in data)
    for j,t in enumerate(maxe):
        m=12-j
        base=(2*T-j*C+t*L).hi()
        planar=(2*T-j*C+max(t,3*j-6)*L).hi()
        cases=[]
        for s in ([1] if j in (6,7,8) else [0,1] if j in (9,10) else [0]):
            tri=1 if j==6 else 2 if j==7 else 0 if j<=3 else 2*j-14 if j in (9,10) and s==0 else max(0,2*(t-s)-4*j+8)
            cases.append([((2*T-j*b+(t-s)*l-tri*tr).hi(),f,K)
                          for b,l,tr,f,K in tabs])
        rows=[[] for _ in range(6)]
        lines={}
        for k in range(1,6):
            lines[k]=[]
            for s in [lam,550,650,750,850,950,1050,1200,1500,2000,3000]:
                A=planar+line(data,s,j,k,True)
                if k<5:
                    A=min(A,base+line(data,s,j,k)+L.hi()*k*(k-1)//2)
                elif any(s*o>1000*(area-3*L.hi()) for _,o,_,_,_,area in data):
                    continue
                lines[k].append((s,A))
        strong={k:[(s,base-L.lo()+line(data,s,j,k)+L.hi()*k*(k-1)//2) for s,A in lines[k]] for k in (2,3,4)}
        for i in range(12567):
            if tabs[0][3][i]>planar:
                break
            need=min(max(bisect_left(K,f[i]-a0) for a0,f,K in c) for c in cases)
            plain=need*step
            if j in (6,7,8):
                strip,fan=ceilings[j]
                if i<=strip:
                    need=0
                elif i<=fan:
                    need=min(fees[5],need)
            # In D the saturated nonfan at j=8, k=0 is charged analytically.
            zero_need=need
            if Dmode and j==8:
                zero_need=max(need,min(plain//step,fees[5]))
            rows[0].append(-zero_need*step)
            if mix[i]>planar-195*step:
                continue
            net=-100*Q
            special=-100*Q
            minus=-100*Q
            for d,o,profile,g,d0 in ext:
                pay=max(g,need*step,(profile[i]-base+d)*1000//lam)
                if j in (6,7,8):
                    pay=max(pay,plain,(profile[i]-base+d+L.lo())*1000//lam)
                    if i<=fan:
                        # A saturated link has at most two common rays per extra.
                        value=fee[d0]*step-max(need*step,(profile[i]-base+d)*1000//lam,fees[5]*step if i>(2329 if j==8 else strip) else 0)
                        special=max(special,value)
                        minus=max(minus,value-fee[d0]*step//2)
                net=max(net,o-pay)
                minus=max(minus,o-pay-fee[d0]*step//2)
            with_full[j,i]=minus
            sat[j,i]=special
            rows[1].append(min(max(net,special),min(up(1000*(A-mix[i]),s) for s,A in lines[1])))
            for k in range(2,6):
                if mix[i]>planar-195*step*k:
                    break
                lim=min(up(1000*(A-mix[i]),s) for s,A in lines[k])
                if k<5:
                    lim=min(lim,k*fees[0]*5*step//2-need*step)
                    if j in (6,7,8):
                        lim=min(lim,max(k*fees[0]*step-need*step,min(up(1000*(A-mix[i]),s) for s,A in strong[k])))
                if k==2:
                    lim=min(lim,max(inside+outside,min(up(1000*(A-prof[489][i]),s) for s,A in lines[k])))
                rows[k].append(min(lim,800*step*m))
        for k,row in enumerate(rows):
            require(all(x>=z for x,z in zip(row,row[1:])),('monotonicity',j,k))
            if row:
                values[j,k]=row
    return values


def inspect(values,rate=1000):
    best=[]
    for j in range(12):
        top=[]
        for k in range(6):
            opts=[]
            for i,w in enumerate(values.get((j,k),[])):
                u=max(i*step,min(T1,(i+1)*step))
                cost=up(r2*u*(2*T1-u),2*T1*Q)+up(rate*w,1000)
                opts.append((up(cost,12-j),k,i,w))
            if opts:
                top.append(max(opts))
        best.append(max(top))
        if j>=5:
            print(j,sorted(top,reverse=True)[:3])
    return max(best)[0]


def registry():
    def dot(x, y):
        return sum(s*t for s, t in zip(x, y))

    def cross(x, y):
        return tuple(x[i-2]*y[i-1]-x[i-1]*y[i-2] for i in range(3))

    def ray(x, y, k):
        c, s = box(1), box(0)
        for _ in range(abs(k)):
            c, s = (c-2*root(2)*s)/3, (s+2*root(2)*c)/3
        return tuple(u/2+c*(v-u/2)+(s if k > 0 else -s)*w
                     for u, v, w in zip(x, y, cross(x, y)))

    x = (box(1), box(0), box(0))
    y = (rat(1, 2), root(3)/2, box(0))
    def common(u,v):
        d=dot(u,v)
        if d.h < -B//2:
            return
        h=tuple((r+s)/(2+2*d) for r,s in zip(u,v))
        z=1-dot(h,h)
        if z.h<0:
            return
        g=root(Box(max(0,z.l),z.h)/(1-d*d))
        for s in (-1,1):
            yield tuple(p+s*g*t for p,t in zip(h,cross(u,v)))


    total=[0,0]
    def planes(pts):
        total[0]+=1
        for u,v,w in combinations(pts,3):
            total[1]+=1
            normal=cross(tuple(i-j for i,j in zip(u,v)),tuple(i-j for i,j in zip(u,w)))
            z=2*dot(normal,u)/dot(normal,normal)
            e=tuple(z*i for i in normal)
            d2=dot(e,e)
            if d2.h<=B or d2.l>(rat(1260)**2).h:
                continue
            require(any((2*dot(e,p)-d2).l>0 for p in pts),'feasible three-contact extra')
    def audit(pts):
        planes(pts)
        n=len(pts)
        dots={}
        lenses={}
        for i,k in combinations(range(n),2):
            p=dot(pts[i],pts[k])
            if p.h<(2*ca*ca-1).l:
                continue
            lt(rat(1,3),p,'fan close dots')
            d=root(2-2*p)
            dots[i,k]=p
            lenses[i,k]=lens(a,d)
        # Close triangles, no close K4. It suffices to subtract their
        # intersections inside the triangles. The angular sectors and
        # bisected pair lenses are contained on the corresponding sides.
        free=2*T-n*T*(1-ca)+sum(lenses.values())
        for i,k,h in combinations(range(n),3):
            edges=((i,k),(i,h),(k,h))
            if any(e not in dots for e in edges):
                continue
            u,v,w=(dots[e] for e in edges)
            S=2*at(root(1+2*u*v*w-u*u-v*v-w*w)/(1+u+v+w))
            free-=ca*S-pi*(1-ca)+sum(lenses[e] for e in edges)/2
        return free

    lt(asi(2*sa/root(3)),ac(rat(7,16)),'lens aperture')
    lt(root(rat(3,8)),ca,'opposite side clearance')
    lt(ca,root(rat(5,9)),'triangle covered')
    rim=[ray(x,y,i) for i in range(5)]
    six=[x]+rim
    lt(audit(six),rat(ceilings[6][1]),'six fan')
    d=root(2-2*dot(rim[0],rim[4]))
    lt(rat(1070),d,'fan gap')
    lt(d,rat(1090),'fan gap')
    counts=[0,0]
    highs=[0,0]
    def extend(pts):
        for u,v in combinations(pts,2):
            for p in common(u,v):
                if any(dot(p,q).l>B//2 for q in pts):
                    continue
                extra=pts+[p]
                idx=len(extra)-7
                counts[idx]+=1
                highs[idx]=max(highs[idx],audit(extra).hi())
                if not idx:
                    extend(extra)
    extend(six)

    print('Fan extensions and upper areas',counts,highs)
    require(counts==[5,30] and highs[0]<(ceilings[7][1]+1)*step and
            highs[1]<(ceilings[8][1]+1)*step,'fan upper areas')
    tr=[x,y,rim[1]]
    def opposite(u,v,w):
        return tuple(2*(t+s)/3-p for p,t,s in zip(u,v,w))
    star=tr+[opposite(tr[i],tr[i-1],tr[i-2]) for i in range(3)]
    planes(star)
    for n in range(3,8):
        tr.append(opposite(*tr[-3:]))
        j=len(tr)
        if j>=6:
            planes(tr)
            for i,k in combinations(range(j),2):
                if k-i>2:
                    lt(dot(tr[i],tr[k]),2*ca*ca-1,'strip gap')
            w=lens(a,box(1))
            y0=2*T-j*T*(1-ca)+(2*j-3)*w-(j-2)*(3*tau*ca-pi+3*w/2)
            lt(y0,rat(ceilings[j][0] if j<8 else 1900),'strip area')
    square=[(3,0,3),(0,3,3),(0,-3,3),(-3,0,3),(4,1,-1),(1,4,-1),(3,-3,0),(-3,3,0)]
    planes([tuple(box(q)/root(18) for q in p) for p in square])
    require(total==[41,20+5*35+30*56+20+20+35+56+56],'plane coverage')
    print('Configurations and triples',total)


def hexarea(t):
    z=asi(1/root(3*(t*t-1)))
    return T*t*t-12*t*(t*at(t*sn(z)/cs(z))-z)


def squarearea(t):
    return hexarea(t)+2*t*(pi-2*tau)


def cut():
    lt(squarearea(r)/r**2,rat(ceilings[8][0]+1),'paired columns')
    lt(tau/2,ac(2/(r*root(3))),'column overlap')
    # z is the unsigned axial coordinate of the extra direction.
    # v is latitude height on the same side of the equator.
    amin=10*Q
    for i in range(21):
        z1,z2=rat(30*i),rat(30*i+30)
        az=ac((rat(1260)-z1)/root(3*(1-z1**2)))
        area=0
        for j in range(12):
            v1,v2=rat(50*j),rat(50*j+50)
            w=ac((2/r-v2)/root(3*(1-v2*v2)))
            lt(tau+w+rat(500),pi,'free interval')
            if (z1*v1+root((1-z2*z2)*(1-v2*v2))*cs(rat(500))).l>(rat(1260)/r).h:
                area+=max(0,500*step-max(0,w.hi()-az.lo()))
        amin=min(amin,area//20)
    print('Square cut',amin)
    require(amin>=(ceilings[8][0]+1-2329)*step,'square extra')


def ceiling_checks():
    def q(t,a):
        return a-a*a/(2*T*t*t)
    beta=q(r,squarearea(r))/4
    def bracket(b,n):
        lt((b*rat(n,10**9))**3,144*pi,'limit lower')
        lt(144*pi,(b*rat(n+1,10**9))**3,'limit upper')
        print('Price times 1e8',b.lo(),b.hi(),'coefficient times 1e9',n,n+1)
    lt(rat(123459833,Q),beta,'room')
    lt(rat(1234867871698,10**12),beta,'exact price lower')
    lt(beta,rat(1234867871699,10**12),'exact price upper')
    bracket(beta,6216562392)
    lt(squarearea(r)/r,4,'half area')
    breaks=[r,rat(1733),rat(1930),rat(2400),rat(3300)]
    for u,v in zip(breaks,breaks[1:]+[None]):
        lower=squarearea(v)/v if v else 2*(pi-2*tau)
        upper=box(0)
        for i in range(128):
            x=rat(i,128)
            y=rat(i+1,128)
            h=u*u-y*y
            upper+=4*(2-x)*u*u/(128*h*root(3*h-(2-x)**2))
        lt(upper,lower,'positive derivative')
        print('Derivative floor times 1e8',(lower-upper).lo())
    print('Four rows, fixed radii 100/63, 1.588, 1.670')
    for t,n in ((r,6613085254),(rat(1588),6610059883),(rat(1670),6279030543)):
        lt(t,root(3),'bisector upper')
        lt(1/root(t*t-1),cs(tau/2),'bisector lower')
        lt(tau/2,ac(2/(t*root(3))),'overlap')
        h=hexarea(t)
        bracket((q(t,h+2*t*tau)+q(t,h+2*t*(pi-tau)))/11,n)


def pair_integrals():
    out=[0]*13
    total=0
    for i in range(1155,1240):
        s=rat(i)
        u=ac(1/s)
        lt(pi/6,u,'unit overlap')
        lt(u,pi/4,'at most three')
        total+=(s*s*lens(u,box(1))).lo()
        if (i+1)%20==0:
            out[(i+1-1000)//20]=2*total//3000
    return out


@lru_cache(None)
def lags(m0,x):
    d,e,h=start_data(x,m0)[3:6]
    result=[]
    for n in ((1370,1500,1600,1710) if x else (1710,1850,1950,2100,2200,2400)):
        v=rat(n)
        s,c=sn(v/2),cs(v/2)
        A=4*s*s-8*s**3/3
        D=v*A-2*(v-sn(v))+rat(8,3)*(rat(4,3)-2*c+2*c**3/3)
        lt(pi*A,rat(e,h)*D,'terminal area slope')
        lt(2*D*rat(810 if x else lam)/rat(h,Q)*r**2/(2*T)*4/3,rat(2100 if x else 1200),'receipt slope')
        result.append(((T*A).lo(),(2*D).hi()))
    return result


def finite_rows(values,width=10):
    # Tuple fields after the labels are volume increment, q, a^2/S,
    # coefficient of r/ell from crossings, and signed transfer. Per missing ray.
    out=[]
    data=extras()
    gains=pair_integrals()
    ordinary=profiles(0,500)
    near_limit=max(o for _,o,_,d,_,_ in data if d>10900)+max(
        o if d>10514 else max(2*b*step,o-min(fees[:6])*step)
        for _,o,_,d,b,_ in data)
    ux=asi(rat(1250,2000))
    lx=lens(ux,box(1))
    fx=(2*T-7*T*(1-cs(ux))+10*lx-2*(3*tau*cs(ux)-pi+3*lx/2)).hi()
    fx6=(2*T-6*T*(1-cs(ux))+8*lx-(3*tau*cs(ux)-pi+3*lx/2)).hi()
    for (j,k),net in values.items():
        m=12-j
        lines=radial(12 if k==5 else min(j+k,12))
        if 5<=j<=9 and k<=2:
            mode=500 if k==0 else 460
            F0=(2*T-j*C+maxe[j]*L).hi()+line(data,lam,j,k)+L.hi()*k*(k-1)//2
            if k==1:
                high=[(mode,(2*T-j*C+maxe[j]*L).hi()+line(data,lam,j,1,only=upto),
                       max(o for _,o,_,d,_,_ in data if d>upto))
                      for mode,upto in [(477,12000),(489,10900),(495,10520)]]
            # terminal parent Y is below 6.2 by the global area comparison
            u,v,w=start_data(0,mode)[:3]
            require(u+v*62//10+w*hlow(6200*step)//Q>(2*T-5*C+9*L).hi(),'parent size')
        inc=1 if k==0 and 5<=j<=9 else width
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
            if not (5<=j<=9 and k<=2 and 1000<=i<6100):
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
            # Each variant (mode, initial allowance, net ceiling) covers
            # a subclass, with overestimates allowed outside that subclass.
            mode=500 if k==0 else 460
            F=F0
            ceiling=ceilings.get(j)
            if ceiling and i>ceiling[1]:
                F-=L.lo()
            variants=[(mode,F,Z)]
            if k==0 and ceiling and ceiling[0]<i<=ceiling[1] and Z>-fees[5]*step:
                variants=[(500,F,-fees[5]*step),(500,F-L.lo(),Z)]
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
                bound=sat[j,i] if k==1 else 2*max(fees)*step
                variants=[v for mm,ff,zz in variants for v in (
                         [(mm,ff-L.lo(),zz),(mm,ff,bound)] if zz>bound
                         else [(mm,ff,zz)])]
            ordered=[]
            for mode,F,z in variants:
                if k==1 and z>with_full[j,i]:
                    ordered.append((mode,F,z,0))
                    z=with_full[j,i]
                if 1<=k<=2 and z>0:
                    # For z above a threshold given by p payments, at least p+1
                    # receiver slots cannot belong to exceptional full sites.
                    p=max(0,2*z//(max(fees)*step)-1)
                    count=min(5*k-p-1,j-up(p+1,k))
                    require(0<=count<=M,'receiver count')
                    if count<M:
                        ordered.append((mode,F,p*max(fees)*step//2,M))
                        ordered.append((mode,F,z,count))
                        continue
                ordered.append((mode,F,z,M))
            for mode,F,z,hfull in ordered:
                x=0
                if k==0 and j==7 and i>ceilings[j][0] and F<F0 and z>=-450*step:
                    x,F=1250,fx
                if k==0 and j==6 and i>ceilings[j][0] and F<F0 and z>=-450*step:
                    x,F=1250,fx6
                gamma=810 if x else lam
                cut=motion(mode)
                d,e,h=start_data(x,mode)[3:6]
                z0=up(1000*(F-d-(e*l+h*cut[i//100])//Q),gamma)
                slope=2*w
                if z>z0:
                    P=max(0,up(1000*Q*(F-d)-gamma*Q*z-1000*e*l,1000*h))
                    I=max((A*l-D*P)//Q for A,D in lags(mode,x))
                    if I>0:
                        slope=max(0,up(8*w-4*(r2*I//(2*T1*m)),3))
                        if slope<2*w:
                            out.append(label+(2*w,up(z0,m),hfull))
                out.append(label+(slope,up(z,m),hfull))
    return out


def corner_test(rows,left,right,target,ell,rate,bonus):
    # c in thousandths, ell in hundredths, rate in thousandths.
    # Endpoints are tenths of the cube root of N (zero denotes infinity).
    h=rat(radius,100*ell)
    lt(8*h,3,'lag sign')
    lt(h*rat(2150),rat(rate),'transfer slope')
    p=(16*(h-h**4)/9).hi()
    h=h.hi()
    endpoints=[]
    for n in (left,right):
        den=n or 1
        pen=up(349066*ell**2,den**2) if n else 0
        require(pen<7*Q and 7**3*10**6*10000<14137166*555**2,'zero endpoint')
        endpoints.append((20*target if n else 0,1000*den,pen))
    require(0<=bonus<=106854,"full bonus")
    best=None
    for j,k,i,u,b,w,l,z,hfull in rows:
        u-=up(100*bonus*(2+hfull),2*(12-j))
        bill=b+up(min(p*w,h*l),Q)+up(z*rate,1000)
        term=up(bill*target,1000)
        for num,den,pen in endpoints:
            v=5550*step+100*bonus+num*u//den
            require(v>0,"volume proxy")
            q=term+pen
            delta=(14137166*(Q//10**6)*v**2-q**3)//Q**2
            if best is None or delta<best[0]:
                best=(delta,j,k,i,pen)
    return best


chains=[
    [(27, 32, 6085, 551, 690, 319),
     (32, 37, 6085, 584, 690, 272),
     (37, 42, 6085, 605, 699, 106850),
     (42, 46, 6085, 640, 732, 106850),
     (46, 50, 6085, 678, 746, 106850),
     (50, 54, 6085, 713, 763, 103150),
     (54, 58, 6085, 750, 769, 106850),
     (58, 62, 6085, 785, 779, 106850),
     (62, 66, 6085, 819, 787, 106850),
     (66, 70, 6085, 853, 795, 106850),
     (70, 76, 6085, 898, 798, 106850),
     (76, 82, 6085, 945, 808, 106850),
     (82, 89, 6085, 970, 825, 106778),
     (89, 96, 6085, 986, 847, 104937),
     (96, 103, 6085, 998, 863, 106793),
     (103, 110, 6085, 1041, 877, 106850),
     (110, 117, 6085, 1086, 889, 106850),
     (117, 124, 6085, 1116, 901, 106850),
     (124, 131, 6085, 1131, 911, 106850),
     (131, 138, 6085, 1156, 921, 106801),
     (138, 145, 6085, 1196, 931, 106850),
     (145, 152, 6085, 1235, 941, 106850),
     (152, 159, 6085, 1273, 949, 106850),
     (159, 166, 6085, 1311, 958, 106850),
     (166, 174, 6085, 1352, 965, 106850),
     (174, 182, 6085, 1363, 971, 106850),
     (182, 190, 6085, 1377, 975, 106850),
     (190, 198, 6085, 1416, 977, 106850),
     (198, 206, 6085, 1454, 977, 106850),
     (206, 214, 6085, 1490, 976, 106850),
     (214, 222, 6085, 1519, 982, 106850),
     (222, 230, 6085, 1547, 987, 106850),
     (230, 240, 6085, 1578, 979, 106848),
     (240, 252, 6085, 1616, 985, 106850),
     (252, 265, 6085, 1664, 984, 106850),
     (265, 280, 6085, 1721, 987, 106850),
     (280, 300, 6085, 1786, 985, 106850),
     (300, 325, 6085, 1870, 982, 106850),
     (325, 355, 6085, 1973, 983, 106850),
     (355, 395, 6085, 2093, 984, 106850),
     (395, 450, 6085, 2247, 979, 106850),
     (450, 520, 6085, 2451, 979, 106850),
     (520, 650, 6085, 2700, 977, 106850),
     (650, 900, 6085, 3133, 984, 106850),
     (900, 1400, 6085, 3893, 978, 106850),
     (1400, 2400, 6085, 5226, 978, 106850),
     (2400, 5000, 6085, 7061, 981, 106850),
     (5000, 0, 6085, 14338, 987, 106807)],
    [(1000, 0, 6120, 4713, 979, 106790)],
    [(2000, 0, 6140, 6711, 980, 106850)],
    [(5000, 0, 6160, 14338, 987, 106807)],
    [(20000, 0, 6175, 27330, 987, 106850)],
    [(100000, 0, 6185, 79954, 985, 106850)]]


def main():
    registry()
    cut()
    if Dmode:
        ceiling_checks()
        beta=inspect(net_table())
        print('Others per missing ray in units of 1e-8',beta)
        require(beta<=123459833,'nonsquare bound')
    else:
        old.prefix()
        target=chains[0][0][2]
        require(target==6085 and len(chains[0])==48,'target and panel count')
        require(19*1000<27**3<=20*1000 and chains[0][0][0]==27,'bridge')
        require(9*target>54000 and 9*target<55000,'order 27')
        require(19*(3*1000)**3>target**3,'deletion')
        for n in range(2,20):
            d=6*n-min(n*(n-1)//2-2*(n==7),(1000*n+42700)*n//16688,21 if n==8 else 1000)
            print('Small',n,d,(1000*d)**3-target**3*n*n)
            require((1000*d)**3>target**3*n*n,'small')
        rows=finite_rows(net_table(),2)
        core=[row for row in rows if row[0]>=5]
        print('Finite and restricted rows',len(rows),len(core))
        print('left right target min_cube_gap_1e-8 j k area_bin penalty_1e-8')
        for idx,chain in enumerate(chains):
            n,_,t,*_=chain[0]
            print('Starting N',up(n**3,1000))
            for row in chain:
                l,b,c,*_=row
                require(l==n and c==t and (b>l or not b),'chain')
                best=corner_test(rows if idx else core,*row)
                print(l,b,c,*best)
                require(best[0]>0,'finite bound')
                n=b
            require(n==0,'infinity')
        test=next(row for row in chains[0] if row[0]==124)
        fail=corner_test(core,*test[:2],6086,*test[3:])
        require(fail[0]<-1,'frozen comparison')
        print('Frozen table only, 6086 at 124 to 131',*fail)
    print('PASS',sys.argv[1])


if __name__=='__main__':
    main()
