"""Fees, mixed caps and initial areas at the common radius r=1.588."""
from itertools import combinations
import intervals as old
from intervals import (Box, Q, B, step, lt, require, up, root, box, rat, T, pi, r, a, sa, ca, cot,
                   sn, cs, at, ac, asi, tau, R, C, L, lens, corner, maxe, hlow, T0, T1,
                   start_data, profiles, motion, combinations_with_replacement,
                   bisect_left, radial)

radius=15880
require(r.l==rat(radius,10000).l and r.h==rat(radius,10000).h,'common radius')
r2=(r*r).hi()
require(r2==(r*r).lo(),'exact radius square')
lt(2/r,rat(1260),'coverage')
lt(rat(2518)*root(rat(3,8)),r,'truncation containment')
lt(root(2),r,'native containment')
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
print('Fee bands', bands)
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
                lt(loss,rat(810)*rat(fee),'wide lens')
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
