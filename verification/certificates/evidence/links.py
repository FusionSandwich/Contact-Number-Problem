"""Saturated links, their openings and the net tables."""
from fees import (radius, box, Box, B, Q, step, T, T0, T1, pi, L, C, r, r2,
                  root, rat, up, lt, require, a, sa, ca, cs, sn, at, ac, tau, lens, asi,
                  lam, extras, bands, tables, four, profiles, maxe, radial, squarearea,
                  line, start_data, hlow, ceilings, sat, with_full, fees, motion, cut,
                  combinations, bisect_left)


def extension_prices():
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
        if n==8 and free.hi()>=2400*step:
            small=[p for p in dots.values() if p.h<B//2 and (2-2*p).h<(rat(1170)**2).l]
            require(len(small)>=2,'second nonunit pair')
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
        if j==5:
            planes(tr)
            w=lens(a,box(1))
            lt(2*T-5*T*(1-ca)+7*w-3*(3*tau*ca-pi+3*w/2),rat(5273),'five strip')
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
    require(total==[42,10+20+5*35+30*56+20+20+35+56+56],'plane coverage')
    print('Configurations and triples',total)


need_plain={}
def improved_net():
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
            tri=2 if j in (6,7) else 0 if j<=3 else 2*j-14 if j in (9,10) and s==0 else max(0,2*(t-s)-4*j+8)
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
        if j in (5,6,7,8):
            # Every saturated link has at most two common contacts per extra.
            inner_sat={}
            for k in (2,3,4):
                inner_sat[k]=[]
                for s,A in lines[k]:
                    q=max(up(s*b*step,1000)-d for d,o,mode,d0,b,area in data if d0<=10900)
                    inner_sat[k].append((s,base+k*q+L.hi()*k*(k-1)//2))
        for i in range(12567):
            if tabs[0][3][i]>planar:
                break
            need=min(max(bisect_left(K,f[i]-a0) for a0,f,K in c) for c in cases)
            plain=need*step
            if j in (6,7,8):
                need_plain[j,i]=plain
            if j in (6,7,8):
                strip,fan=ceilings[j]
                if i<=strip:
                    need=0
                elif i<=fan:
                    need=min(fees[5],need)
            # Below the strip ceiling the two-square link keeps the row at zero.
            # compare.limit restores the receipts at the other links.
            zero_need=need
            if j==8 and strip<i<=fan:
                zero_need=max(zero_need,min(plain//step,fees[5]+fees[9]))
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
                        if j==8 and i>=2400:
                            value=min(value,(fee[d0]-fees[5]-fees[9])*step)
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
                    if j in (5,6,7,8):
                        upper=k*fees[0]*step-need*step
                        upper=min(upper,max(((k-1)*fees[0]+fees[6])*step-need*step,
                                       min(up(1000*(A-prof[489][i]),s) for s,A in inner_sat[k])))
                        if j==8 and i>=2400:
                            upper=min(upper,(k*fees[0]-fees[5]-fees[9])*step)
                        lim=min(lim,max(upper,min(up(1000*(A-mix[i]),s) for s,A in strong[k])))
                if k==2:
                    lim=min(lim,max(inside+outside,min(up(1000*(A-prof[489][i]),s) for s,A in lines[k])))
                rows[k].append(min(lim,800*step*m))
        for k,row in enumerate(rows):
            require(all(x>=z for x,z in zip(row,row[1:])),('monotonicity',j,k))
            if row:
                values[j,k]=row
    return values


def fan_loss():
    # Integral of 1-p above the meridional cutoff. p points away from the hub.
    total=box(0)
    for length,k in [(tau/2,8),((T-4*tau)/2,2)]:
        for i in range(80):
            v=root(3)*cs(length*(i+1)/80)/2
            lt(ca,ca/2+v*sa,'hub end')
            lo,hi=0,5000
            while hi-lo>1:
                m=(lo+hi)//2
                p=rat(m,10000)
                if (v*root(1-p*p)-p/2).l>ca.h:
                    lo=m
                else:
                    hi=m
            p=rat(lo,10000)
            lt(ca,v*root(1-p*p)-p/2,'rim end')
            total+=length*k*(1-p)**2/160
    print('Six fan loss upper',total.hi())
    return total.hi()


def square_loss():
    # Integral of 1 minus projection on the outward horizontal bisector.
    pos=box(0)
    for j in range(100):
        x=rat(j+1,100)
        angle=tau+ac((2-x)/(root(3)*root(r*r-x*x)))
        lt(pi/2,angle,'bearing')
        lt(angle,pi,'margin')
        pos+=4*sn(angle)*root(1-(x/r)**2)/(100*r)
    loss=(squarearea(r)/(r*r)-pos).hi()
    print('Square loss',loss)
    return loss


def savings(b):
    d=rat(b)
    res=[]
    for i in range(100,126,2):
        t=rat(i,100)
        cut=(t**3-d**3)/3-d*(t*t-d*d)/2 if i*10>b else box(0)
        res.append((T*((t**3-1)/3-(t*t-1)/2-cut)).lo())
    return res


def gains4():
    # The origin plus three more centres in a ball require t >= sqrt(3/2).
    out=[0]*13
    total=0
    for i in range(1155,1240):
        t=rat(i)
        value=(t*t*lens(ac(1/t),box(1))).lo()
        total+=(3 if 2*(i+1)**2<=3000000 else 2)*value
        if (i+1)%20==0:
            out[(i+1-1000)//20]=total//3000
    print('Unit-pair credit at 1.24',out[-1])
    return out


def strict_floor(n,target,unit=1000):
    a,b=0,7*n
    while b-a>1:
        m=(a+b)//2
        if (unit*m)**3<=target**3*n*n:
            a=m
        else:
            b=m
    require((unit*a)**3<=target**3*n*n<(unit*b)**3,'integer rounding')
    return b


def dot(x,y):return sum(a*b for a,b in zip(x,y))
def sub(x,y):return tuple(a-b for a,b in zip(x,y))
def cross(x,y):return tuple(x[i-2]*y[i-1]-x[i-1]*y[i-2] for i in range(3))
def mul(s,x):return tuple(s*i for i in x)
def add(*v):return tuple(sum(c) for c in zip(*v))


def two_square():
    # Eight unit rays, scaled by sqrt(18): thirteen unit pairs, all others at least sqrt(2).
    X=[(3,0,3),(0,3,3),(0,-3,3),(-3,0,3),(4,1,-1),(1,4,-1),(3,-3,0),(-3,3,0)]
    require(all(dot(x,x)==18 for x in X),'unit rays')
    gaps=sorted(dot(sub(x,y),sub(x,y)) for x,y in combinations(X,2))
    require(gaps[:13]==[18]*13 and gaps[13]>=36,'pair distances')
