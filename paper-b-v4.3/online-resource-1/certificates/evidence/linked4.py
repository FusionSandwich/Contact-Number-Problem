"""Linked caps IV. Run separately as python -B linked4.py D and python -B linked4.py C."""
from refine import (Dmode, radius, box, Box, B, Q, step, T, T0, T1, pi, L, C, r, r2,
                    root, rat, up, lt, require, a, sa, ca, cs, sn, at, ac, tau, lens, asi,
                    lam, extras, bands, tables, four, profiles, maxe, radial, squarearea,
                    line, start_data, hlow, ceilings, sat, with_full, fees, motion, lags,
                    chains, combinations, bisect_left)
from profile3 import (squares, X, dot, cross, mul, sub, add, strict_floor,
                      panels as earlier)


beta0=123464370
goal=6217691120
Dprices=[(0,1006285,0),(4,1002429,295),(10,996649,295),(40,992818,302)]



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
            # In D the saturated nonfan at j=8, k=0 is charged analytically.
            zero_need=need
            if Dmode and j==8:
                zero_need=max(need,min(plain//step,fees[5]))
            if j==8 and 2400<=i<=fan and (Dmode or i>strip):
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


def seam():
    pts=[mul(1/root(18),x) for x in X]
    best=0
    for i,start in ((2,-5),(3,-73),(6,-39),(7,-39)):
        Y=pts[i]
        U=mul(2/root(3),sub(pts[int(i in (3,7))],mul(rat(500),Y)))
        V=cross(Y,U)
        for j in range(start,start+78):
            u=rat(abs(2*j+1),200)
            p=add(mul(ca,Y),mul(-sa*cs(u),U),mul((sa if j<0 else -sa)*sn(u),V))
            for a1,x in enumerate(pts):
                if a1!=i:
                    val=dot(x,p)+rat(5)
                    lt(val,rat(585),'free arc')
                    best=max(best,val.hi())
    print('Seam upper dot product',best)
    lt(1-r*r/2,0,'range')
    lt(r*r/2-1,rat(260),'lower bearing')
    lt(1-rat(1260)**2/2,rat(207),'upper bearing')
    lt(cs(rat(890)),ca*(1-rat(207))/(sa*root(1-rat(207)**2)),'arc width')
    lt((rat(500)+rat(260)**2)/(1-rat(260)**2),cs(rat(910)),'spacing')
    lt(rat(780)+2*rat(890),3*rat(910),'three')
    lt(rat(498),ca*(1-rat(207)),'arc curvature')
    lt(rat(1260)*rat(190),rat(249),'move')
    lt(rat(585)+rat(190)*rat(780)**2/(4*sa),ca,'shift')
    lt(rat(1600,10**6),rat(190)*rat(780)**3/54,'lost area')


def aggregate():
    squares()
    seam()
    values=improved_net()
    angular=squarearea(r)
    sb=(angular-angular**2/(2*T*r*r)).hi()
    sw=(angular**2/(2*T*r*r)).hi()
    small=angular-r*r*rat(16,10000)
    lt(angular,T*r*r,'area monotonicity')
    # The earlier nonfan analytic branch also included the strip.
    # Give it its own row here, retaining z<=0.
    for p,rate,M in Dprices:
        cap=beta0+p*M*100
        cheap=(small-(1000-p)*small**2/(2000*T*r*r)).hi()
        require(cheap<=4*cap,'discounted square')
        square=sb+up(p*sw,1000)
        use_conflict=square>4*cap
        best=None
        for (j,k),net in values.items():
            m=12-j
            for i,z in enumerate(net):
                t=(i+1)*step
                u=max(i*step,min(T1,t))
                b=up(r2*u*(2*T1-u),2*T1*Q)
                w=up(r2*t*t,2*T0*Q)
                if j==8 and k==0 and i<=1900:
                    z=max(z,0)
                cases=[(z,j-2)] if z<0 else [(0,j)]+([(z,j-1)] if z else [])
                for z0,num in cases:
                    num=max(0,num)  # Vacuous low-degree sign cases.
                    mult=2*num if use_conflict else 0
                    charge=b+up(rate*z0,10**6)+up(p*w,1000)
                    blended=up(4*charge+mult*square,4*(m+mult))
                    if best is None or blended>best[0]:
                        best=(blended,j,k,i,z0,num)
        print('p cap square discounted maximum j k i z slots',p,cap,square,cheap,*best)
        require(best[0]<=cap,'aggregate price')
    A=4*root(2)
    beta=rat(beta0,Q)
    a0=13*(A-rat(5550))/A
    lt(a0*rat(6220)/27,rat(60),'volume interval')
    lt((1-rat(675)*rat(60))**3,(1-rat(60))**2,'secant')
    lt(16*r/(9*288),rat(10),'middle moment panel')
    lt(16*r/(9*722),rat(4),'last moment panel')
    lt(16*r/(9*72),rat(40),'second moment panel')
    lt((rat(goal,10**9)*beta)**3,144*pi,'aggregate limit low')
    lt(144*pi,(rat(goal+1,10**9)*beta)**3,'aggregate limit high')
    print('Limit times 1e9 strictly between',goal,goal+1)
    def margin(t,c):
        M=rat(Dprices[1 if t.l>=box(19).l else 2 if t.l>=box(12).l else 3][2])
        return 144*pi*(1-c*rat(675)*a0/t**3)**3-(4*pi/(9*t**2)+c*(beta+8*r*M/(9*t**2)))**3
    for n,c in [(6,6092),(8,6150),(9,6165),(10,6175),(12,6190),(20,6207),(30,6212),(50,6215),(80,6216)]:
        lt(0,margin(box(n),rat(c)),'tail sample')
        print('Tail',n**9,c)
    for target in (6216562392,6216672500,goal):
        c=rat(target,10**9)
        left,right,den=6*10**6,10**12,10**6
        while right-left>1:
            mid=(left+right)//2
            f=margin(rat(mid,den),c)
            if f.l>0:
                right=mid
            else:
                left=mid
        lt(margin(rat(left,den),c),0,'left sign')
        lt(0,margin(rat(right,den),c),'right sign')
        print('Fixed target times 1e9, ninth root times 1e6, sufficient N',
              target,right,up(right**9,den**9))
    print('PASS D')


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


def finite_rows(values,width=10):
    # Tuple fields after the labels are volume increment, q, a^2/S,
    # coefficient of r/ell from crossings, and signed transfer. Per missing ray.
    out=[]
    loss=fan_loss()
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
    # Endpoints are thousandths of the cube root of N (zero denotes infinity).
    h=rat(radius,100*ell)
    lt(8*h,3,'lag sign')
    lt(h*rat(2150),rat(rate),'transfer slope')
    p=(16*(h-h**4)/9).hi()
    g=(h-5*h**4/2).hi()
    fourth=(8*h**4/3).hi()
    endpoints=[]
    for n in (left,right):
        den=n or 1
        pen=up(3490660000*ell**2,den**2) if n else 0
        require(pen<7*Q and 7**3*10**6*10000<14137166*555**2,'zero endpoint')
        endpoints.append((2000*target if n else 0,1000*den,pen))
    require(0<=bonus<=106854,"full bonus")
    best=None
    for j,k,i,u,b,w,l,z,hfull in rows:
        u-=up(100*bonus*(2+hfull),2*(12-j))
        bill=b+up(min(p*w,g*l+fourth*w),Q)+up(z*rate,1000)
        term=up(bill*target,1000)
        for num,den,pen in endpoints:
            v=5550*step+100*bonus+num*u//den
            require(v>0,"volume proxy")
            q=term+pen
            delta=(14137166*(Q//10**6)*v**2-q**3)//Q**2
            if best is None or delta<best[0]:
                best=(delta,j,k,i,pen)
    return best



uniform=6094
panels=[
    (2660, 3000, 6240, 531, 656, 94706),
    (3000, 3300, 6240, 555, 693, 106850),
    (3300, 3550, 6240, 579, 724, 106850),
    (3550, 3830, 6230, 604, 783, 106850),
    (3830, 4000, 6225, 620, 822, 106850),
    (4000, 4100, 6223, 628, 839, 106850),
    (4100, 4200, 6220, 634, 852, 106850),
    (4200, 4420, 6218, 626, 872, 61311),
    (4420, 4500, 6218, 634, 871, 66156),
    (4500, 4600, 6215, 644, 812, 106850),
    (4600, 4620, 6214, 646, 814, 106845),
    (4620, 4650, 6213, 649, 817, 106850),
    (4650, 4700, 6212, 654, 822, 106850),
    (4700, 4800, 6209, 664, 832, 106850),
    (4800, 4900, 6206, 673, 841, 106850),
    (4900, 5000, 6203, 683, 850, 106850),
    (5000, 5200, 6198, 688, 873, 106850),
    (5200, 5400, 6188, 706, 878, 106850),
    (5400, 5600, 6180, 724, 883, 106850),
    (5600, 6000, 6168, 759, 878, 106850),
    (6000, 7000, 6145, 842, 899, 106850),
    (7000, 8000, 6130, 895, 932, 106850),
    (8000, 10000, 6118, 966, 950, 106849),
    (10000, 12000, 6107, 1073, 987, 106850),
    (12000, 14000, 6100, 1157, 1001, 106850),
    (14000, 15000, 6098, 1231, 997, 106850),
    (15000, 16000, 6096, 1286, 996, 106850),
    (16000, 17000, 6095, 1340, 994, 106850),
    (17000, 18000, 6094, 1392, 993, 106850),
    (18000, 19000, 6094, 1433, 995, 106850),
    (19000, 20000, 6094, 1472, 996, 106850),
    (20000, 21000, 6094, 1511, 996, 106850),
    (21000, 22000, 6094, 1548, 997, 106850),
    (22000, 24000, 6094, 1601, 996, 106850),
    (24000, 26000, 6095, 1687, 996, 106850),
    (26000, 28000, 6097, 1779, 995, 106850),
    (28000, 32000, 6098, 1868, 995, 106850),
    (32000, 36000, 6101, 2042, 993, 106850),
    (36000, 40000, 6105, 2208, 991, 106850),
    (40000, 55000, 6109, 2370, 989, 106850),
    (55000, 70000, 6118, 2930, 982, 106850),
    (70000, 100000, 6120, 3173, 985, 106850),
]


def finite():
    require(18*10**9<2660**3<19*10**9 and panels[0][0]==2660,'start')
    for n in range(2,19):
        d=6*n-min(n*(n-1)//2-2*(n==7),(1000*n+42700)*n//16688,21 if n==8 else 1000)
        require((d*1000)**3>panels[0][2]**3*n*n,'kernel bridge')
    require(panels[0][2]**3<18*3000**3,'deletion')
    rows=finite_rows(improved_net(),2)
    core=[row for row in rows if row[0]>=5]
    six=[row for row in core if row[0]>=6]
    require((2*6220)**3<74*3000**3 and 74*10**9<4200**3<75*10**9,'second deletion')
    print('Rows, all, five and six',len(rows),len(core),len(six))
    prev,c0=2660,panels[0][2]
    print('left right minN maxN coefficient gap_1e-8 j k i penalty')
    for l,u,c,e,s,b in panels:
        require(l==prev and u>l and c>=uniform and (l>=24000 or c<=c0),'join')
        low=up(l**3,10**9)
        high=up(u**3,10**9)-1
        best=corner_test(rows if l>=24000 else six if l>=4200 else core,l,u,c,e,s,b)
        print(l,u,low,high,c,*best)
        require(best[0]>0,'finite panel')
        prev,c0=u,c
    require(prev==100000 and chains[1][0][:3]==(1000,0,6120),'tail')
    require([(a[0][0],a[0][1],a[0][2]) for a in chains[1:]]==
            [(1000,0,6120),(2000,0,6140),(5000,0,6160),(20000,0,6175),(100000,0,6185)],'tail scopes')
    test=next(v for v in panels if v[0]==19000)
    bad=corner_test(six,*test[:2],6095,*test[3:])
    print('Frozen trial 6095',*bad)
    require(bad[0]<0,'frozen comparison')
    def coeff(n,ps):
        return next(c for l,u,c,*_ in ps if l**3<=n*10**9<u**3)
    for target in (6216672500,goal):
        for n in range(19,1001):
            d=strict_floor(n,max(coeff(n,panels),coeff(n,earlier)))
            needed=strict_floor(n,target,10**9)
            if n in (27,56,57,64,70,80,87,88,98) or d<needed:
                print('Target N D required E-cap required-cap',target,n,d,needed,6*n-d,6*n-needed)
            if d<needed:
                print('First integer gap',target,n)
                break
        print('8000',strict_floor(8000,uniform),strict_floor(8000,target,10**9))
    print('PASS C')


if __name__=='__main__':
    extension_prices()
    if Dmode:
        aggregate()
    else:
        finite()
