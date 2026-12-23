"""Linked caps, Paper B. Python 3.10+, standard library only. No input files."""
from math import isqrt
from itertools import combinations, combinations_with_replacement
from bisect import bisect_left
from functools import lru_cache


def require(test, msg):
    if not test:
        raise ArithmeticError(msg)


def up(x, y):
    return -(-x//y)


B = 10**24
Q = 10**8
N = 1000                         # angular bins per unit
step = Q//N


class Box:
    """Fixed point closed intervals. Only integer literals enter arithmetic."""
    def __init__(self, l, h=None):
        self.l = l
        self.h = l if h is None else h
        require(self.l <= self.h, 'order')

    def __add__(self, a):
        a = box(a)
        return Box(self.l+a.l, self.h+a.h)

    __radd__ = __add__

    def __neg__(self):
        return Box(-self.h, -self.l)

    def __sub__(self, a):
        return self+-box(a)

    def __rsub__(self, a):
        return box(a)+-self

    def __mul__(self, a):
        a = box(a)
        v = (self.l*a.l, self.h*a.l, self.l*a.h, self.h*a.h)
        return Box(min(v)//B, up(max(v), B))

    __rmul__ = __mul__

    def __truediv__(self, a):
        a = box(a)
        require(a.l > 0, 'denominator')
        return self*Box(B*B//a.h, up(B*B, a.l))

    def __rtruediv__(self, a):
        return box(a)/self

    def __pow__(self, k):
        require(type(k) is int and k >= 0, 'power')
        return box(1) if k == 0 else self*self**(k-1)

    def lo(self):
        return self.l*Q//B

    def hi(self):
        return up(self.h*Q, B)


def box(a):
    if isinstance(a, Box):
        return a
    require(type(a) is int, 'noninteger input')
    return Box(a*B)


def rat(p, q=1000):
    return box(p)/q


def lt(a, b, why):
    require(box(a).h < box(b).l, (why, box(a).hi(), box(b).lo()))


def root(x):
    x = box(x)
    require(x.l >= 0, 'sqrt')
    return Box(isqrt(B*x.l), isqrt(B*x.h)+1)


def series(x, kind):
    x = box(x)
    require(0 <= x.l <= x.h <= (B//5 if kind == 'a' else 3*B), 'series argument')
    s = u = box(1) if kind == 'c' else x
    z = x*x
    for k in range(2, 42, 2):
        u = u*z*(k-1)/(k+1) if kind == 'a' else u*z/(k*(k-1 if kind == 'c' else k+1))
        old, s = s, s-u if k%4 else s+u
    return Box(old.l, s.h)


def sn(x):
    return series(x, 's')


def cs(x):
    return series(x, 'c')


def at(x):
    for _ in range(3):
        x = x/(1+root(1+x*x))
    return 8*series(x, 'a')


def asi(x):
    return at(x/root(1-x*x))


def ac(x):
    return pi/2-asi(x) if x.l >= 0 else pi/2+asi(-x)


pi = 16*series(rat(1, 5), 'a')-4*series(rat(1, 239), 'a')
T = 2*pi
r = rat(1588)
R = ac(root(rat(2, 3)))
a = ac(1/r)
tau = 2*R
sa, ca = sn(a), cs(a)
cot = ca/sa
C = T*(1-cs(R))
L = T/3-4*cs(R)*R
maxe = (0, 0, 1, 3, 5, 7, 9, 11, 13, 15, 18, 21)
lt(1152*rat(1), C, 'ordinary split')
lt(root(rat(3,8))*rat(2518), r, 'tetrahedron')
lt(root(3)*sn(pi/5)/cs(pi/5),rat(1259),'truncation radius')
lt(rat(164),tau*(1-root(3)/2),'sector')
lt(2/r, rat(1260), 'full exposure')
lt(L, rat(8425, 100000), 'unit lens')
lt(rat(5550), root(13000-5800*root(5)), 'truncation')
lt(rat(5656854, 10**6), 4*root(2), 'protected')
lt(rat(14137166, 10**6), 9*pi/2, 'W')
lt(pi/9, rat(349066, 10**6), 'translation')


def pentagon():
    # Two consecutive exclusive corners. Use right-handed coordinates
    # (1,0,0), (1/2,sqrt(3)/2,0). Retain both possible closing points.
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
    for i, k in combinations_with_replacement(range(1, 5), 2):
        w, z = ray(x, y, i), ray(y, x, -k)
        d = dot(w, z)
        if d.l > B//2 or d.h < -B//2:
            continue
        h = tuple((u+v)/(2+2*d) for u, v in zip(w, z))
        g = root((1-dot(h, h))/(1-d*d))
        for sign in (-1, 1):
            v = tuple(u+sign*g*t for u, t in zip(h, cross(w, z)))
            if max(dot(x, v).l, dot(y, v).l) > B//2:
                continue
            pts = [w, x, y, z, v]
            ref = exc = 0
            for b in range(5):
                p, q, s = pts[b-1], pts[b], pts[(b+1)%5]
                turn = dot(q, cross(p, s))
                # With this orientation the determinant is sin(interior)*3/4.
                if turn.h < 0:
                    ref += 1
                val = (4*dot(p, s)-1)/3
                if any((val-dot(x, ray(y, x, u))*4/3+rat(1, 3)).l <= 0 <=
                       (val-dot(x, ray(y, x, u))*4/3+rat(1, 3)).h
                       and (turn.l < 0 if u <= 2 else turn.h > 0) for u in range(1, 5)):
                    exc += 1
            require(max(i,k)==4 or (ref>=3 and i<=2),'adjacent nonfans')
            require(exc < 3 or (ref >= 3 and i <= 2), ('pentagon', i, k, sign, exc, ref))
    lt(3*pi+rat(2820), 2*pi+2*tau+(T-2*tau), 'three reflex')
    # At j=7, 10 unit edges give at least two triangles.
    lt(rat(1000),2*(3*tau-pi),'minimum quad area')
    lt(rat(5*1360),2*T,'five quads')
    lt(rat(552+3*1360+2820),2*T,'three quads')
    lt(rat(2820),3,'complement of pentagon')
    lt(3*pi+rat(2820),2*(T-3*tau)+T-tau+2*tau,'pentagon budget')
    l = ac((-4*rat(11, 38)-1)/3)
    lt(T-2*tau, 2*l, 'two large')
    lt(2*l, T-tau, 'two large')
    lt(5*tau, T, 'valence')
    lt(T, 6*tau, 'valence')
    lt(3*tau-pi, rat(552), 'triangle area')
    lt(rat(551), 3*tau-pi, 'triangle area')
    lt(T-4*tau, rat(1360), 'quad')
    for n, p in [(4,1600),(5,2820)]:
        lt(T-root(T*T-(n*pi/3)**2),rat(p),'minor')
    for j in (9, 10, 11):
        for b in range(1,j):
            require(maxe[b]+maxe[j-b]<3*j-11,'split')
            if b>=2:
                require(maxe[b]+maxe[j+1-b]<3*j-11,'cut')
        for d in range(1,6):
            for n5 in range(d//2+1):
                n4 = d-2*n5
                t = 2*j-4-d-n4-n5
                if 4*n4+5*n5 < j:
                    continue
                lt(rat(552*t+1360*n4+2820*n5),2*T,'short faces')
                if n4:
                    lt(rat(1600),rat(551*t+164*(4*n4+5*n5-4)),'major four')
                if n5:
                    lt(rat(2820),rat(551*t+164*(4*n4+5*n5-5)),'major five')
    for j in (9,10):
        for b in range(1,j):
            require(maxe[b]+maxe[j-b]<3*j-12,'secondary split')
            if b>=2:
                require(maxe[b]+maxe[j+1-b]<3*j-12,'secondary cut')
        for n4,n5 in ((6,0),(4,1)):
            t=2*j-10-n4-n5
            lt(rat(552*t+1360*n4+2820*n5),2*T,'six defects')
            lt(rat(1600),rat(551*t+164*(4*n4+5*n5-4)),'secondary quad')
            if n5:
                lt(rat(2820),rat(551*t+164*4*n4),'secondary pentagon')

    # A second test for two exclusive pentagon corners, both non-fans.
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

    for i,k in combinations_with_replacement(range(1,4),2):
        u,v=dot(x,ray(y,x,i)),dot(x,ray(y,x,k))
        q=(v-u/2)/y[1]
        h=1-u*u-q*q
        if h.h<0:
            continue
        for sign in (-1,1):
            p=(u,q,sign*root(Box(max(0,h.l),h.h)))
            for g in common(x,p):
                for b in common(p,y):
                    pts=[x,g,p,b,y]
                    if any(dot(t,l).l>B//2 for t,l in combinations(pts,2)):
                        continue
                    det=[dot(t,cross(pts[j-1],pts[(j+1)%5])) for j,t in enumerate(pts)]
                    if det[1].l>0 and i<=2 or det[1].h<0 and i==3:
                        continue
                    if det[3].l>0 and k<=2 or det[3].h<0 and k==3:
                        continue
                    require((i==k==3) or (i<=2 and sum(z.h<0 for z in det)>=3),
                            ('nonconsecutive',i,k,sign))

    # Fan and strip checks. All feasible appended points are included.
    def audit(pts):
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
    lt(audit(six),rat(4485),'six fan')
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
    require(counts==[5,30] and highs[0]<=3400*step and highs[1]<=2562*step,('fan',counts,highs))
    print('Fan cases and area ceilings',counts,highs)

    # Strip recurrence in scalar products, starting with a unit triangle.
    u=[box(1),rat(1,2),rat(1,2)]
    for h in range(3,8):
        u.append(2*(u[-1]+u[-2])/3-u[-3])
        lt(u[-1],2*ca*ca-1,'strip nonedge')
    for j in (6,7,8):
        tr=3*tau*ca-pi+3*lens(a,box(1))/2
        lt(2*T-j*T*(1-ca)+(2*j-3)*lens(a,box(1))-(j-2)*tr,
           rat(4142 if j==6 else 3010 if j==7 else 1880),'strip')
    # Two unit squares and four unit triangles.
    square=[(3,0,3),(0,3,3),(0,-3,3),(-3,0,3),(4,1,-1),(1,4,-1),(3,-3,0),(-3,3,0)]
    ds=[sum((u-v)**2 for u,v in zip(p,q)) for p,q in combinations(square,2)]
    require(ds.count(18)==13 and min(z for z in ds if z!=18)==36,'square distances')
    x0=rat(770)
    lt(x0,pi/4,'square start')
    c=T*(1-cs(x0))
    w=lens(x0,box(1))
    f=2*T-8*c+13*w-4*(3*tau*cs(x0)-pi+3*w/2)
    bound=profiles(-1,500)
    require(bound[2440]>f.hi(),('square motion',bound[2440],f.hi()))

    print('Exact-link short lists and pentagon closures passed')


# Distance upper endpoint times 10000, whole pair price times 1000.
bands = [(10160,210),(10360,189),(10514,174),(10520,166),
         (10700,162),(10900,154),(11100,131),(11300,110),
         (11500,84),(11700,62),(11900,44),(12000,34),
         (12100,27),(12200,21),(12300,15),(12400,10),(12500,6),(12600,0)]
lt(rat(10514,10000)**2,2-2/root(5),'augmented link')
lt(2-2/root(5),rat(1052)**2,'circle switch')
lt(2*root(1-rat(1052)**2/4)*sn(pi/5),1,'four common')
lt(2*root(1-rat(1,4))*sn(pi/6),1,'five common')
small_cot = rat(1310)


def corner(i,j,k):
    return ac((cs(k)-cs(i)*cs(j))/(sn(i)*sn(j)))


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
            lt(rat(260)*o,rat(560)*(rat(1260)-d),'annulus budget')
        lt(rat(195)+3*L+o,area,'global extra')
        lt(rat(280)+rat(740)*o,drop,'individual extra')
        lt(rat(300)+rat(430)*o,drop,'one extra')
        lt(rat(448),area,'split minimum')
        lt(rat(460)**2*(cs(delta)-cot*sn(delta)),(cs(delta)-d/2)/2,'mixed turn')
        lt(cs(a-delta)/sn(a-delta),small_cot,'mixed cotangent')
        if d0<=10700:
            lt(rat(445)+rat(430)*o,drop,'high payment')
        else:
            require(o.hi()<=308*step,'low payment')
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
        data.append((drop.lo(),o.hi(),mode,d0,b))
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
        lt(2*rat(460)**2*sn(v1)*sn(v2)/sa**2,
           cs(diff)-(d*d+e*e-1)/(2*d*e),'extra-extra turn')
    return data


def H(y):
    return root(y*(2*T-y))


def theta(x,m):
    return 2*asi(m/sn(x))


def om(x,m):
    return ac(m*cs(x)/sn(x)/root(1-m*m))


def primitive(x,m):
    return theta(x,m)-cs(x)*(pi-2*om(x,m))


def coeff(x,m):
    return (cs(x)/ca*primitive(a,m)-primitive(x,m))/theta(a,m)


def signed(p,k):
    v=p/(k*sa)
    gain=2*k*(2*at(ca*sn(v/2)/cs(v/2))-v*ca)
    return T-root(T*T-p*p)-gain, gain


@lru_cache(None)
def reflection(k):
    # Upper bound signed area as a convex function of perimeter, through 0.
    limit=rat(6280)
    lt(limit,T,'short branch')
    lt(limit/(k*sa),rat(1620),'arc range')
    lt(signed(limit,k)[1],T*(1-(1 if k==5 else rat(1260))/r),'long arc')
    for i in range(4):
        u=limit*i/4
        v=limit*(i+1)/4/(k*sa)
        dd=ca*sa**2*box(1)/(2*(1-sa**2*sn(v/2)**2)**2)
        lt(2*k*dd/(k*sa)**2,T*T/root(T*T-u*u)**3,'convex residual')
    # Chords of this convex upper bound are safe. Invert by integer interpolation.
    vals=[0]+[signed(rat(i,100),k)[0].hi() for i in range(1,629)]
    require(all(v<u for v,u in zip(vals,vals[1:])), 'signed indexing')
    P=[]
    for n in range(4901):
        y=n*step
        i=bisect_left(vals,y)
        p=0 if i==0 else 628*Q//100 if i==629 else (
            (i-1)*Q//100+(y-vals[i-1])*(Q//100)//(vals[i]-vals[i-1]))
        if k==9:
            # If one component has >=10 turns, use the maximum curvature instead.
            lt(T-rat(n)+small_cot*rat(p,Q),10*theta(a,rat(460)),'ten turns')
        P.append(p)
    lt(rat(4901),2*T*ca**2,'component contribution')
    return P


@lru_cache(None)
def motion(m0):
    m=rat(m0)
    cmin=rat({460:448,477:598,489:894,495:1002,500:1152}[m0])
    r0=cs(R)/ca
    g=coeff(R,m)
    t0=theta(a,m)
    require(g.lo()>0,'gain')
    # Upper threshold on terminal perimeter for which every disconnected
    # stage dominates the backward comparison speed. Panels reused for all j.
    nodes=[R+(a-R)*i/32 for i in range(33)]
    panels=[(sn(v),2*(om(a,m)-om(u,m))/t0) for u,v in zip(nodes,nodes[1:])]
    caps=[]
    for n in range(62):
        y=rat(n,10)
        def works(b):
            p=rat(b,100)
            J=T-y+cot*p
            h=y+rat(1,10)
            f=T+r0*(h-T)+g*(T-h+cot*p)
            if (f+cmin).h >= (2*T).l:
                return False
            low=H(cmin).lo()+min(H(cmin+y).lo(),H(cmin+f).lo())
            return all((s*(p/sa+w*J)).hi()<low for s,w in panels)
        lo,hi=0,900
        while hi-lo>1:
            mid=(lo+hi)//2
            if works(mid):
                lo=mid
            else:
                hi=mid
        require(works(lo),'splice')
        caps.append(lo*Q//100)
    for i in range(len(caps)-2,-1,-1):
        caps[i]=min(caps[i],caps[i+1])
    return caps


T0,T1=T.lo(),T.hi()
def hlow(y):
    return isqrt(y*(2*T0-y))


@lru_cache(None)
def start_data(which,m0):
    x=R if which==0 else rat(770) if which==-1 else asi(rat(which,2000))
    m=rat(m0)
    b=T*(1-cs(x))
    ratio=cs(x)/ca
    g=coeff(x,m)
    lt(0,g,'gain positive')
    lt(g,ratio,'area slope')
    ce,se=cs(a-x),sn(a-x)
    # Store integer intercept and slopes for both comparisons.
    return (T*(1-ce)).lo(),ce.lo(),se.lo(),(T*(1-ratio+g)).lo(),(ratio-g).lo(),(g*cot).lo(),g,ratio


def profiles(which,m0):
    u,v,w,d,e,h,g,ratio=start_data(which,m0)
    caps=motion(m0)
    P=reflection(5 if m0==500 else 6 if m0>=489 else 7 if m0==477 else 9)
    z=(8 if m0==477 else 7 if m0>=489 and m0<500 else 6)*theta(a,rat(m0))
    curvature={460:small_cot,477:rat(1155),489:rat(946),495:rat(885),500:cot}[m0]
    f=[]
    for i in range(12567):
        y=i*step
        H0=min(hlow(y),hlow(min(y+step,2*T0)))
        # The neighborhood formula needs a nonempty patch.
        val=0 if i==0 else u+(v*y+w*H0)//Q
        if i>=6200:
            # The initial area is also at least the final area.
            val=max(val,y)
        elif i:
            p=H0
            if i<4900:
                p=max(p,P[i])
                if m0!=460:
                    p=min(p,((z-T).lo()+y)*Q//curvature.hi())
            p=min(p,caps[i//100])
            val=max(val,d+(e*y+h*p)//Q)
        f.append(max(val,y))
    # Floor for an artificial opening of any area >= the actual area.
    for i in range(len(f)-2,-1,-1):
        f[i]=min(f[i],f[i+1])
    return f


def lens(x,d):
    return 2*pi-4*cs(x)*ac(d*cs(x)/root(4-d*d)/sn(x))-4*asi(d/(2*sn(x)))


def tables():
    tabs=[]
    for which in (0,1190,1220,1240,1250):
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
                lt(loss,rat(430)*rat(fee),'initial link slope')
            h=loss.hi()
            for p in range(fee,len(costs)):
                costs[p]=max(costs[p],costs[p-fee]+h)
        require(all(u<=v for u,v in zip(costs,costs[1:])),'knapsack order')

        tabs.append((b,l,t,profiles(which,500),costs))
    return tabs


def net_table():
    # All amounts here have denominator Q. Table entries bound O-I from above.
    ext=extras()
    tabs=tables()
    mix=profiles(0,460)
    prof={m0:profiles(0,m0) for m0 in (477,489,495)}
    prof[460]=mix
    ext=[(d,o,prof[mode],154*step if d0<=10514 else 0) for d,o,mode,d0,b in ext]+[
         (d,2*b*step,prof[mode],0) for d,o,mode,d0,b in ext if d0<=10514]
    lam=430
    values={}
    for j,t in enumerate(maxe):
        m=12-j
        base=(2*T-j*C+t*L).hi()
        planar=(2*T-j*C+max(t,3*j-6)*L).hi()
        cases=[]
        for s in ([1] if j in (6,7,8) else [0,1] if j in (9,10) else [0]):
            tri=2 if j==7 else 0 if j<=3 else 2*j-14 if j in (9,10) and s==0 else max(0,2*(t-s)-4*j+8)
            cases.append([((2*T-j*b+(t-s)*l-tri*tr).hi(),f,K)
                          for b,l,tr,f,K in tabs])
        rows=[[] for _ in range(6)]
        for i in range(12567):
            # profiles uses a suffix minimum over all larger angular areas.
            if tabs[0][3][i]>planar:
                break
            # k=0. Maximize lens charge separately at each starting angle.
            need=min(max(bisect_left(K,f[i]-a0) for a0,f,K in c) for c in cases)
            if j in (6,7,8):
                strip,fan=(4142,4485) if j==6 else (3010,3400) if j==7 else (2440,2562)
                if i<=strip:
                    need=0
                elif i<=fan:
                    need=min(154,need)
            rows[0].append(-need*Q//1000)
            if mix[i]>planar-195*step:
                continue
            # k=1. Lens debit d, outgoing cap o.
            net=max(o-max(g,(profile[i]-base+d)*1000//lam) for d,o,profile,g in ext)
            if j in (6,7,8) and i>strip:
                net=max(o-min(max(154*step,(profile[i]-base+d)*1000//lam),
                                  max(g,(profile[i]-base+L.lo()+d)*1000//lam)) for d,o,profile,g in ext)
            rows[1].append(min(planar-195*step-mix[i],net))
            for k in range(2,6):
                lim=planar-195*step*k-mix[i]
                if lim<0:
                    break
                lim=min(lim,560*step*m)
                if k<5:
                    # A >= .74 O - .43 I
                    A=base-280*step*k+L.hi()*k*(k-1)//2-mix[i]
                    lim=min(lim,525*k*step,up(1000*A,740),up(1000*A,430))
                rows[k].append(lim)
        for k,row in enumerate(rows):
            require(all(x>=z for x,z in zip(row,row[1:])),('monotonicity',j,k))
            if row:
                values[j,k]=row
    return values


r2=(r*r).hi()
require(r2==(r*r).lo(),'square scale')


def price(values):
    best=[]
    for j in range(12):
        rows=[]
        for k in range(6):
            for i,w in enumerate(values.get((j,k),[])):
                # Use the quadratic vertex if the bin straddles it.
                u=max(i*step,min(T1,(i+1)*step))
                cost=up(r2*u*(2*T1-u),2*T1*Q)+up(105886*w,100000)
                rows.append((up(cost,12-j),k,i,w))
        best.append(max(rows))
        print('price',j,*best[-1])
    return max(best)[0]


@lru_cache(None)
def radial(density):
    # density means upper number (or annulus weight) of inner cutters.
    ans=[]
    for i in range(100,126,2):
        s=rat(i,100)
        d=r*r-1
        w=s*s-1
        Ls=2*T*s**3/3-density*T*((s**3-1)/3-w/2)
        A=(d-w)/2
        J=(d*root(d)-w*root(w))/3
        J0=(r**3-s**3)/3
        J1=(A+root(d)*J)/r
        J2=(root(d)*A-J)/r
        lt(0,J1,'radial slope')
        lt(0,J2,'radial curvature')
        ans.append(((Ls+T*(J0-J1)).lo(),J1.lo(),J2.lo()))
    return ans


@lru_cache(None)
def lags(m0):
    d,e,h=start_data(0,m0)[3:6]
    result=[]
    for n in (1710,1950,2200,2400):
        v=rat(n)
        s,c=sn(v/2),cs(v/2)
        A=4*s*s-8*s**3/3
        D=v*A-2*(v-sn(v))+rat(8,3)*(rat(4,3)-2*c+2*c**3/3)
        lt(pi*A,rat(e,h)*D,'terminal area slope')
        lt(2*D*rat(430)/rat(h,Q)*r**2/(2*T)*4/3,rat(1200),'receipt slope')
        result.append(((T*A).lo(),(2*D).hi()))
    return result


def finite_rows(values,width=10):
    # Tuple fields after the labels are volume increment, q, a^2/S,
    # coefficient of r/ell from crossings, and signed transfer. Per missing ray.
    out=[]
    for (j,k),net in values.items():
        m=12-j
        lines=radial(12 if k==5 else min(j+k,12))
        if 5<=j<=9 and k<=2:
            mode=500 if k==0 else 460
            F0=(2*T-j*C+maxe[j]*L).hi()-(0,300,475)[k]*step
            # terminal parent Y is below 6.2 by the global area comparison
            u,v,w=start_data(0,mode)[:3]
            require(u+v*62//10+w*hlow(6200*step)//Q>(2*T-5*C+9*L).hi(),'parent size')
        for i in range(0,len(net),width):
            l=i*step
            t=min((i+width)*step,2*T1)
            Z=net[i]
            V0=5550*step
            if i:
                H0=min(hlow(l),hlow(min(t,2*T0)))
                V0=max(V0,max(z+(p*l+q*H0)//Q for z,p,q in lines))
            u=max(l,min(t,T1))
            b=up(r2*u*(2*T1-u),2*T1*Q*m)
            w=up(r2*t*t,2*T0*Q*m)
            label=(j,k,i,(V0-5550*step)//m,b,w)
            if not (5<=j<=9 and k<=2 and 1000<=i<6100):
                out.append(label+(2*w,up(Z,m)))
                continue
            # Each variant (mode, initial allowance, net ceiling) covers
            # a subclass, with overestimates allowed outside that subclass.
            mode=500 if k==0 else 460
            F=F0-(L.lo() if j in (6,7,8) and i>{6:4485,7:3400,8:2562}[j] else 0)
            variants=[(mode,F,Z)]
            if j==7 and k==0 and 3010<i<=3400 and Z>-154*step:
                variants=[(500,F,-154*step),(500,F-L.lo(),Z)]
            if j==7 and k==1 and Z>308*step:
                out.append(label+(2*w,up(308*step,m)))
                variants=[(489,F-145*step,Z)]
            for mode,F,z in variants:
                cut=motion(mode)
                d,e,h=start_data(0,mode)[3:6]
                z0=up(100*(F-d-(e*l+h*cut[i//100])//Q),43)
                slope=2*w
                if z>z0:
                    P=max(0,up(100*Q*(F-d)-43*Q*z-100*e*l,100*h))
                    I=max((A*l-D*P)//Q for A,D in lags(mode))
                    if I>0:
                        slope=max(0,up(8*w-4*(r2*I//(2*T1*m)),3))
                        if slope<2*w:
                            out.append(label+(2*w,up(z0,m)))
                out.append(label+(slope,up(z,m)))
    return out


def corner_test(rows,left,right,target,ell,rate,bonus):
    # c in thousandths, ell in hundredths, rate in thousandths.
    # Endpoints are tenths of the cube root of N (zero denotes infinity).
    h=rat(1588,10*ell)
    lt(8*h,3,'lag sign')
    lt(h*rat(1200),rat(rate),'transfer slope')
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
    for j,k,i,u,b,w,l,z in rows:
        u-=up(100*bonus*(2+min(j,5*k)),2*(12-j))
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

# Each chain is contiguous, including the final unbounded interval.
chains=[
    [(27, 32, 6010, 569, 755, 61255),
     (32, 39, 6010, 637, 771, 1757),
     (39, 47, 6010, 673, 752, 34810),
     (47, 55, 6010, 691, 776, 93879),
     (55, 63, 6010, 761, 744, 106746),
     (63, 71, 6010, 815, 754, 106714),
     (71, 79, 6010, 847, 786, 106845),
     (79, 87, 6010, 881, 810, 106700),
     (87, 95, 6010, 918, 827, 106850),
     (95, 103, 6010, 962, 839, 106823),
     (103, 111, 6010, 984, 854, 106850),
     (111, 119, 6010, 1015, 868, 106850),
     (119, 127, 6010, 1054, 881, 106850),
     (127, 135, 6010, 1100, 895, 106850),
     (135, 143, 6010, 1145, 906, 106850),
     (143, 151, 6010, 1189, 917, 106850),
     (151, 160, 6010, 1233, 928, 106850),
     (160, 170, 6010, 1283, 939, 106850),
     (170, 180, 6010, 1335, 949, 106850),
     (180, 192, 6010, 1389, 959, 106850),
     (192, 205, 6010, 1451, 969, 106850),
     (205, 220, 6010, 1501, 978, 106850),
     (220, 236, 6010, 1548, 985, 106850),
     (236, 255, 6010, 1642, 994, 106850),
     (255, 280, 6010, 1700, 1001, 106850),
     (280, 310, 6010, 1754, 1008, 106850),
     (310, 360, 6010, 1826, 1016, 106724),
     (360, 420, 6010, 1935, 1024, 106850),
     (420, 500, 6010, 2147, 1029, 106850),
     (500, 650, 6010, 2420, 1035, 106850),
     (650, 950, 6010, 2895, 1041, 106850),
     (950, 1550, 6010, 3673, 1046, 106850),
     (1550, 3000, 6010, 5077, 1052, 106850),
     (3000, 0, 6010, 8158, 1058, 106850)],
    [(1000, 0, 6040, 4299, 1065, 106850)],
    [(2000, 0, 6050, 6238, 1062, 106850)],
    [(5000, 0, 6060, 11114, 1058, 106850)],
    [(20000, 0, 6080, 28037, 1060, 106850)],
    [(100000, 0, 6090, 86253, 1100, 106850)],
    [(1000000, 0, 6110, 400790, 1100, 106850)]]


def prefix():
    """Six 2-3 and 6 without special pairs. Integers scaled by 1000 M."""
    from math import factorial, comb
    M=1000**72*factorial(73)
    g=[(-1)**i*sum(b*l**(2*i) for b,l in ((9986,3358),(5611,5007)))*
       (M//(factorial(2*i+1)*1000**(2*i))) for i in range(37)]
    p=[286*(-1)**i*comb(15,i)*comb(15+i,i)*(M//4**i) for i in range(16)]+[0]*21
    p[0]+=602*M
    require(sum(g)<-1710*M and sum(p)<542*M,'prefix contact')
    require(17*5007**2<74000000*75 and
            (9986*5007+5611*3358)**2<17*(3358*5007)**2,'prefix tails')
    lt(rat(1105),2-2/root(5),'five low')
    lt(2-2/root(5),rat(1106),'five high')

    def split(a,b,c,h,depth):
        v=[h[-1]]
        for m in range(1,37):
            v=[u*a+s*b+h[36-m]*c**m*comb(m,i)
               for i,(u,s) in enumerate(zip(v+[0],[0]+v))]
        if min(v)>0:
            return 1
        require(depth>0,'prefix certificate')
        return split(2*a,a+b,2*c,h,depth-1)+split(a+b,2*b,2*c,h,depth-1)

    leaves=0
    for k,a,b,c in [(5,1000,1106,1000),(4,1105,2000,1000),(3,6,8,3),
                     (2,8,9,3),(1,3,4,1),(0,4,17,1)]:
        h=[-u-k*v for u,v in zip(g,p)]
        h[0]+=1000*M
        leaves+=split(a,b,c,h,6)
    for j,t in enumerate(maxe+(30,)):
        require(602*j*j+1822*j-14597-1084*t>=8344*j-42700,'degree line')
        if j<8:
            require(j*j-t-4*j>=5*j-27,'eight')
    for n in range(2,20):
        d=6*n-min(n*(n-1)//2-(n==7),(1000*n+42700)*n//16688,21 if n==8 else 1000)
        require((1000*d)**3>6010**3*n*n,'small')
    print('Prefix 2-19, polynomial leaves',leaves)


def main():
    prefix()
    pentagon()
    values=net_table()
    beta=price(values)
    require(beta<=125426082,'beta')
    b=rat(125426082,Q)
    lt((b*rat(6120444048,10**9))**3,144*pi,'limit lower')
    lt(144*pi,(b*rat(6120444049,10**9))**3,'limit upper')
    print('Beta in units of 1e-8',beta)
    rows=finite_rows(values,2)
    print('Finite rows',len(rows))
    print('left right target min_cube_gap_1e-8 j k area_bin penalty_1e-8')
    require(chains[0][0][:3:2]==(27,6010),'start')
    for chain in chains:
        n,_,t,*_=chain[0]
        print('Starting N',up(n**3,1000))
        for row in chain:
            l,b,c,*_=row
            require(l==n and c==t and (b>l or not b),'chain')
            best=corner_test(rows,*row)
            print(l,b,c,*best)
            require(best[0]>0,'finite bound')
            n=b
        require(n==0,'infinity')
    require(19*1000<27**3<=20*1000,'bridge')
    require(6010*9>54000,'order 27')
    print('PASS')


if __name__=='__main__':
    main()
