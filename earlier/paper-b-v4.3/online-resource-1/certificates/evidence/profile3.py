"""All-size extension. Run as python -B profile3.py C and python -B profile3.py D."""
from itertools import permutations, combinations
from fractions import Fraction as F
from refine import (Dmode, radius, box, Q, step, T, T0, T1, pi, L, C, r, r2, root, rat, up,
                    lt, require, a, sa, ca, cs, ac, tau, lens, asi, lam,
                    extras, pair_integrals, profiles, maxe, radial, net_table,
                    squarearea, line, start_data, hlow, ceilings, sat, with_full,
                    fees, motion, lags, chains)


def finite_rows(values,width=10):
    # Tuple fields after the labels are volume increment, q, a^2/S,
    # coefficient of r/ell from crossings, and signed transfer. Per missing ray.
    out=[]
    data=extras()
    gains=pair_integrals()
    ordinary=profiles(0,500)
    ring=profiles(0,495)
    drop=min(d for d,_,_,d0,_,_ in data if d0<=10520)
    lt(rat(300),-sa*cs(tau+ac(2/(r*root(3)))),'projection')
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
        if 5<=j<=9:
            mode=500 if k==0 else 460
            F0=(2*T-j*C+maxe[j]*L).hi()+line(data,lam,j,k)+L.hi()*k*(k-1)//2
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
                lt_margin=300*step+2200*step*Q//(2*T1)
                require(16*(2*Q**2-lt_margin**2)*1000<=18*1610*Q**2,'first moment')
                out.append(label+(up(1610*w,1000),up(Z,m),0))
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
                bound=sat[j,i] if k==1 else k*max(fees)*step
                variants=[v for mm,ff,zz in variants for v in (
                         [(mm,ff-L.lo(),zz),(mm,ff,bound)] if zz>bound
                         else [(mm,ff,zz)])]
            ordered=[]
            for mode,F,z in variants:
                if k==1 and z>with_full[j,i]:
                    ordered.append((mode,F,z,0))
                    z=with_full[j,i]
                if 1<=k<=4 and z>0:
                    # For z above a threshold given by p payments, at least p+1
                    # receiver slots cannot belong to exceptional full sites.
                    p=max(0,2*z//(max(fees)*step)-1)
                    count=min(M,5*k-p-1,j-up(p+1,k))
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
    # Endpoints are thousandths of the cube root of N (zero denotes infinity).
    h=rat(radius,100*ell)
    lt(8*h,3,'lag sign')
    lt(h*rat(2150),rat(rate),'transfer slope')
    p=(16*(h-h**4)/9).hi()
    g=(h-h**4).hi()
    fourth=(h**4).hi()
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


def obstruction(rows):
    # Only the fixed sufficient row inequalities. No realizability asserted.
    first=[(100,(6,0,4485,79670872,121235675,67306720,99620352,-3500000,0)),
           (70,(6,1,3972,70735844,114203851,52819661,105639322,1066667,4)),
           (24,(5,2,4398,65711443,103008925,55500699,111001398,11657143,2))]
    middle=[(1,(8,0,2428,71680437,123533283,29599623,50765930,0,0))]
    for n,d0,nh,data in ((57,92,F(384851,100000),first),(8000,2486,F(20),middle)):
        require(n<=nh**3 and strict_floor(n,6216562392,10**9)>d0,'below target')
        require(all(row in rows for a,row in data),'obstruction rows')
        total=sum(a for a,_ in data)
        require(sum(a*row[-2] for a,row in data)>=0,'rate coefficient')
        def volume(bonus):
            return F(555,100)+bonus+F(2*d0,n*total)*sum(
                a*(F(row[3],Q)-bonus*F(2+row[-1],2*(12-row[0]))) for a,row in data)
        v=max(volume(0),volume(F(106854,10**6)))
        worst=None
        for i in range(750):
            x,y=F(i,2000),F(i+1,2000)
            # Both correction candidates increase up to h=3/8.
            phi=x-x**4
            acc=sum(a*(row[4]+min(F(16,9)*phi*row[5],phi*row[6]+x**4*row[5]))
                    for a,row in data)
            q=(F(349066,10**6)*(F(1588,1000)/y)**2+d0*acc/(Q*total))/nh**2
            gap=q**3-F(14137166,10**6)*v**2
            worst=min(worst,gap) if worst is not None else gap
        print('Frozen rows obstruction, N D gap times 1e8',n,d0,worst*Q//1)
        require(worst>0,'row obstruction')


panels=[
    (2660, 2850, 6217, 504, 724, 68681),
    (2850, 3050, 6217, 516, 753, 75177),
    (3050, 3200, 6217, 523, 770, 82162),
    (3200, 3300, 6217, 527, 780, 87172),
    (3300, 3350, 6217, 529, 785, 89683),
    (3350, 3400, 6217, 531, 790, 92102),
    (3400, 3480, 6217, 540, 796, 94007),
    (3480, 3560, 6211, 548, 802, 95977),
    (3560, 3600, 6209, 552, 805, 96982),
    (3600, 3620, 6209, 554, 807, 97493),
    (3620, 3635, 6209, 556, 808, 97959),
    (3635, 3670, 6199, 559, 811, 98931),
    (3670, 3770, 6190, 569, 818, 101634),
    (3770, 3830, 6182, 575, 822, 103311),
    (3830, 3900, 6176, 581, 827, 105268),
    (3900, 4000, 6170, 595, 834, 106842),
    (4000, 4300, 6155, 622, 853, 102754),
    (4300, 5000, 6130, 683, 875, 101332),
    (5000, 6000, 6110, 751, 902, 106850),
    (6000, 7000, 6100, 809, 935, 106850),
    (7000, 8000, 6098, 889, 917, 106850),
    (8000, 10000, 6092, 982, 899, 106850),
    (10000, 11000, 6090, 1031, 931, 106850),
    (11000, 12000, 6090, 1045, 950, 106811),
    (12000, 13000, 6090, 1101, 952, 106850),
    (13000, 14000, 6089, 1159, 953, 106850),
    (14000, 15000, 6089, 1215, 954, 106850),
    (15000, 16000, 6089, 1244, 962, 106850),
    (16000, 17000, 6089, 1286, 967, 106850),
    (17000, 18000, 6089, 1325, 971, 106850),
    (18000, 19000, 6088, 1355, 975, 106850),
    (19000, 20000, 6088, 1403, 977, 106850),
    (20000, 21000, 6088, 1450, 980, 106850),
    (21000, 22000, 6088, 1497, 981, 106850),
    (22000, 23000, 6088, 1542, 983, 106850),
    (23000, 24000, 6088, 1588, 985, 106850),
    (24000, 26000, 6088, 1660, 985, 106850),
    (26000, 30000, 6088, 1759, 987, 106850),
    (30000, 40000, 6088, 1955, 989, 106850),
    (40000, 55000, 6090, 2278, 997, 106849),
    (55000, 70000, 6100, 2772, 996, 106850),
    (70000, 100000, 6110, 3257, 1001, 106850)]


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


def finite():
    tr=3*tau*ca-pi+3*lens(a,rat(1000))/2
    lt(2*T-5*T*(1-ca)+7*lens(a,rat(1000))-3*tr,rat(5273),'five strip')
    for n in range(2,19):
        d=6*n-min(n*(n-1)//2-2*(n==7),(1000*n+42700)*n//16688,21 if n==8 else 1000)
        require((1000*d)**3>6217**3*n*n,'prefix')
        print('Prefix',n,d)
    require(18*10**9<2660**3<19*10**9 and 6217**3<18*3000**3,'deletion')
    rows=finite_rows(net_table(),2)
    core=[row for row in rows if row[0]>=5]
    print('Rows, all and core',len(rows),len(core))
    prev,c0=2660,6217
    print('left right minN maxN coefficient gap_1e-8 j k i penalty')
    for l,u,c,e,s,b in panels:
        require(l==prev and u>l and c>=6088 and (l>=40000 or c<=c0),'join')
        low=up(l**3,10**9)
        high=up(u**3,10**9)-1
        best=corner_test(rows if l>=40000 else core,l,u,c,e,s,b)
        print(l,u,low,high,c,*best)
        require(best[0]>0,'finite panel')
        prev,c0=u,c
    require(prev==100000 and chains[1][0][:3]==(1000,0,6120),'tail join')
    require([(a[0][0],a[0][1],a[0][2]) for a in chains[1:]]==
            [(1000,0,6120),(2000,0,6140),(5000,0,6160),(20000,0,6175),(100000,0,6185)],'tail scopes')
    for n in range(19,58):
        c=next(c for l,u,c,*_ in panels if l**3<=n*10**9<u**3)
        d=strict_floor(n,c)
        goal=strict_floor(n,6216562392,10**9)
        higher=strict_floor(n,6216672500,10**9)
        print('Orders',n,d,goal,higher,6*n-d)
        require((d>=higher if n<57 else d<goal),'first gap')
        if n==27:
            require(6*n-d<=106,'27')
    obstruction(core)
    print('PASS C')


X=[tuple(k) for k in [[3,0,3],[0,3,3],[0,-3,3],[-3,0,3],[4,1,-1],[1,4,-1],[3,-3,0],[-3,3,0]]]
o=(0,0,0)
def dot(x,y):return sum(a*b for a,b in zip(x,y))
def sub(x,y):return tuple(a-b for a,b in zip(x,y))
def d(x,y):return dot(sub(x,y),sub(x,y))
def cross(x,y):return tuple(x[i-2]*y[i-1]-x[i-1]*y[i-2] for i in range(3))
def mul(s,x):return tuple(s*i for i in x)
def add(*v):return tuple(sum(c) for c in zip(*v))
def square_maps(C,Y):
    # Enumerate maps X -> rays at Y aligning contacts C in Y's link
    com=[sub(q,Y) for q in C]
    dst=com[:2]+[cross(*com[:2])]
    for a,b in permutations(X,2):
        if dot(a,b)!=dot(*dst[:2]):continue
        for s in (1,-1):
            src=[a,b,mul(s,cross(a,b))]
            co=[cross(src[i-2],src[i-1]) for i in range(3)]
            det=dot(src[0],co[0])
            def rot(u):return add(Y,*[mul(F(dot(u,p),det),v) for p,v in zip(co,dst)])
            mat=[rot(x) for x in X]
            if all(q in mat for q in C): yield mat


def squares():
    require(len(set(X))==8 and all(dot(y,y)==18 for y in X),'square shell')
    require(all(d(y,z)==18 or d(y,z)>=36 for y,z in combinations(X,2)),'pair gap')
    added={}
    for i in (2,3,6,7):
        y=X[i]
        c=[o]+[q for q in X if d(q,y)==18]
        require(len(c)==4,'three common contacts')
        maps=list(square_maps(c,y))
        possible=set()
        for shell in maps:
            fresh=set(shell)-set(c)
            require(len(fresh)==4,'new contacts')
            if any(d(u,o)<=18 for u in fresh):
                continue
            possible.add(tuple(sorted(fresh)))
        require(len(possible)==1,'unique extension')
        added[i]=possible.pop()
        print('Neighbour, maps, surviving shells',i,len(maps),1)
    for i,j in ((2,6),(3,7)):
        a,b=min(((u,v) for u in added[i] for v in added[j] if u!=v),
                key=lambda pair:d(*pair))
        require(d(a,b)==6,'square conflict')
        print('Conflict',i,j,'squared distance',d(a,b),'/18')


def aggregate():
    squares()
    values=net_table()
    angular=squarearea(r)
    sb=(angular-angular**2/(2*T*r*r)).hi()
    sw=(angular**2/(2*T*r*r)).hi()
    # The earlier nonfan analytic branch also included the strip.
    # Give it its own row here, retaining z<=0.
    for p,rate,M in ((0,1001230,0),(4,1000000,300),(10,1000000,306),(40,1000000,329)):
        cap=123484600+p*M*100
        square=sb+up(p*sw,1000)
        use_conflict=square>4*cap
        best=None
        for (j,k),net in values.items():
            m=12-j
            mult=2*(j+4*min(j,5*k)) if use_conflict else 0
            for i,z in enumerate(net):
                t=(i+1)*step
                u=max(i*step,min(T1,t))
                b=up(r2*u*(2*T1-u),2*T1*Q)
                w=up(r2*t*t,2*T0*Q)
                if j==8 and k==0 and i<=1900:
                    z=max(z,0)
                charge=b+up(rate*z,10**6)+up(p*w,1000)
                blended=up(4*charge+mult*square,4*(m+mult))
                if best is None or blended>best[0]:
                    best=(blended,j,k,i)
        print('Endpoint, ceiling, checked maximum, j k i',p,cap,*best)
        require(best[0]<=cap,'aggregate price')
    A=4*root(2)
    beta=rat(1234846,10**6)
    a0=13*(A-rat(5550))/A
    lt(a0*rat(6220)/27,rat(60),'volume interval')
    lt((1-rat(675)*rat(60))**3,(1-rat(60))**2,'secant')
    lt(16*r/(9*288),rat(10),'middle moment panel')
    lt(16*r/(9*722),rat(4),'last moment panel')
    lt(16*r/(9*72),rat(40),'second moment panel')
    lt((rat(6216672500,10**9)*beta)**3,144*pi,'aggregate limit low')
    lt(144*pi,(rat(6216672501,10**9)*beta)**3,'aggregate limit high')
    print('Limit times 1e9 strictly between',6216672500,6216672501)
    def margin(t,c):
        M=rat(300 if t.l>=box(19).l else 306 if t.l>=box(12).l else 329)
        return 144*pi*(1-c*rat(675)*a0/t**3)**3-(4*pi/(9*t**2)+c*(beta+8*r*M/(9*t**2)))**3
    for n,c in [(6,6092),(8,6150),(9,6165),(10,6175),(12,6190),(20,6207),(30,6212),(50,6215),(80,6216)]:
        lt(0,margin(box(n),rat(c)),'tail sample')
        print('Tail',n**9,c)
    for target in (6216562392,6216672500):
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
    # Check the coarser proposed coefficients directly at c<=7.
    mm=14*(A-rat(5550))/A
    b0=rat(1234867871698,10**12)
    lt(mm*7,2,'coarse domain')
    lt((4*pi*100/36+7*16*r*(2*T*r*r)/90)/b0,80,'coarse moment')
    lt(144*pi*(7*mm)**3,(12*b0)**3,'coarse volume')
    print('PASS D')


if __name__=='__main__':
    if Dmode:
        aggregate()
    else:
        finite()
