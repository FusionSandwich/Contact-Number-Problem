"""Scalar checks for the analytical comparison. All decimal inputs are exact."""
from fractions import Fraction as Q

def require(test, *context):
    if not test:
        raise ValueError(context)

def nums(s):
    return list(map(Q, s.split()))

A,S,r = nums("5.535 39.716 16/9")
star = Q("1.62") - 3*Q("1.62")**2/S
# j, k, receipt, b, U1, optional I and P'
data = """5 0 0 2.264 14.059 .941 4.73
5 1 0 2.039 13.296 .968 5.27
5 2 0 1.875 12.536
6 0 0 2.028 12.333 .983 4.92
6 0 1 2.0875 12.498 .982 4.79
6 1 0 1.882 11.873 1.029 5.51
6 2 0 1.753 11.255
7 0 0 1.848 10.907 .999 5.82
7 0 1 1.909 11.052 1.000 5.65
7 1 0 1.729 10.569 1.065 6.22
7 2 0 1.612 10.020
8 0 0 1.719 9.710 1.014 6.33
8 0 1 1.775 9.820 1.014 6.14
8 1 0 1.575 9.372
8 2 0 1.441 8.837
9 0 0 1.620 8.647
9 0 1 1.676 8.733
9 1 0 1.459 8.345
9 2 0 1.221 7.727
10 0 0 1.534 7.654
10 1 0 1.333 7.381
10 2 0 .909 6.695
11 0 0 1.407 6.660
11 1 0 1.079 6.405
11 2 0 .400 5.781"""

def rows(payment, five=False):
    for line in data.splitlines():
        j,k,i,b,v,*upper = nums(line)
        if j == 5 and not five:
            continue
        m = 12-j
        K = (40-3*j)/2
        w = Q("5.372") if k < 2 else nums("4.914 5.063 5.184 5.275 5.275 5.335 5.335")[int(j)-5]
        beta = Q(".90" if j == 11 else ".97")
        rho = Q(1) if j == 5 else Q(".98")
        end = rho if k == 2 else Q(".9931") if (j,k,i)==(6,0,0) else Q(1)
        points = [(Q(0),False),(end,bool(upper))]
        if upper:
            points += [(Q(".94"),flag) for flag in (False,True)]
        if k == 1 and j >= 6:
            points.append((beta,bool(upper)))
        for u,high in points:
            z = -i if k==0 else (Q("2.5") if j==5 or u<=beta else 2) if k==1 else 2*(K-(K-2)*u/rho)
            q = 2*u-1
            q1 = (8*q-4*(upper[0]-upper[1]*(1-u)))/3 if high else 16*q/9
            yield (j,k,i,u,high), 2*(w+(v-w)*u-A)/m, b*u+payment*z/m-m*b*b*q/S, m*b*b*r*q1/S

bands = """3 4 5.322 2.5 .135 .048 1
4 10.07 5.32156 2.279 .16206 .00003 1
10.07 11.561 5.30125 2.276 .166 .000005 0
11.561 36 5.261 2.24 .1775 .00014 17
36 0 5.261 2.09 .177 .00073 26
10.07 10.093 5.32114 2.279 .16213 .00007 0 1022 1028
10.093 10.113 5.32061 2.279 .16218 .00033 0 1029 1034
10.113 10.146 5.31959 2.279 .16227 .00097 0 1035 1044
11.561 11.573 5.301156 2.276 .166028 .00001 0 1546 1550
11.573 11.598 5.300781 2.276 .166085 .00009 0 1551 1560
11.598 11.628 5.300457 2.276 .166153 .00009 0 1561 1572"""

def floor_root(v,k):
    lo,hi = 0,1
    while hi**k <= v:
        hi *= 2
    while hi-lo>1:
        a = (hi+lo)//2
        if a**k <= v:
            lo = a
        else:
            hi = a
    return lo

def finite():
    counts = [0,0,0,0]
    for ix,line in enumerate(bands.splitlines()):
        left,right,c,d,p,eps,expected,*patch = nums(line)
        M,H = nums("14.13716 .349066" if patch else "14.137 .3491")
        if patch:
            start,end = map(int,patch)
            require(left**3 <= start <= end <= right**3, line)
            target = Q("5.32156" if start < 1500 else "5.30125")
            for n in range(start,end+1):
                require(c<=target and floor_root(c**3*n*n,3)==floor_root(target**3*n*n,3),n)
                counts[3]+=1
        xs = [1/left,1/right if right else Q(0)]
        lower = [Q(floor_root(x*x*10**21,3),10**7) for x in xs]
        inside = 0
        for name,L,B,J in rows(p,ix==0):
            l,b,h = c*L,c*B,H*d*d+c*J/d
            for x,y in zip(xs,lower):
                if h>0 and y**3<x*x:
                    y += Q(1,10**7)
                require(A+l*x>0 and (b+h*y+eps)**3 < M*(A+l*x)**2,line,name,x)
                counts[int(bool(patch))]+=1
            def sign(x):
                return (M*l**3-l*h**3)*x-A*h**3
            if l>0 and h>0 and sign(xs[1])<0<sign(xs[0]):
                require((b+eps)**3<A*A*(M-h**3/l**2),line,name)
                inside += 1
        require(inside==expected,line,inside)
        counts[2]+=inside
    require(counts==[680,792,45,50],counts)
    print("PASS endpoint cubes, extension cubes, interior minima, integer patches", *counts)

def polynomials():
    for d,q,l,t,margin in map(nums,["1.75 2.8 7 1/4 .00104","1.684 2.10 6.8 1/10 .000146"]):
        for name,L,B,J in rows(Q(".164")):
            a = Q("5.261")*(star-B)
            b = q*star-Q(".3491")*d*d-max(Q("5.261")*J,Q("5.322")*J)/d
            e = min(Q(".90")*Q("5.261")*L,Q(".94")*Q("5.322")*L)-l*star
            require(a>=0 and (a or b>0) and a+b*t*t+e*t**3>margin and
                    not (b<0<e and -2*b<3*e*t),name)
    print("PASS two sets of 66 polynomial tests")

if __name__ == "__main__":
    finite()
    polynomials()
