"""Exact exposed area of a face site of a face-centered cubic half-space, doubled coordinates
(contact distance 2), and the resulting quotient W(4 sqrt 2)/B of Section 1.5.
The exposed part is the graph over the facet's Voronoi polygon (Proposition 5.1), so its flux through the
face equals the polygon's area F: 2 sqrt 3 at (111), 4 at (100). B = (a - a^2/S_r)/m exceeds F/m.
The last column repeats the area by counting 2*10^7 equal-area grid directions against all lattice balls."""
import itertools
import numpy as np, mpmath as mp
mp.mp.dps=30
def a111(r):
    w=mp.asin(1/mp.sqrt(3*(r*r-1))); return 2*mp.pi*r*r-12*r*(r*mp.atan(r*mp.tan(w))-w)
def a100(r):
    return 8*mp.quad(lambda t:r*(r-mp.sqrt(r*r-mp.sec(t)**2)),[0,mp.pi/4])
K=(144*mp.pi)**(mp.mpf(1)/3)
L=np.array([p for p in itertools.product(range(-6,7),repeat=3) if sum(p)%2==0],float)*2**.5
def grid(nrm,r,M=20_000_000,B=1_000_000):
    n=np.array(nrm,float); n/=np.linalg.norm(n)
    H=L[L@n<1e-9]; q=np.linalg.norm(H,axis=1); H=H[(q>1e-9)&(q<2*r)]; half=(H*H).sum(1)/2; hit=0
    for s in range(0,M,B):
        i=np.arange(s,s+B); z=1-(2*i+1)/M; t=np.sqrt(1-z*z); f=np.pi*(3-5**.5)*i
        hit+=(np.c_[t*np.cos(f),t*np.sin(f),z]@H.T*r<half).all(1).sum()
    return 4*np.pi*r*r*hit/M
print('ceiling (54 sqrt3 pi)^(1/3) =',mp.nstr((54*mp.sqrt(3)*mp.pi)**(mp.mpf(1)/3),13))
print('r, facet, m, a, B=(a-a^2/S_r)/m, K/B, grid count of a')
for r,name in ((mp.sqrt(2),'sqrt2'),(mp.mpf(100)/63,'100/63'),(mp.mpf(16)/9,'16/9'),(mp.mpf(2),'2'),(mp.mpf(4),'4')):
    for nm,f,nrm,m in (('111',a111,(1,1,1),3),('100',a100,(1,0,0),4)):
        a=f(r); B=(a-a*a/(4*mp.pi*r*r))/m
        print(name,nm,m,mp.nstr(a,9),mp.nstr(B,9),mp.nstr(K/B,7),f'{grid(nrm,float(r)):.5f}')
