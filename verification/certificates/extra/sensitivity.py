"""The analytical rows of Table 6 of the article: what the constants become when one refinement is dropped.
Floating point, for orientation only. Not part of the proof. Needs numpy and scipy. Takes a few seconds."""
import numpy as np
from scipy.optimize import brentq
pi=np.pi; S=39.716; r=16/9; W=lambda v:(4.5*pi*v*v)**(1/3)
K={5:12.5,6:11,7:9.5,8:8,9:6.5,10:5,11:3.5}
b0={5:((2.264,14.059),)*2,6:((2.028,12.333),(2.0875,12.498)),7:((1.848,10.907),(1.909,11.052)),8:((1.719,9.710),(1.775,9.820)),9:((1.620,8.647),(1.676,8.733)),10:((1.534,7.654),)*2,11:((1.407,6.660),)*2}
b1={5:(2.039,13.296),6:(1.882,11.873),7:(1.729,10.569),8:(1.575,9.372),9:(1.459,8.345),10:(1.333,7.381),11:(1.079,6.405)}
b2={5:(1.875,12.536),6:(1.753,11.255),7:(1.612,10.020),8:(1.441,8.837),9:(1.221,7.727),10:(.909,6.695),11:(.4,5.781)}
i2=dict(zip(range(5,12),(4.914,5.063,5.184,5.275,5.275,5.335,5.335)))
lag={(0,5):((.941,4.73),)*2,(0,6):((.983,4.92),(.982,4.79)),(0,7):((.999,5.82),(1.0,5.65)),(0,8):((1.014,6.33),(1.014,6.14)),(1,5):((.968,5.27),),(1,6):((1.029,5.51),),(1,7):((1.065,6.22),)}
beta=lambda j:.97 if j<=10 else .90
def rows(jmin,wind=True,cubic=True,clean=True,beta_on=True,rho_on=True,mult=True):
    R=[]
    def add(j,b,U0,U1,z,us,lg):
        m=12-j
        for u,zz in us:
            pcs=[('l',u)] if (lg is None or not cubic) else ([('l',u)] if u<=.94 else [])+([('u',u)] if u>=.94 else [])
            for t,uu in pcs:
                Q0=2*uu-1; Q1=16*Q0/9 if t=='l' else (8*Q0-4*(lg[0]-lg[1]*(1-uu)))/3
                R.append((U0+(U1-U0)*uu,m,b*uu-m*b*b*Q0/S,zz/m,m*b*b*r*Q1/S,(j,t,uu,zz)))
    for j in range(jmin,12):
        for io in (0,1) if 6<=j<=9 else (0,):
            b,U=b0[j][io]; lg=lag.get((0,j)); lg=lg[io] if lg else None; e=.9931 if (j==6 and io==0 and wind) else 1
            add(j,b,5.372,U,None,[(0,-io),(.94,-io),(e,-io)] if lg and cubic else [(0,-io),(e,-io)],lg)
        b,U=b1[j]; lg=lag.get((1,j)); lg=lg[0] if lg else None
        if j==5 or not beta_on: us=[(0,2.5),(1,2.5)]
        else: us=[(0,2.5),(beta(j),2.5),(beta(j),2),(1,2)]
        if lg and cubic: us.append((.94,2.5))
        add(j,b,5.372,U,None,us,lg)
        b,U=b2[j]; rho=.98 if j>=6 and rho_on else 1
        add(j,b,i2[j],U,None,[(0,2*K[j]),(rho,4)],None)
    return R
def zero(R,A,n,d,lam):
    x=1/n; U,m,B,z,J=(np.array([q[k] for q in R],float) for k in range(5)); L=2*(U-A)/m
    f=lambda c:(W(A+c*L*x)-c*(B+lam*z)-(pi/9*d*d+c*J/d)*x**(2/3)).min(); return brentq(f,.5,6.5)
def best(R,A,n):
    from scipy.optimize import minimize
    q=min((minimize(lambda p:-zero(R,A,n,abs(p[0])+1e-3,abs(p[1])),(d,l),method='Nelder-Mead',options=dict(xatol=1e-4,fatol=1e-7)) for d,l in ((2.2,.17),(1.9,.15))),key=lambda s:s.fun); return -q.fun
ns=[3.02,3.3,3.6,4,5,6.5,8,10,11.6,14,18,24,36,50,80,150,400]
def report(name,**k):
    A=5.5395 if k.get('clean',True) else 5.5087
    v=[best(rows(5 if n<4 else 6,**k),A,n) for n in ns]; i=int(np.argmin(v)); lim=zero(rows(6,**k),A,1e12,1.7,.164); limb=best(rows(6,**k),A,1e12)
    print(f'{name:46s} min {v[i]:.4f} at n={ns[i]:<5}  limit {limb:.4f}   n=3.02:{v[0]:.3f} n=4:{v[3]:.3f} n=11.6:{v[8]:.3f} n=36:{v[12]:.3f}',flush=True)
report('all refinements (5.264, limit 5.32444)')
report('no winding argument (B.7)',wind=False)
report('no clean-cell argument (Prop. 3.3)',clean=False)
report('no cubic and lag refinement (B.8)',cubic=False)
report('no close-extra refinement (1.052 in Prop. 3.4)',beta_on=False,rho_on=False)
report('no winding, no close-extra',wind=False,beta_on=False,rho_on=False)
report('no winding, clean, close-extra',wind=False,beta_on=False,rho_on=False,clean=False)
report('none of the four',wind=False,beta_on=False,rho_on=False,clean=False,cubic=False)
