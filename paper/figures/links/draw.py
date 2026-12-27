"""Figures: the saturated links (Lemma D.6) and the two-square link of Section 4.3. Computed from the exact coordinates."""
import matplotlib; matplotlib.use('pdf')
import matplotlib.pyplot as plt, numpy as np
from itertools import combinations
plt.rcParams.update({'font.family':'serif','font.serif':['Nimbus Roman','STIXGeneral','Times'],'font.size':9,'pdf.fonttype':42,'mathtext.fontset':'stix'})
n=lambda v:v/np.linalg.norm(v)
def rot(p,ax,t): return p*np.cos(t)+np.cross(ax,p)*np.sin(t)+ax*(ax@p)*(1-np.cos(t))
tau=np.arccos(1/3); s3=3**.5
hub=np.array([0,0,1.]); e=np.array([s3/2,0,.5])
fan=[hub]+[rot(e,hub,i*tau) for i in range(5)]
tr=[np.array([1.,0,0]),np.array([.5,s3/2,0]),np.array([.5,s3/6,(2/3)**.5])]
strip=list(tr)
while len(strip)<8: strip.append(2/3*(strip[-1]+strip[-2])-strip[-3])
star=tr+[2/3*(tr[i-1]+tr[i-2])-tr[i] for i in range(3)]
sq=[np.array(p)/18**.5 for p in [(3,0,3),(0,3,3),(0,-3,3),(-3,0,3),(4,1,-1),(1,4,-1),(3,-3,0),(-3,3,0)]]
def edges(P): return [(i,j) for i,j in combinations(range(len(P)),2) if abs(P[i]@P[j]-.5)<1e-9]
def chart(P,c,up):
    c=n(c); x=n(np.cross(up,c)); y=np.cross(c,x)
    def f(p):
        t=np.arccos(np.clip(p@c,-1,1)); q=np.array([p@x,p@y]); m=np.linalg.norm(q)
        return q*0 if m<1e-12 else q/m*t
    return f
def arc(f,a,b,k=24): return np.array([f(n(a*(1-t)+b*t)) for t in np.linspace(0,1,k)])
def draw(ax,P,c,up,names=None,squares=()):
    f=chart(P,c,up); E=edges(P); S=set(E)
    for i,j,k in combinations(range(len(P)),3):
        if {(i,j),(i,k),(j,k)}<=S: ax.fill(*np.vstack([arc(f,P[i],P[j]),arc(f,P[j],P[k]),arc(f,P[k],P[i])]).T,color='0.86',lw=0)
    for q in squares: ax.fill(*np.vstack([arc(f,P[q[i-1]],P[q[i]]) for i in range(4)]).T,fc='none',ec='0.55',hatch='////',lw=0)
    for i,j in E: ax.plot(*arc(f,P[i],P[j]).T,color='black',lw=.9)
    for i,p in enumerate(P):
        q=f(p); ax.plot(*q,'o',ms=3.6,color='black')
        if names:
            d=q/max(np.linalg.norm(q),1e-9)*.24; ax.text(*((q+d) if np.linalg.norm(q)>.7 else q+[.17,0]),names[i],ha='center',va='center',fontsize=8,bbox=dict(fc='white',ec='none',pad=.6,alpha=.9) if np.linalg.norm(q)<.7 else None)
    ax.set_aspect('equal'); ax.axis('off'); ax.margins(.12)
E4=edges(sq); adj=lambda i:{a+b-i for a,b in E4 if i in(a,b)}
quads=[q for q in combinations(range(8),4) for q in [(q[0],a,b,c) for a,b,c in __import__('itertools').permutations(q[1:]) if a<c] if q[1] in adj(q[0]) and q[2] in adj(q[1]) and q[3] in adj(q[2]) and q[0] in adj(q[3]) and q[2] not in adj(q[0]) and q[3] not in adj(q[1])]
quads=[q for q in quads if abs(sq[q[0]]@sq[q[2]])<1e-9 and abs(sq[q[1]]@sq[q[3]])<1e-9]
assert len(quads)==2 and len(E4)==13,quads
shared=set(quads[0])&set(quads[1]); assert len(shared)==2
for P,j in ((fan,6),(strip,8),(star,6),(sq,8)): assert len(P)==j and len(edges(P))==2*j-3 and all(np.linalg.norm(a-b)>1-1e-9 for a,b in combinations(P,2))
fig,axs=plt.subplots(1,4,figsize=(6.3,1.8))
draw(axs[0],fan,hub,np.array([0,1.,0])); draw(axs[1],strip,sum(strip[2:6]),strip[7]-strip[0]); draw(axs[2],star,sum(tr),tr[2]-tr[0])
c=sum(sq[i] for i in shared); a,b=shared; draw(axs[3],sq,c,sq[a]-sq[b],squares=quads)
for ax,t in zip(axs,('fan','strip','star','two squares')): ax.set_xlim(*(np.mean(ax.get_xlim())+np.array([-2.15,2.15]))); ax.set_ylim(*(np.mean(ax.get_ylim())+np.array([-2.15,2.15]))); ax.text(.5,-.02,t,transform=ax.transAxes,ha='center',va='top',fontsize=9)
fig.subplots_adjust(0,.1,1,1,.05,0); fig.savefig('linkfig.pdf',metadata={'CreationDate':None,'ModDate':None,'Creator':None,'Producer':None})
# The special link with the names of the text (left) and the opposite side with its opening at r=1.588 (right).
r=1.588; fig,axs=plt.subplots(1,2,figsize=(5.2,2.6)); up=sq[6]-sq[7]
draw(axs[0],sq,c,up,names=[f'$X_{i}$' for i in range(8)],squares=quads)
w=n(-c); x=n(np.cross(up,w)); y=np.cross(w,x); R=2.0; m=801; t=np.linspace(-R,R,m); U,V=np.meshgrid(t,t); q=np.hypot(U,V)+1e-12
p=np.cos(q)[...,None]*w+(np.sin(q)/q)[...,None]*(U[...,None]*x+V[...,None]*y)
free=np.max(p@np.array(sq).T,axis=-1)
area=(np.sinc(q/np.pi)*(free<1/r)).sum()*(2*R/(m-1))**2; print('angular area of the opening',area); assert abs(area-2.4289)<2e-3
a2=axs[1]; a2.contourf(U,V,free,levels=[-2,1/r],colors=['0.75']); a2.contour(U,V,free,levels=[1/r],colors='black',linewidths=1)
f=chart(sq,w,up)
for i,z in enumerate(sq):
    d=f(z)
    if np.linalg.norm(d)<R: a2.plot(*d,'o',ms=3.6,color='black'); a2.text(*(d*1.13),f'$X_{i}$',ha='center',va='center',fontsize=8)
a2.set_aspect('equal'); a2.axis('off'); a2.set_xlim(-2.2,2.2); a2.set_ylim(-2.2,2.2)
fig.subplots_adjust(0,0,1,1,0,0); fig.savefig('squarefig.pdf',metadata={'CreationDate':None,'ModDate':None,'Creator':None,'Producer':None})
