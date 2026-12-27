"""Planar schematic of the reduction: enlarged disks of radius r=16/9 about doubled centers
(spacing 2) of a patch of the triangular lattice. Bold arcs are exposed boundary, thin lines are
cell boundaries inside the union, dashed segments are missing contacts of one marked site."""
import numpy as np, matplotlib
matplotlib.use('pdf')
import matplotlib.pyplot as plt
plt.rcParams.update({'font.family':'serif','font.serif':['Nimbus Roman','STIXGeneral','Times'],
                     'font.size':8.5,'pdf.fonttype':42,'mathtext.fontset':'stix'})
r=16/9
e1=np.array([2.0,0]); e2=np.array([1.0,np.sqrt(3)])
lat=[i*e1+j*e2 for i in range(-4,5) for j in range(-4,5)]
lat=[p for p in lat if np.linalg.norm(p)<6.2]
# cluster: points inside a hexagon of radius 4 cut by a slanted top face
P=[p for p in lat if np.linalg.norm(p)<=4.01 and p[1]<=2.0*np.sqrt(3)/2*1.01+0.0]
P=np.array(P)
site=np.array([1.0,np.sqrt(3)])   # a site on the top face
fig,ax=plt.subplots(figsize=(4.4,2.9))
# cells inside the union, by nearest-center labels on a grid
xs=np.linspace(-6.5,6.5,1300); ys=np.linspace(-5.6,4.4,1000)
X,Y=np.meshgrid(xs,ys)
d=np.stack([np.hypot(X-p[0],Y-p[1]) for p in P])
lab=d.argmin(0).astype(float); inside=d.min(0)<=r
ax.contourf(X,Y,inside.astype(float),levels=[0.5,1.5],colors=['0.90'])
L=np.where(inside,lab,np.nan)
ax.contour(X,Y,L,levels=np.arange(len(P))+0.5,colors='0.55',linewidths=0.35)
# exposed arcs
k=int(np.argmin(np.hypot(*(P-site).T)))
for i,p in enumerate(P):
    th=np.linspace(0,2*np.pi,1441); C=p+r*np.c_[np.cos(th),np.sin(th)]
    free=np.all([np.hypot(*(C-q).T)>r-1e-9 for j,q in enumerate(P) if j!=i],axis=0)
    seg=np.split(np.arange(len(th)),np.where(np.diff(free.astype(int))!=0)[0]+1)
    for s in seg:
        if free[s[0]]:
            ax.plot(C[s,0],C[s,1],color='black' if i!=k else 'black',lw=2.4 if i==k else 0.9,solid_capstyle='butt')
ax.plot(P[:,0],P[:,1],'o',ms=2.2,color='black')
# missing contacts of the marked site
nb=[site+v for v in [e1,-e1,e2,-e2,e2-e1,e1-e2]]
for q in nb:
    if not any(np.allclose(q,p) for p in P):
        ax.plot([site[0],q[0]],[site[1],q[1]],ls=(0,(2.5,1.6)),color='black',lw=0.8)
        ax.plot(q[0],q[1],'o',ms=3.2,mfc='white',mec='black',mew=0.7)
ax.plot(*site,'o',ms=3.6,color='black')
ax.annotate('exposed arc of $i$',xy=(site[0]+0.9,site[1]+1.55),xytext=(2.9,4.0),fontsize=8,
            arrowprops=dict(arrowstyle='-',lw=0.5,color='0.2'))
ax.annotate('missing contact',xy=(0.5,np.sqrt(3)+0.87),xytext=(-6.3,4.0),fontsize=8,
            arrowprops=dict(arrowstyle='-',lw=0.5,color='0.2'))
ax.annotate('cell of a center',xy=(1.0,-1.2),xytext=(4.6,-4.6),fontsize=8,
            arrowprops=dict(arrowstyle='-',lw=0.5,color='0.2'))
ax.text(site[0]+0.15,site[1]-0.45,'$i$',fontsize=9)
ax.text(-3.95,-2.35,'$U$',fontsize=11,style='italic')
ax.set_aspect('equal'); ax.axis('off'); ax.set_xlim(-6.4,6.4); ax.set_ylim(-5.6,4.5)
fig.tight_layout(pad=0.1)
fig.savefig('union.pdf',metadata={'CreationDate':None,'ModDate':None,'Creator':None,'Producer':None})
