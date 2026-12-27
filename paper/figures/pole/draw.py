"""Figure for Supplement A: the walk around the quadrilateral and its development on the icosahedron (schematic)."""
import matplotlib; matplotlib.use('pdf')
import matplotlib.pyplot as plt, numpy as np
plt.rcParams.update({'font.family':'serif','font.serif':['Nimbus Roman','STIXGeneral','Times'],'font.size':9,'pdf.fonttype':42,'mathtext.fontset':'stix'})
fig,(a,b)=plt.subplots(1,2,figsize=(5.6,2.35))
q=np.array([(-1,1),(1,1),(1,-1),(-1,-1)],float)
a.fill(*q.T,color='0.88'); a.text(0,0,'$Q$',ha='center',va='center')
for i in range(4):
    p,s=q[i],q[(i+1)%4]; m=(p+s)/2; t=m*2.0
    a.plot(*np.array([p,s]).T,color='black',lw=1); a.plot(*np.array([p,t,s]).T,color='black',lw=.8); a.plot(*t,'o',ms=3,color='black')
    a.text(*(m*1.36),f'$T_{i+1}$',ha='center',va='center')
for i in range(4):
    a.plot(*q[i],'o',ms=4,color='black'); a.text(*(q[i]*np.array([1.22,1.2])),f'$q_{i+1}$',ha='center',va='center')
th=np.linspace(np.pi/2+.28,np.pi/2+.28-2*np.pi+.55,200); a.plot(2.35*np.cos(th),2.35*np.sin(th),color='0.45',lw=.9,ls=(0,(4,2))); 
a.annotate('',xy=(2.35*np.cos(th[-1]),2.35*np.sin(th[-1])),xytext=(2.35*np.cos(th[-8]),2.35*np.sin(th[-8])),arrowprops=dict(arrowstyle='->',color='0.45',lw=.9)); a.text(2.0,1.95,r'$\gamma$')
s3=3**.5; P=dict(a=np.array([-1,0.]),b=np.array([1,0.]),c=np.array([0,-s3]))
b.fill(*np.array(list(P.values())).T,color='0.88'); g=sum(P.values())/3; b.text(*g,'$D$',ha='center',va='center')
for x,y in ('ab','bc','ca'):
    m=(P[x]+P[y])/2; t=m+(m-g)*3
    b.plot(*np.array([P[x],P[y]]).T,color='black',lw=1); b.plot(*np.array([P[x],t,P[y]]).T,color='black',lw=.8); b.text(*(m+(m-g)*1.0),{'ab':'$T_1,T_4$','bc':'$T_2$','ca':'$T_3$'}[x+y],ha='center',va='center',fontsize=8)
lab=dict(a='$a$: $q_1$, $q_4$',b='$b$: $q_2$, then $q_1$',c='$c$: $q_3$')
b.text(P['a'][0]-.12,.12,lab['a'],ha='right'); b.text(P['b'][0]+.12,.12,lab['b'],ha='left'); b.text(0.16,-s3-.28,lab['c'],ha='left')
for v in P.values(): b.plot(*v,'o',ms=4,color='black')
for x in (a,b): x.set_aspect('equal'); x.axis('off')
a.set_xlim(-2.7,2.7); a.set_ylim(-2.6,2.6); b.set_xlim(-3,3.4); b.set_ylim(-2.9,2.0)
fig.subplots_adjust(0,0,1,1,0,0); fig.savefig('polefig.pdf',metadata={'CreationDate':None,'ModDate':None,'Creator':None,'Producer':None})
