"""Figure: known and new coefficients on one axis. Values are those printed in the article; the dashed
line is the proved ceiling (54 sqrt(3) pi)^(1/3) of Proposition 5.1 (see facets.py)."""
import matplotlib
matplotlib.use('pdf')
import matplotlib.pyplot as plt
from math import pi
plt.rcParams.update({'font.family':'serif','font.serif':['Nimbus Roman','STIXGeneral','Times'],'font.size':8.5,
                     'pdf.fonttype':42,'axes.linewidth':0.6,'mathtext.fontset':'stix'})
lower=[(0.926,'Bezdek–Reid\n(arbitrary)'),(3.665,'Bezdek–Reid\n(lattice)'),(5.261,'Thm 1.1(i)'),(5.3216,'Thm 1.1(ii)\nlimit'),
       (6.136,'Thm 1.2(i)'),(6.2412,'')]
extra=(6.3746,'Thms 1.2(ii),\n1.3, limits')
upper=[(7.5595,'FCC optimum\n$6\\,\\sqrt[3]{2}$ (Strachan)'),(7.862,'FCC octahedra\n$\\sqrt[3]{486}$ (Bezdek)')]
fig,ax=plt.subplots(figsize=(6.3,1.9))
ax.set_xlim(0,8.2); ax.set_ylim(-1.05,1.45); ax.axhline(0,color='0.2',lw=0.7)
ceiling=(54*3**.5*pi)**(1/3)
ax.plot([ceiling]*2,[-1.05,1.45],color='0.35',lw=0.8,ls=(0,(4,2.5)))
ax.text(ceiling-0.05,1.42,'ceiling of the method\n$(54\\sqrt{3}\\,\\pi)^{1/3}=6.648$ (Prop. 5.1)',ha='right',va='top',fontsize=8)
for k,(x,l) in enumerate(lower):
    up = k%2==0
    y=0.35 if up else -0.35
    ax.plot([x,x],[0,y*0.8],color='0.35',lw=0.5)
    ax.plot(x,0,'o',ms=3.2,color='black')
    ax.text(x,y,l,ha='center',va='bottom' if up else 'top',fontsize=8)
x,l=extra; ax.plot([x,x],[0,-0.28],color='0.35',lw=0.5); ax.plot(x,0,'o',ms=3.2,color='black')
ax.text(6.27,-0.35,l,ha='center',va='top',fontsize=8)
for x,l in upper:
    up = x>7.7
    y=0.35 if up else -0.35
    ax.plot(x,0,'s',ms=3.4,mfc='white',mec='black',mew=0.8,zorder=3)
    ax.plot([x,x],[0,y*0.8],color='0.35',lw=0.5)
    ax.text(x,y,l,ha='center',va='bottom' if up else 'top',fontsize=8)
ax.set_yticks([]); ax.set_xticks(range(0,9))
for s in ('left','right','top'): ax.spines[s].set_visible(False)
ax.set_xlabel('coefficient $q$ in $6N-E\\geq qN^{2/3}$')
fig.tight_layout(pad=0.2)
fig.savefig('limits.pdf',metadata={'CreationDate':None,'ModDate':None,'Creator':None,'Producer':None})
