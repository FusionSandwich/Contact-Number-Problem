"""Figure: charge of a special site against h=r/l. Numerical dots from quadrature.cpp; lines are the formulas of Section 4.3."""
import matplotlib; matplotlib.use('pdf'); import matplotlib.pyplot as plt, numpy as np
from pathlib import Path
plt.rcParams.update({'font.family':'serif','font.serif':['Nimbus Roman','STIXGeneral','Times'],'font.size':9,'pdf.fonttype':42,'axes.linewidth':0.6,'mathtext.fontset':'stix'})
A,S,V=6.124338,31.68917,4.848579
h=np.linspace(0,1/144,50); p=16*h/9
pts=np.loadtxt(Path(__file__).with_name('points.txt'))
f,ax=plt.subplots(figsize=(4.6,2.25))
ax.plot(h*1e3,A-(1-p)*A*A/S,color='k',lw=1.1); ax.plot(h*1e3,4*(1.23+.27*p),color='k',lw=.9,ls=(0,(5,2.5))); ax.plot(h*1e3,4.849+11.7*h,color='k',lw=1.1,ls=':'); ax.plot(pts[:,0]*1e3,pts[:,1],'o',ms=2.8,color='k')
x=4.6
ax.text(.15,4.9445,'chord bound',va='bottom'); ax.text(.15,4.9255,r'allowance $4(\beta+0.27p)$',va='bottom'); ax.text(3.3,4.8955,'bound from the vector area',ha='right',va='bottom'); ax.text(5.2,4.8565,'numerical value',ha='center',va='bottom')
ax.set_xlim(0,7.1); ax.set_ylim(4.84,4.965); ax.set_xlabel(r'$10^3h$'); ax.set_ylabel('charge')
for s in ('right','top'): ax.spines[s].set_visible(False)
f.tight_layout(pad=.3); f.savefig(Path(__file__).with_name('opening.pdf'),metadata={'CreationDate':None,'ModDate':None,'Creator':None,'Producer':None})
