"""Four monochrome drawings for the contact deficit paper. Run with PyMuPDF."""
import fitz
from pathlib import Path
from math import *
dest=Path(__file__).resolve().parent/'figs'
dest.mkdir(exist_ok=True)
def panel(height):
    global doc,p
    doc=fitz.open()
    p=doc.new_page(width=320,height=height)
    for name,font in [('roman','tiro'),('italic','tiit')]:
        p.insert_font(fontname=name,fontbuffer=fitz.Font(font).buffer)
def txt(x,y,s,i=False,sz=9):
    p.insert_text((x,y),s,fontsize=sz,fontname='italic' if i else 'roman')
def path(a,w=.8,g=.12,d=None,f=None):
    p.draw_polyline(a,width=w,color=(g,),dashes=d,fill=None if f is None else (f,),closePath=f is not None,lineJoin=1)
def disk(c,r=2,f=.08,w=.6,g=.12):
    p.draw_circle(c,r,color=(g,),fill=None if f is None else (f,),width=w)
def arc(c,r,a,b):
    return [(c[0]+r*cos(z),c[1]-r*sin(z)) for z in [a+(b-a)*j/80 for j in range(81)]]
def arrow(a,b):
    t=atan2(b[1]-a[1],b[0]-a[0])
    path([a,b])
    path([(b[0]-5*cos(t-.37),b[1]-5*sin(t-.37)),b,(b[0]-5*cos(t+.37),b[1]-5*sin(t+.37))],f=.12)
dash='[3 2] 0'
def save(name,caption):
    doc.subset_fonts()
    doc.save(dest/(name+'fig.pdf'),garbage=4,deflate=True,no_new_id=True)
    (dest/(name+'fig.tex')).write_text(r"""\begin{figure}[tbp]
\centering
\includegraphics[width=0.96\linewidth]{NAMEfig.pdf}
\caption{CAPTION}\label{fig:NAME}
\end{figure}
""".replace('NAME',name).replace('CAPTION',caption),encoding='utf8')
    doc.close()
# Section of two balls with both chord ends strictly exposed.
panel(99)
for c in [(94,63),(51,48)]: disk(c,32,.94)
# Draw only the exterior of the union, keeping internal boundaries dashed.
for c,d in [((51,48),(94,63)),((94,63),(51,48))]:
    t=atan2(c[1]-d[1],d[0]-c[0]); h=acos(dist(c,d)/64)
    path(arc(c,32,t+h,t+2*pi-h),1)
    path(arc(c,32,t-h,t+h),.45,.55,dash)
a,b=51-sqrt(32**2-22**2),51+sqrt(32**2-22**2)
arrow((6,26),(139,26))
path([(a,26),(b,26)],2.4)
for x in [a,b]: disk((x,26))
txt(a-10,21,'u',True);txt(b+4,21,'v',True)
txt(43,60,'U',True)
txt(158,14,'One component on the line')
a,b=166,166+b-a
for x in (a,b,a+75,b+75): path([(x,35),(x,81)],.5,.6,dash)
arrow((a,28),(a+75,28));txt(a+35,24,'s',True)
for x in (a,a+75):
    path([(x,48),(x+b-a,48)],2,0 if x==a else .45)
    for z in (x,x+b-a): disk((z,48),1.8,0 if x==a else .45)
txt(170,62,'original');txt(244,62,'translated')
path([(a,74),(b,74)],2.5)
path([(b,74),(a+75,74)],1,.15,dash)
txt(178,88,'loss');txt(b+1,88,'saving')
save('chord',r'Same-sphere correction (schematic). The exposed directions $u,v$ delimit a component of length $r\delta$. For a shift $s>r\delta$ along the line, counting $s$ at the start overestimates the loss by at least $s-r\delta$. Other components can only reduce the loss.')
# Gnomonic coordinates: a cap about the projection pole becomes a round disk.
panel(98)
c=(69,86); r=73; h=.83
for a in [pi/2-h,pi/2+h]:
    end=arc(c,r,a,a)[0];path([c,end],.7);disk(end)
path(arc(c,51,pi/2-h,pi/2+h),.9,.38,dash)
path(arc(c,16,pi/2-h,pi/2+h))
path(arc(c,r,pi/2-h,pi/2+h),1.6)
arrow((69,32),(69,17))
txt(66,66,'q',True);txt(77,31,'growth')
txt(60,96,'pole')
c=(225,86)
l=arc(c,r,pi/2-h,pi/2+h)
path(l,0,.85,None,.85)
path(l,1.5)
path([l[0],l[-1]],1.1,.1,dash)
for z in (l[0],l[-1]):disk(z)
path([(225,24),(258,8),(273,8)],.5)
txt(277,11,'gain')
txt(194,51,'geodesic chord')
txt(167,13,'free side',True);txt(207,78,'cap side',True)
save('cap',r'Cap growth and straightening in a gnomonic chart centered at the cap pole. The dashed arc marks an earlier radius. On the right the dashed segment represents the shorter great-circle path. Replacing the solid arc by it adds the shaded region to the free side. Chart areas and lengths are distorted.')
# A planar model of the sector/triangle chain, then the axial projection.
panel(108)
def polar(c,r,t):return (c[0]+r*cos(t),c[1]-r*sin(t))
def ring(c,r):return [polar(c,r,pi/2+2*pi*i/5) for i in range(5)]
c=(71,54); R=49; r=32; a=pi/5
centers=ring(c,R)
for j,x in enumerate(centers):
    y=centers[(j+1)%5]
    z=polar(c,R*cos(a)-sqrt(r*r-R*R*sin(a)**2),pi/2+(2*j+1)*a)
    path([x,y,z],.65,.35,None,.73)
for j,x in enumerate(centers):
    h=asin(R*sin(a)/r)-a
    t=pi*1.5+2*j*a
    l=arc(x,r,t-h,t+h)
    path([x]+l,.6,.35,None,.93)
    path(l,1.5)
path(centers+[centers[0]],.95)
for x in centers:disk(x)
txt(63,57,'disk',True)
path([(100,33),(121,22),(130,22)],.5)
txt(133,25,'triangle')
path([(105,44),(123,54),(130,54)],.5)
txt(133,57,'sector')
txt(131,90,'turn')
path([(71,80),(109,87),(127,87)],.5)
c=(247,54);v=ring(c,47)
for x in v: path([x,c],.6,.45,dash)
path(v+[v[0]],1)
for x in v:disk(x)
arrow(v[0],((v[0][0]+v[1][0])/2,(v[0][1]+v[1][1])/2))
disk(c,2.6,1)
txt(254,57,'axis',True)
save('wind',r'Topology of the hypothetical five-arc disk (schematic). Adding sectors and turn triangles cancels the interior edges and leaves the center walk. The second panel illustrates winding in projection perpendicular to $w$. Only the axis is marked, since $w$ and $-w$ project to the same point. The proof allows repeated centers.')
# The contact graph is exact. The seam is viewed from the positive Y axis.
panel(107)
v=[(72,34),(72,73),(18,34),(18,73),(126,34),(126,73),(72,6),(72,101)]
P=[(3,0,3),(0,3,3),(0,-3,3),(-3,0,3),(4,1,-1),(1,4,-1),(3,-3,0),(-3,3,0)]
edges=[(i,j) for i in range(8) for j in range(i) if sum((x-y)**2 for x,y in zip(P[i],P[j]))==18]
assert len(edges)==13
for i,j in edges:path([v[i],v[j]],1)
for i,x in enumerate(v):
    disk(x,2.65,1 if i<2 else .1,1)
    dx,dy=[(6,12),(6,-5),(-11,3),(-11,3),(6,3),(6,3),(10,2),(10,4)][i]
    txt(x[0]+dx,x[1]+dy,str(i))
c=(237,55)
disk(c,40,None)
arrow((188,55),(295,55));arrow((237,96),(237,8))
txt(299,58,'U',True);txt(242,10,'W',True)
path(arc(c,40,pi-.39,pi+.39),3)
for u in (pi-.39,pi+.39):path([c,polar(c,40,u)],.6,.35,dash)
txt(154,29,'seam arc')
path([(180,32),(197,42)],.6)
txt(171,104,'intersection circle, viewed along the axis',False,8)
save('seam',r'The thirteen unit edges of the two-square link (schematic). Filled vertices mark the six neighbors forced to be deficient at a high site. For $Y=X_6$ the thick part of the intersection circle is the tested arc $|\phi-\pi|\le 0.39$ in the transverse frame $(U,W)$.')

