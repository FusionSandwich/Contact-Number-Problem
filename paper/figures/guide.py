"""Two explanatory diagrams for the contact deficit paper. Run with PyMuPDF."""
import fitz
from pathlib import Path
from math import *
dest=Path(__file__).resolve().parents[1]/'source'
dest.mkdir(exist_ok=True)
def panel(height):
    global doc,p
    doc=fitz.open()
    p=doc.new_page(width=364,height=height)
    for name,font in [('roman','helv'),('italic','heit')]:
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
def savepage(k):
 doc.subset_fonts()
 doc.save(dest/(k+'.pdf'),garbage=4,deflate=True,no_new_id=True)
def label(x,y,t,size=9,font='R'):
 fonts=dict(R='tiro',B='tibo',I='tiit')
 if font not in [z[4] for z in p.get_fonts()]:p.insert_font(fontname=font,fontbuffer=fitz.Font(fonts[font]).buffer)
 w=fitz.Font(fonts[font]).text_length(t,fontsize=size)
 p.insert_text((x-w/2,y),t,fontname=font,fontsize=size)
panel(140)
p.draw_rect((4,1,360,31),width=0,color=None,fill=(.92,))
label(182,13,'Shared geometry    ·    Section 2',10,'B')
label(182,25,'Ordered chords, averaging, cubic moments, moving caps and spherical polygons')
path([(90,38),(90,36),(274,36),(274,38)],.8)
path([(182,31),(182,36)])
for x,heading,refs,a,b,c,d in [
 (90,'Analytical','Sections 3–12   ·   Supplements A, C, D','Strict pole bound and six-contact winding','Elementary estimates and integer floors','Uniform  5.261','Limit inferior at least  5.321558…'),
 (274,'Computer-assisted','Sections 13–16   ·   Supplements B, E, F','Hales and Flyspeck inputs, two-square seam','Five interval programs and finite panels','Uniform  6.136','Limit inferior at least  6.220645…')]:
 arrow((x,38),(x,49));label(x,60,heading,10.2,'B');label(x,72,refs,8.9,'I')
 label(x,86,a,8.7);label(x,97,b,8.7);arrow((x,100),(x,111))
 label(x,122,c,9.5,'B');label(x,134,d,9)
path([(182,52),(182,135)],.45,.55)
savepage('routes')
panel(137)
r=16/9;s=1.08;t=1.25
a=acos(1/r);b=acos(1/t)
def pt(o,R,v):return o[0]+R*cos(v),o[1]-R*sin(v)
o=(32,116);h=53
label(83,10,'Radial section',10,'B')
path([(85,116)]+arc(o,r*h,0,a),0,.88,None,.9) # cap segment
path([(17,116),(140,116)],.5)
for R,ang,tag,off in [(s,1.58,'s',(-14,4)),(t,1.47,"t'",(-4,-4)),(r,1.35,'r',(3,-3))]:
 path(arc(o,R*h,0,1.72),.75,.17)
 x,y=pt(o,h*R,ang);label(x+off[0],y+off[1],tag,10,'I')
path([(85,21),(85,123)],.9)
for R,ang,d in [(r,a,None),(t,b,dash)]:
 z=pt(o,h*R,ang);path([o,z],.85,.1,d);disk(z,1.65)
label(28,127,'O',9,'I');label(85,133,'1',9)
label(117,29,'contact plane',8.7)
label(93,53,'A',9,'I');label(93,79,'B',9,'I')
label(108,104,'cut',9,'I')
path([(167,18),(167,129)],.45,.58)
label(265,10,'Directions on the unit sphere',10,'B')
o=(213,116);R=89
for angle,ds in [(b,dash),(a,None)]:path([o,pt(o,R,angle)],.65,.2,ds)
path([o,(311,116)],.6)
path(arc(o,R,0,b),.9,.5)
path(arc(o,R,b,a),4,.56)
path(arc(o,R,a,1.91),3.5,0)
label(224,22,'exposed at r',9,'I')
path([(277,51),(300,37),(310,37)],.6)
label(329,40,'gained',9);label(329,50,"at t'",9)
label(323,98,'still cut',9,'I')
label(265,36,'A',9,'I');label(293,66,'B',9,'I')
label(260,131,'contact direction',9)
savepage('shell')


