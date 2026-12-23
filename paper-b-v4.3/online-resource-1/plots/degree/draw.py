"""Draw a grayscale diagnostic from exact endpoint data. Requires PyMuPDF."""
from pathlib import Path
import fitz, csv, math
from fractions import Fraction as F
here=Path(__file__).resolve().parent
doc=fitz.open()
p=doc.new_page(width=362,height=199)
fonts={}
for name,face in [('rm','tiro'),('bf','tibo'),('it','tiit')]:
    fonts[name]=fitz.Font(face)
    p.insert_font(fontname=name,fontbuffer=fonts[name].buffer)
def text(x,y,s,face='rm',size=9,alignment=.5):
    p.insert_text((x-fonts[face].text_length(s,fontsize=size)*alignment,y),s,fontsize=size,fontname=face)
def line(x,y,X,Y,w=.45,c=.2):
    p.draw_line((x,y),(X,Y),width=w,color=(c,))
def mark(x,y,a):
    if a:p.draw_circle((x,y),2.15,width=.45,color=(0,),fill=(0,))
    else:p.draw_rect((x-2.1,y-2.1,x+2.1,y+2.1),width=.9,color=(0,),fill=(1,))
def A(v):return 25+v*10
def Z(v):return 159+v*190
def S(v):return 236 if v==0 else 253+(math.log10(v)+7)*16
def row(j):return 42+(j-5)*19
text(9,11,'j','it',10)
text(71,11,'Angular area (sr)','bf',9.5)
text(186,11,'Signed transfer','bf',9.5)
text(292,11,'Gap below target','bf',9.5)
for j in range(5,12):
    y=row(j)
    text(9,y+3,str(j),'bf' if j in (8,9) else 'rm')
    if j<11:line(2,y+9.5,356,y+9.5,.3,.79)
for v in (0,2,4,6,8):
    x=A(v);text(x,25,str(v));line(x,30,x,166,.32,.7)
for v in (0,.1,.2,.3):
    x=Z(v);text(x,25,str(v));line(x,30,x,166,.55 if v==0 else .32,.42 if v==0 else .7)
text(S(0),25,'0')
line(S(0),30,S(0),166,.6,.4)
for v in (-7,-5,-3,-1):
    x=S(10**v)
    text(x-3,25,'10')
    text(x+2,21,str(v),'rm',7,0)
    line(x,30,x,166,.32,.7)
for x in [133,226]:line(x,3,x,167,.45,.45)
R=math.acos(1/3)/2
g=math.cos(R)
T=2*math.pi
for j in range(5,12):
    start=2*T-j*T*(1-g)+(3*j-6)*(T/3-4*g*R)
    x=A(start)
    line(x,row(j)-6,x,row(j)+6,.95,0)
with (here/'degree.csv').open() as f:
    rr=list(csv.reader(f))[1:]
assert len(rr)==13
for r in rr:
    route,j=r[0],int(r[1])
    analytical=route=='A'
    y=row(j)+(-3.3 if analytical else 3.3)
    area,z,b,c=map(F,r[7:])
    assert c>=b and (b==c)==(analytical and j==9)
    x=A(area)
    mark(x,y,analytical)
    x=Z(z);line(Z(0),y,x,y,1)
    mark(x,y,analytical)
    x=S(c-b);mark(x,y,analytical)
    if not analytical and j in (8,9):
        text(x+7,y+3,'0.000000'+('38' if j==8 else '12'),'rm',8.6,0)
    if analytical and j==9:text(x+6,y+2,'equal','it',8.2,0)
mark(11,181,True);text(18,184,'Analytical','rm',9,0)
mark(72,181,False);text(79,184,'Assisted (D)','rm',9,0)
line(144,176,144,186,1,0);text(150,184,'Initial ceiling','rm',9,0)
text(235,184,'Positive gaps on a log scale','it',9,0)
doc.subset_fonts()
doc.save(here/'degree.pdf',garbage=4,no_new_id=True,deflate=True)
