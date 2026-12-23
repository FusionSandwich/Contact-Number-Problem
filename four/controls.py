"""Independent rational checks for joins, rounding and adjacent threshold signs."""
from analytical import Q, A, S, star, rows, require, floor_root, finite, polynomials
from pathlib import Path
import re

D = 10**85
def root(x,k,high):
    require(x>0,x,k)
    a = floor_root(x*D**k,k)
    return Q(a+int(high),D)

def atan(x):
    s = sum(Q((-1)**i,(2*i+1)*x**(2*i+1)) for i in range(80))
    return s,s+Q(1,161*x**161)

p,q = atan(5)
u,v = atan(239)
pi = [16*p-4*v,16*q-4*u]
K = [root(144*pi[i],3,i) for i in range(2)]
def limit(a,b):
    return [root(9*pi[i]*a*a/2,3,i)/b for i in range(2)]
C = limit(A,star)
old = limit(Q("5.5087"),Q("1.775")-4*Q("1.775")**2/S-Q(".035"))
beta = Q("1.23405740")
require(Q("5.32155824020")<C[0]<C[1]<Q("5.32155824022"),"C")
require(Q("6.220645142")<K[0]/beta<K[1]/beta<Q("6.220645143"),"K/beta")

def gap(N, j, coeff, high, integer=None, optimize=True):
    # Selected positive-L, positive-J row. Bound gains and costs separately.
    _,L,B,J = next(z for z in rows(Q(".164")) if z[0]==(j,0,0,1,j==8))
    require(min(L,B,J)>0,j)
    h = Q(".3491")
    i = int(high)
    t = [1/root(Q(N),9,1-z) for z in range(2)]
    c = coeff if integer is None else [integer*x**6 for x in t]
    d = [root((c if optimize else coeff)[z]*J/(2*h),3,z) for z in range(2)]
    volume = A+c[i]*L*t[i]**3
    cost = h*d[1-i]**2+c[1-i]*J/d[i]
    return root(9*pi[i]*volume**2/2,3,i)-c[1-i]*B-cost*t[1-i]**2

def analytical_thresholds():
    for b,j,N,k,starts in [
        (old,8,109844489,1215893,[109843827,109843962,109844097,109844233,109844368]),
        ("5.30125",8,109856001,1215980,[109855606,109855741,109855876]),
        ("5.31",9,2835870953,10638622,[2835869789,2835870188,2835870588]),
        ("5.32",9,74492271230484,9418587487,[74492271222634]),
        ("5.321",9,9204571265793266,233701931610,[9204571265743019])]:
        c = b if b is old else [Q(b)]*2
        require(gap(N-1,j,c,True)<0<gap(N,j,c,False),N)
        require(gap(starts[0]-1,j,c,True,k)<0,starts[0])
        for ix,(left,end) in enumerate(zip(starts,starts[1:]+[N])):
            require((k+ix)**3<=c[0]**3*(left-int(ix==0))**2 and
                    c[1]**3*(end-1)**2<(k+ix+1)**3,left)
            require(gap(left,j,c,False,k+ix,False)>0,left)
    print("PASS five analytical selected-row sign changes and 13 integer blocks")

starts = [[2,6240],[45,6230],[57,6225],[64,6223],[69,6220],[75,6224],[98,6222],[104,6219],[111,6214],[122,6209],[133,6207],[141,6201],[167,6195],[216,6185],[343,6180],[512,6165],[1000,6153],[1728,6144],[2744,6139],[4096,6137],[5832,6136],[13824,6138],[21952,6141],[32768,6145],[64000,6153],[166375,6163],[1000000,6167],[3375000,6172],[15625000,6179],[64000000,6186],[274625000,6192],[1000000000,6196],[8000000000,6202],[125000000000,6207]]
def base(n):
    require(n>=2,n)
    return next(b for a,b in reversed(starts) if a<=n)

def needed(n,b):
    return 1+floor_root(b**3*n*n,3)

def polygon():
    folder = Path(__file__).resolve().parent
    source = (folder/"PaperBTransfers.lean").read_text(encoding="utf8")
    encoded = re.findall(r"if n < (\d+) then (\d+) else",source.split("def polygonBase")[1].split("theorem")[0])
    require([(int(a),int(b)) for a,b in encoded]==[(s[0],p[1]) for p,s in zip(starts,starts[1:])],"Lean table")
    require(source.split("def polygonBase")[1].split("theorem")[0].rstrip().endswith("else\n  6207"),"final row")
    require(min(b for _,b in starts)==6136 and len(starts)==34,"minimum")
    require(needed(1,Q("6.136"))==7 and needed(2,Q("6.24"))==10,"small")
    require(needed(27,Q(6))==55,"exact cube")
    require(needed(74,Q("6.220"))==needed(74,Q("6.224"))==110,"boost")
    fixed = Q("6.220645142")
    require(all(needed(n,Q(base(n),1000))>=needed(n,fixed) for n in range(2,115)),"prefix")
    require((needed(115,Q(base(115),1000)),needed(115,fixed))==(147,148),"115")
    text = (folder/"verifier"/"linked5.txt").read_text(encoding="utf8")
    trial = re.search(r"^Same panel trial 6137 (-?\d+) ",text,re.M)
    require(trial and int(trial[1])<0,"negative panel control")
    panels = re.findall(r"^(\d+) (\d+) (\d+) (\d+) (\d+) (\d+) ",text,re.M)
    last=74
    for entry in panels:
        l,r,a,b,c,margin = map(int,entry)
        require(last+1==a==(l**3+10**9-1)//10**9 and b==(r**3-1)//10**9,entry)
        require(margin>0 and all(c==base(n) for n in [a,b]+[x for x,_ in starts if a<x<b]),entry)
        last=b
    require(last==10**12-1 and len(panels)==32,last)
    def above(n,b,i):
        M = Q(".285" if n<13**9 else ".268")
        d = Q("1.89")
        return K[i]-b*beta-(pi[1-i]*d*d/9+b*16*Q(100,63)*M/(9*d))/root(Q(n*n),9,i)
    tests = re.findall(r"first N on tail (\d+) (\d+)",text)
    require(len(tests)==14,"tail count")
    for raw,n in tests:
        b,n=Q(int(raw),10**9),int(n)
        require(n>=7**9 and above(n,b,0)>0 and (n==7**9 or above(n-1,b,1)<0),raw,n)
    require(above(125000000000,Q("6.210"),0)>0,"last band")
    for n in [7**9,13**9,10**12]:
        require(above(n,Q(6),0)>above(n-1,Q(6),1),n)
    print("PASS 34 bands, 32 panels, 14 tail cutoffs, joins and strict rounding")

if __name__=="__main__":
    finite()
    polynomials()
    analytical_thresholds()
    polygon()
