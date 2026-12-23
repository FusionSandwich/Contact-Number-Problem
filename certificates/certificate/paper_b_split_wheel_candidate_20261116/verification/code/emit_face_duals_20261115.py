#!/usr/bin/env python3
"""Additive shared-budget scalar certificates; actual facial admission remains open.

All choices and witnesses use rational arithmetic and outward intervals. No sampled
checks, face monotonicity, or omission of slack-budget vertices is used. Generated
Lean checks endpoint roots, actual epsilon, every piece and the shared dual bill.
The bridge from the geometric formulas to these rational input bounds is NOT a
Lean theorem emitted by this script. See FACE_ADMISSION_STATUS_20261115.md.
"""
from fractions import Fraction as F
from math import isqrt
from pathlib import Path
import itertools,json
from pb_rows import PI,PI4,TMIN,H_PAY,GAM,LAM,L0,T_ANG,R0,area_floor,partitions,CAP_R
from pb_geometry import lens_from_cos

ROOT=Path(__file__).resolve().parents[4]
LEAN=ROOT/'lean/chain3d/Chain3D'
OUT=Path(__file__).resolve().parents[1]/'certificates'
PLO=F('3.14159265358979323846'); PHI=F('3.14159265358979323847')
CL=F('0.96275909244'); CU=F('0.96275909245'); SL=F('0.27036074034')
B=F('1.9031878')

def ceil(x,d=10**10):
    x=F(x)*d
    return F(-(-x.numerator//x.denominator),d)
def floor(x,d=10**10):
    x=F(x)*d
    return F(x.numerator//x.denominator,d)
def sqrt_floor(x,d=10**12):
    assert x>=0
    return F(isqrt(x.numerator*d*d//x.denominator),d)
def ll(x):
    x=F(x)
    return str(x.numerator) if x.denominator==1 else f'({x.numerator}/{x.denominator})'
def add(xs):return '('+'+'.join(xs)+')' if xs else '0'
def env(coeff,A):return 'rationalFaceEnvelope '+' '.join(ll(x) for x in coeff)+' '+str(A)
def ph(z):return f'holePhi paperBFaceEpsilon {z}'

g=ceil(GAM.upper(),10**12); kl=floor(LAM.lower(),10**12)
coeff={}
for m in range(4,8):
    D=-(m-2)*PI*(1-GAM)+F(m,2)*L0
    C=-(m-2)*PI*(1-GAM)+LAM*m*T_ANG
    coeff[m,'affine']=(g,ceil(D.upper(),10**12),F(0))
    coeff[m,'curve']=(g,ceil(C.upper(),10**12),kl)
    assert g>=GAM.upper() and kl<=LAM.lower()
    assert coeff[m,'affine'][1]>=D.upper() and coeff[m,'curve'][1]>=C.upper()

endpoints={}; ep_lines=[]
def endpoint(co,A):
    key=(*co,A)
    if key in endpoints:return endpoints[key]
    g,C,k=co
    r=sqrt_floor(A*(4*PLO-A)) if k else F(0)
    v=max(F(0),ceil(g*A+C-k*r))
    assert v<=12
    root=sqrt_floor(v*(4*PLO-v))
    y=F(0) if v<=F('0.2339915231') else max(F(0),ceil(2*PHI*(1-CL)+v*CU-root*SL))
    name=f'face_endpoint_{len(endpoints):03d}'
    decl=f'theorem {name} : {env(co,ll(A))} ≤ 12 ∧\n    {ph("("+env(co,ll(A))+")")} ≤ {ll(y)} := by\n'
    if y==0 and v<=F('0.2339915231'):
        decl+=f'  have H := rational_face_endpoint_upper {" ".join(ll(x) for x in (*co,A,r,v))} (by norm_num) (by norm_num) (by norm_num) (by norm_num)\n'
        decl+=f'  exact ⟨H.trans (by norm_num), le_of_eq (actual_hole_zero_below _ (H.trans (by norm_num)))⟩\n'
    else:
        decl+=f'  apply rational_face_endpoint_certificate {" ".join(ll(x) for x in (*co,A,r,v,root,y))} <;> norm_num\n'
    ep_lines.append(decl)
    rec=dict(name=name,y=y,v=v,root=root,inner_root=r,coeff=co,A=A)
    endpoints[key]=rec
    return rec

lines=[]; rows=[]; all_names=[]; combos_total=0
for d in range(7,12):
  for defect in range(1,5 if d==11 else 4):
    for shape in partitions(defect):
      n=len(shape); key=f'face_row_{d}_'+ '_'.join(map(str,shape))
      T=2*d-4-sum(m-2 for m in shape); I=max(0,d-sum(shape))
      budget=ceil((PI4-T*TMIN-I*H_PAY).upper(),10**9)
      lows=[floor(area_floor(m).lower(),10**9) for m in shape]
      caps=[budget-sum(lows)+x for x in lows]
      cuts=[F('1.6') if m==4 else F('2.810024') for m in shape]
      ps=[]
      for m,l,u,cut in zip(shape,lows,caps,cuts):
        pp=[(l,u,'affine')] if m>=6 else [(l,min(cut,u),'affine'),(max(l,cut),u,'curve')]
        ps.append([p for p in pp if p[0]<=p[1]])
      target=B*(12-d) if (d,shape)!=(7,(6,)) else F('1.924585')*5
      maxprice=F(0); case_records=[]
      for ci,combo in enumerate(itertools.product(*ps)):
        combos_total+=1
        name=key+f'_piece_{ci}';all_names.append(name)
        A=[f'A{i}' for i in range(n)]; Z=[f'z{i}' for i in range(n)]
        args=' '.join(A+Z)
        lines.append(f'theorem {name} ({args} : ℝ)\n    (hbudget : {add(A)} ≤ {ll(budget)})')
        for i,(m,(l,u,kind)) in enumerate(zip(shape,combo)):
          lines.append(f'    (hA{i} : {A[i]} ∈ Set.Icc {ll(l)} {ll(u)}) (hz{i} : 0 ≤ {Z[i]})\n    (hF{i} : {Z[i]} ≤ {env(coeff[m,kind],A[i])})')
        lines.append(f'    : ({ll(R0)} : ℝ)^2*{add([ph(z) for z in Z])} ≤ {ll(target)} := by')
        if sum(p[0] for p in combo)>budget:
          lines.append('  linarith ['+','.join(f'hA{i}.1' for i in range(n))+']\n')
          case_records.append(dict(name=name,empty=True));continue
        ends=[]
        for m,(l,u,kind) in zip(shape,combo):
          e1=endpoint(coeff[m,kind],l);e2=endpoint(coeff[m,kind],u)
          ends.append((l,u,e1,e2))
        qs=[F(0)]+[(e2['y']-e1['y'])/(u-l) for l,u,e1,e2 in ends if u>l and e2['y']>=e1['y']]
        def obj(q):return q*budget+sum(max(e1['y']-q*l,e2['y']-q*u) for l,u,e1,e2 in ends)
        q=ceil(min(qs,key=obj),10**10)
        cs=[max(e1['y']-q*l,e2['y']-q*u) for l,u,e1,e2 in ends]
        bill=q*budget+sum(cs)
        assert R0**2*bill<=target,(d,shape,combo,float(R0**2*bill),float(target))
        maxprice=max(maxprice,R0**2*bill/(12-d))
        for i,(m,(l,u,kind),(_,_,e1,e2),c) in enumerate(zip(shape,combo,ends,cs)):
          args0=' '.join(ll(x) for x in (*coeff[m,kind],l,u))+f' A{i} z{i} '+ll(q)+' '+ll(c)
          lines.append(f'  have H{i} := numerical_face_piece_admission {args0}\n    (by norm_num) (by norm_num) (by have H := Real.pi_gt_d20; linarith)\n    hA{i} hz{i} hF{i} {e1["name"]}.1 {e2["name"]}.1\n    ({e1["name"]}.2.trans (by norm_num)) ({e2["name"]}.2.trans (by norm_num))')
        lines.append(f'  have hsum : {add([ph(z) for z in Z])} ≤ {ll(bill)} := by linarith\n  calc\n    _ ≤ ({ll(R0)} : ℝ)^2*{ll(bill)} := mul_le_mul_of_nonneg_left hsum (by norm_num)\n    _ ≤ _ := by norm_num\n')
        case_records.append(dict(name=name,empty=False,q=q,intercepts=cs,bill=bill,pieces=combo))
      # Complete row admission: cover every real area in the rational pieces,
      # derive each individual cap from the same budget and all other floors.
      all_names.append(key)
      A=[f'A{i}' for i in range(n)]; Z=[f'z{i}' for i in range(n)]
      args=' '.join(A+Z)
      lines.append(f'theorem {key} ({args} : ℝ)\n    (hbudget : {add(A)} ≤ {ll(budget)})')
      for i,m in enumerate(shape):
        E=env(coeff[m,'affine'],A[i])
        if m<=5:E=f'min ({E}) ({env(coeff[m,"curve"],A[i])})'
        lines.append(f'    (hA{i} : {ll(lows[i])} ≤ A{i}) (hz{i} : 0 ≤ z{i})\n    (hF{i} : z{i} ≤ {E})')
      lines.append(f'    : ({ll(R0)} : ℝ)^2*{add([ph(z) for z in Z])} ≤ {ll(target)} := by')
      for i in range(n):
        lines.append(f'  have hI{i} : A{i} ∈ Set.Icc {ll(lows[i])} {ll(caps[i])} := ⟨hA{i}, by linarith⟩')
      def split(i,choices,indent):
        if i==n:
          ci=list(itertools.product(*[range(len(p)) for p in ps])).index(tuple(choices))
          args0=' '.join(A+Z)+' hbudget'
          for j,m in enumerate(shape):
            hp=f'hP{j}' if m<=5 else f'hI{j}'
            hF=f'(hF{j}.trans (min_le_{"left" if choices[j]==0 else "right"} _ _))' if m<=5 else f'hF{j}'
            args0+=f' {hp} hz{j} {hF}'
          lines.append(indent+f'exact {key}_piece_{ci} '+args0)
          return
        if shape[i]>=6:
          split(i+1,choices+[0],indent);return
        lines.append(indent+f'rcases rational_face_piece_coverage {ll(lows[i])} {ll(caps[i])} {ll(cuts[i])} A{i} hI{i} with hP{i} | hP{i}')
        for b in range(2):
          lines.append(indent+'·')
          lines.append(indent+'  '+f'norm_num at hP{i}')
          split(i+1,choices+[b],indent+'  ')
      split(0,[],'  ')
      lines.append('')
      rows.append(dict(degree=d,shape=shape,budget=budget,floors=lows,caps=caps,pieces=ps,cases=case_records,price_upper=maxprice,target=target,status='marked hexagon requires stronger wheel geometry' if shape==(6,) and d==7 else 'rational scalar envelopes certified'))

global_records=[]
for d in range(7,13):
    if d==12:
        name='marked_hexagon_contact_row'
        G=PI4-7*CAP_R+11*L0+lens_from_cos(F(11,27))
        target=5*B+F('0.0443915125')
    else:
        name=f'global_contact_row_{d}'
        e=3*d-(11 if d==11 else 10)
        G=PI4-d*CAP_R+e*L0
        target=B*(12-d)
    v=ceil(G.upper(),10**9)
    E=endpoint((F(0),v,F(0)),F(0))
    assert R0**2*E['y']<=target,(name,float(R0**2*E['y']),float(target))
    all_names.append(name)
    lines.append(f'theorem {name} (z : ℝ) (hG : z ≤ {ll(v)}) :\n    ({ll(R0)} : ℝ)^2*holePhi paperBFaceEpsilon z ≤ {ll(target)} := by\n  have He : holePhi paperBFaceEpsilon {ll(v)} ≤ {ll(E["y"])} := by\n    simpa [rationalFaceEnvelope] using {E["name"]}.2\n  have H := (actual_hole_le_at_upper z {ll(v)} hG (by norm_num) (by norm_num)).trans He\n  calc\n    _ ≤ ({ll(R0)} : ℝ)^2*{ll(E["y"])} := mul_le_mul_of_nonneg_left H (by norm_num)\n    _ ≤ _ := by norm_num\n')
    global_records.append(dict(name=name,free_area_cap=v,physical_area_upper=R0**2*E['y'],target=target))
header='import Chain3D.PaperBFaceNumerics\n\n/-! Generated scalar certificates, NOT actual graph admission. See generator and status. -/\nnamespace Erdos1084.Chain3D.PaperB\nopen Set\n\n'
LEAN.mkdir(parents=True,exist_ok=True);OUT.mkdir(parents=True,exist_ok=True)
(LEAN/'PaperBFaceEndpoints.lean').write_text(header+'\n'.join(ep_lines)+'\nend Erdos1084.Chain3D.PaperB\n')
(LEAN/'PaperBFaceRows.lean').write_text(header.replace('PaperBFaceNumerics','PaperBFaceEndpoints')+'\n'.join(lines)+'\nend Erdos1084.Chain3D.PaperB\n')
receipt=dict(scope='Scalar envelope certificates. No actual face or corner admission theorem is claimed.',base='a97a13ee39ba18879df1cbdbed12947f14218669',global_and_wheel_rows=global_records,endpoint_count=len(endpoints),piece_product_count=combos_total,row_count=len(rows),coefficients={str(k):v for k,v in coeff.items()},rows=rows)
(OUT/'face_duals_20261115.json').write_text(json.dumps(receipt,indent=2,default=str)+'\n')
print(json.dumps(dict(rows=len(rows),piece_products=combos_total,endpoints=len(endpoints),largest_unmarked=max(float(r['price_upper']) for r in rows if r['status']=='rational scalar envelopes certified')),indent=2))
