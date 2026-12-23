import PaperBCompletion.ActualDartSidesLocalStar

/-! Actual gnomonic chart at an original unit contact ray, with an explicit
uniform small disk and no supplied local embedding or cap-membership premise. -/
namespace Erdos1084.PaperBCompletion
open Set Erdos1084.Chain3D Erdos1084.Chain3D.PaperB
open scoped RealInnerProductSpace
noncomputable section

def dartGnomonic (u p : Pt) : Pt := ⟪u,p⟫⁻¹ • p-u
abbrev DartTangentDisk (u : Pt) := {q:Pt // ⟪u,q⟫=0 ∧ ‖q‖<(1/2:ℝ)}

theorem dartTangentDisk_norm_pos (u : Pt) (hu : ‖u‖=1) (q : DartTangentDisk u) : 0<‖u+(q:Pt)‖ := by
  apply norm_pos_iff.mpr
  intro he
  have H := congrArg (fun p:Pt=>⟪u,p⟫) he
  rw [inner_add_right,q.property.1,real_inner_self_eq_norm_sq,hu] at H
  norm_num at H

def dartGnomonicInverse (u : Pt) (hu : ‖u‖=1) (q : DartTangentDisk u) : UnitDirections :=
  ⟨rayPoint (u+(q:Pt)),by
    simpa only [Metric.mem_sphere,dist_zero_right] using
      rayPoint_norm_one _ (dartTangentDisk_norm_pos u hu q)⟩

theorem dartGnomonicInverse_continuous (u : Pt) (hu : ‖u‖=1) :
    Continuous (dartGnomonicInverse u hu) := by
  apply Continuous.subtype_mk
  have H : Continuous (fun q:DartTangentDisk u=>u+(q:Pt)) := continuous_const.add continuous_subtype_val
  exact (H.norm.inv₀ (fun q=>(dartTangentDisk_norm_pos u hu q).ne')).smul H

theorem dartGnomonicInverse_near (u : Pt) (hu : ‖u‖=1) (q : DartTangentDisk u) :
    (3/4:ℝ)<⟪u,(dartGnomonicInverse u hu q:Pt)⟫ := by
  have hn := dartTangentDisk_norm_pos u hu q
  have hs : ‖u+(q:Pt)‖^2=1+‖(q:Pt)‖^2 := by
    rw [norm_add_sq_real,hu,q.property.1]
    ring
  have hb : ‖u+(q:Pt)‖<(4/3:ℝ) := by
    have hq := q.property.2
    nlinarith [norm_nonneg (q:Pt)]
  change (3/4:ℝ)<⟪u,rayPoint (u+(q:Pt))⟫
  rw [rayPoint_inner,inner_add_right,q.property.1,real_inner_self_eq_norm_sq,hu]
  apply (lt_div_iff₀ hn).mpr
  norm_num
  linarith

theorem dartGnomonic_rayPoint (u p : Pt) (hn : 0<‖p‖) (hd : ⟪u,p⟫≠0) :
    dartGnomonic u (rayPoint p)=⟪u,p⟫⁻¹ • p-u := by
  rw [dartGnomonic,rayPoint_inner,rayPoint,smul_smul]
  congr 2
  generalize ⟪u,p⟫=c at hd ⊢
  field_simp [hn.ne',hd] <;> ring

theorem dartGnomonic_inverse (u : Pt) (hu : ‖u‖=1) (q : DartTangentDisk u) :
    dartGnomonic u (dartGnomonicInverse u hu q:Pt)=(q:Pt) := by
  have hd : ⟪u,u+(q:Pt)⟫=(1:ℝ) := by
    rw [inner_add_right,q.property.1,real_inner_self_eq_norm_sq,hu];norm_num
  change dartGnomonic u (rayPoint (u+(q:Pt)))=(q:Pt)
  rw [dartGnomonic_rayPoint u _ (dartTangentDisk_norm_pos u hu q) (by rw [hd];norm_num),hd]
  simp only [inv_one,one_smul,add_sub_cancel_left]

/-- Actual incident arcs become nonnegative straight tangent rays. -/
theorem dartGnomonic_minorArc (u v p : Pt) (hu : ‖u‖=1) (hv : ‖v‖=1)
    (hc : (1/3:ℝ)≤⟪u,v⟫) (hp : p∈minorArc u v) :
    ∃k : ℝ,0≤k ∧ dartGnomonic u p=k • shortTangent u v := by
  obtain ⟨a,b,ha,hb,hab,rfl⟩ := hp
  have hdot : 0<a+b*⟪u,v⟫ := by nlinarith
  have hn : 0<‖a • u+b • v‖ := by
    have H := short_arc_norm_lower u v hu hv hc a b ha hb hab
    linarith
  have hd : ⟪u,a • u+b • v⟫=a+b*⟪u,v⟫ := by
    rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hu]
    ring
  refine ⟨b/(a+b*⟪u,v⟫),div_nonneg hb hdot.le,?_⟩
  rw [dartGnomonic_rayPoint u _ hn (by rw [hd];exact hdot.ne'),hd]
  have h1 : (a+b*⟪u,v⟫)⁻¹*a=1-(b/(a+b*⟪u,v⟫))*⟪u,v⟫ := by
    generalize ⟪u,v⟫=c at hdot ⊢
    field_simp [hdot.ne']
    ring
  have h2 : (a+b*⟪u,v⟫)⁻¹*b=b/(a+b*⟪u,v⟫) := by ring
  rw [smul_add,smul_smul,smul_smul,h1,h2,shortTangent,smul_sub,smul_smul,sub_smul,one_smul]
  abel

/-- Every small tangent-ray point is on the original finite edge, rather than
merely on its extended supporting great circle. -/
theorem dartGnomonicInverse_on_minorArc (u v : Pt) (hu : ‖u‖=1) (hv : ‖v‖=1)
    (hc0 : (1/3:ℝ)≤⟪u,v⟫) (hc1 : ⟪u,v⟫≤(1/2:ℝ))
    (q : DartTangentDisk u) (k : ℝ) (hk : 0≤k) (hq : (q:Pt)=k • shortTangent u v) :
    (dartGnomonicInverse u hu q:Pt)∈minorArc u v := by
  have ht := shortTangent_norm_lower u v hu hv hc0 hc1
  have hnorm : ‖(q:Pt)‖=k*‖shortTangent u v‖ := by rw [hq,norm_smul,Real.norm_eq_abs,abs_of_nonneg hk]
  have hk1 : k<1 := by
    have hb := q.property.2
    nlinarith
  have ha : 0≤1-k*⟪u,v⟫ := by nlinarith
  have hs : 0<(1-k*⟪u,v⟫)+k := by nlinarith
  refine ⟨1-k*⟪u,v⟫,k,ha,hk,hs,?_⟩
  change rayPoint (u+(q:Pt))=rayPoint ((1-k*⟪u,v⟫) • u+k • v)
  rw [hq,shortTangent,smul_sub,smul_smul,sub_smul,one_smul]
  abel

#print axioms dartGnomonicInverse_near
#print axioms dartGnomonic_inverse
#print axioms dartGnomonic_minorArc
#print axioms dartGnomonicInverse_on_minorArc
end
end Erdos1084.PaperBCompletion
