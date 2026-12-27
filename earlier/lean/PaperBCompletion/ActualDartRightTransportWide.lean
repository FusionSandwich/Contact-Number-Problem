import PaperBCompletion.ActualDartSidesCyclic

/-! Additive radius4/5 chart and exact actual original-edge slits. Earlier
qualified half-radius modules remain unchanged. Generic scaling/arc algebra
is reused from the original gnomonic module, not assumed anew. -/
namespace Erdos1084.PaperBCompletion
open Set Erdos1084.Chain3D Erdos1084.Chain3D.PaperB
open scoped RealInnerProductSpace
noncomputable section

abbrev RightWideTangentDisk (u : Pt) := {q:Pt // ⟪u,q⟫=0 ∧ ‖q‖<(4/5:ℝ)}

theorem rightWideTangentDisk_norm_pos (u : Pt) (hu : ‖u‖=1) (q : RightWideTangentDisk u) : 0<‖u+(q:Pt)‖ := by
  apply norm_pos_iff.mpr
  intro he
  have H := congrArg (fun p:Pt=>⟪u,p⟫) he
  rw [inner_add_right,q.property.1,real_inner_self_eq_norm_sq,hu] at H
  norm_num at H

def rightWideGnomonicInverse (u : Pt) (hu : ‖u‖=1) (q : RightWideTangentDisk u) : UnitDirections :=
  ⟨rayPoint (u+(q:Pt)),by
    simpa only [Metric.mem_sphere,dist_zero_right] using
      rayPoint_norm_one _ (rightWideTangentDisk_norm_pos u hu q)⟩

theorem rightWideGnomonicInverse_continuous (u : Pt) (hu : ‖u‖=1) :
    Continuous (rightWideGnomonicInverse u hu) := by
  apply Continuous.subtype_mk
  have H : Continuous (fun q:RightWideTangentDisk u=>u+(q:Pt)) := continuous_const.add continuous_subtype_val
  exact (H.norm.inv₀ (fun q=>(rightWideTangentDisk_norm_pos u hu q).ne')).smul H

theorem rightWideGnomonicInverse_near (u : Pt) (hu : ‖u‖=1) (q : RightWideTangentDisk u) :
    (3/4:ℝ)<⟪u,(rightWideGnomonicInverse u hu q:Pt)⟫ := by
  have hn := rightWideTangentDisk_norm_pos u hu q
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

theorem rightWideGnomonic_inverse (u : Pt) (hu : ‖u‖=1) (q : RightWideTangentDisk u) :
    dartGnomonic u (rightWideGnomonicInverse u hu q:Pt)=(q:Pt) := by
  have hd : ⟪u,u+(q:Pt)⟫=(1:ℝ) := by
    rw [inner_add_right,q.property.1,real_inner_self_eq_norm_sq,hu];norm_num
  change dartGnomonic u (rayPoint (u+(q:Pt)))=(q:Pt)
  rw [dartGnomonic_rayPoint u _ (rightWideTangentDisk_norm_pos u hu q) (by rw [hd];norm_num),hd]
  simp only [inv_one,one_smul,add_sub_cancel_left]

/-- Every small tangent-ray point is on the original finite edge, rather than
merely on its extended supporting great circle. -/
theorem rightWideGnomonicInverse_on_minorArc (u v : Pt) (hu : ‖u‖=1) (hv : ‖v‖=1)
    (hc0 : (1/3:ℝ)≤⟪u,v⟫) (hc1 : ⟪u,v⟫≤(1/2:ℝ))
    (q : RightWideTangentDisk u) (k : ℝ) (hk : 0≤k) (hq : (q:Pt)=k • shortTangent u v) :
    (rightWideGnomonicInverse u hu q:Pt)∈minorArc u v := by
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

theorem actualRightWide_gnomonic_trace_iff {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (u : ContactStarVertex X o) (q : RightWideTangentDisk (contactStarRay u)) :
    rightWideGnomonicInverse (contactStarRay u) (contactStarRay_norm u) q∈actualSphericalTrace X o ↔
      (q:Pt)=0 ∨ ∃v : ContactStarVertex X o,(contactShortGraph X o).Adj u v ∧
        ∃k : ℝ,0≤k ∧ (q:Pt)=k • shortTangent (contactStarRay u) (contactStarRay v) := by
  rw [actualDart_local_trace_iff hX u _
    (rightWideGnomonicInverse_near (contactStarRay u) (contactStarRay_norm u) q)]
  have hchart := rightWideGnomonic_inverse (contactStarRay u) (contactStarRay_norm u) q
  have hu : dartGnomonic (contactStarRay u) (contactStarRay u)=0 := by
    simp only [dartGnomonic,real_inner_self_eq_norm_sq,contactStarRay_norm,one_pow,inv_one,one_smul,sub_self]
  constructor
  · rintro (hp|⟨v,huv,hp⟩)
    · left
      rw [hp,hu] at hchart
      exact hchart.symm
    · right
      obtain ⟨k,hk,he⟩ := dartGnomonic_minorArc _ _ _ (contactStarRay_norm u)
        (contactStarRay_norm v) huv.2.le hp
      exact ⟨v,huv,k,hk,hchart.symm.trans he⟩
  · rintro (hq|⟨v,huv,k,hk,hq⟩)
    · left
      change rayPoint (contactStarRay u+(q:Pt))=contactStarRay u
      simp only [hq,add_zero,rayPoint,contactStarRay_norm,inv_one,one_smul]
    · exact Or.inr ⟨v,huv,rightWideGnomonicInverse_on_minorArc _ _
        (contactStarRay_norm u) (contactStarRay_norm v) huv.2.le
        (contactStarRay_inner_le_half hX _ _ huv.1) q k hk hq⟩

theorem actualRightWide_gnomonic_complement_iff {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (u : ContactStarVertex X o) (q : RightWideTangentDisk (contactStarRay u)) :
    rightWideGnomonicInverse (contactStarRay u) (contactStarRay_norm u) q∈actualComplement X o ↔
      (q:Pt)≠0 ∧ ∀v : ContactStarVertex X o,(contactShortGraph X o).Adj u v→
        ∀k : ℝ,0≤k→(q:Pt)≠k • shortTangent (contactStarRay u) (contactStarRay v) := by
  change ¬(_∈actualSphericalTrace X o)↔_
  rw [actualRightWide_gnomonic_trace_iff hX u q]
  push_neg
  rfl

#print axioms rightWideGnomonicInverse_near
#print axioms rightWideGnomonic_inverse
#print axioms actualRightWide_gnomonic_trace_iff
#print axioms actualRightWide_gnomonic_complement_iff
end
end Erdos1084.PaperBCompletion
