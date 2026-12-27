import PaperBCompletion.ActualLensHalfMeasure
import PaperBCompletion.ActualComplementaryFiniteChambers

/-! Actual strict supporting-plane lens halves are normalized images of
constructed convex norm cones, hence preconnected without an admission. -/
namespace Erdos1084.PaperBCompletion
open Set MeasureTheory Erdos1084.Chain3D Erdos1084.Chain3D.PaperB
open scoped RealInnerProductSpace
noncomputable section

def actualRLensStrictPos (u v n : Pt) : Set UnitDirections :=
  unitLens u v (Real.sqrt (2/3))∩{p|0<⟪(p:Pt),n⟫}

def actualRLensStrictNeg (u v n : Pt) : Set UnitDirections :=
  unitLens u v (Real.sqrt (2/3))∩{p|⟪(p:Pt),n⟫<0}

def lensStrictCone (u v n : Pt) : Set Pt :=
  {p | Real.sqrt (2/3)*‖p‖≤⟪p,u⟫ ∧ Real.sqrt (2/3)*‖p‖≤⟪p,v⟫ ∧ 0<⟪p,n⟫}

theorem lensStrictCone_convex (u v n : Pt) : Convex ℝ (lensStrictCone u v n) := by
  intro x hx y hy a b ha hb hab
  have hnorm : ‖a • x+b • y‖≤a*‖x‖+b*‖y‖ := by
    simpa only [norm_smul,Real.norm_eq_abs,abs_of_nonneg ha,abs_of_nonneg hb] using
      norm_add_le (a • x) (b • y)
  have hbound (w : Pt) (hxu : Real.sqrt (2/3)*‖x‖≤⟪x,w⟫)
      (hyu : Real.sqrt (2/3)*‖y‖≤⟪y,w⟫) :
      Real.sqrt (2/3)*‖a • x+b • y‖≤⟪a • x+b • y,w⟫ := by
    calc
      _≤Real.sqrt (2/3)*(a*‖x‖+b*‖y‖) :=
        mul_le_mul_of_nonneg_left hnorm (Real.sqrt_nonneg _)
      _=a*(Real.sqrt (2/3)*‖x‖)+b*(Real.sqrt (2/3)*‖y‖) := by ring
      _≤a*⟪x,w⟫+b*⟪y,w⟫ := add_le_add
        (mul_le_mul_of_nonneg_left hxu ha) (mul_le_mul_of_nonneg_left hyu hb)
      _=⟪a • x+b • y,w⟫ := by rw [inner_add_left,real_inner_smul_left,real_inner_smul_left]
  refine ⟨hbound u hx.1 hy.1,hbound v hx.2.1 hy.2.1,?_⟩
  rw [inner_add_left,real_inner_smul_left,real_inner_smul_left]
  rcases ha.eq_or_lt with rfl|ha
  · have hb1 : b=1 := by linarith
    simpa only [zero_mul,zero_add,hb1,one_mul] using hy.2.2
  · exact add_pos_of_pos_of_nonneg (mul_pos ha hx.2.2) (mul_nonneg hb hy.2.2.le)

theorem lensStrictCone_norm_pos (u v n : Pt) (q : lensStrictCone u v n) : 0<‖(q:Pt)‖ := by
  apply norm_pos_iff.mpr
  intro hz
  have H := q.property.2.2
  rw [hz,inner_zero_left] at H
  exact lt_irrefl _ H

def lensStrictProjection (u v n : Pt) (q : lensStrictCone u v n) : UnitDirections :=
  ⟨rayPoint (q:Pt),by
    simpa only [Metric.mem_sphere,dist_zero_right] using
      (rayPoint_norm_one _ (lensStrictCone_norm_pos u v n q))⟩

theorem lensStrictProjection_continuous (u v n : Pt) : Continuous (lensStrictProjection u v n) := by
  apply Continuous.subtype_mk
  exact (continuous_subtype_val.norm.inv₀ (fun q=>(lensStrictCone_norm_pos u v n q).ne')).smul
    continuous_subtype_val

theorem lensStrictProjection_range (u v n : Pt) :
    Set.range (lensStrictProjection u v n)=actualRLensStrictPos u v n := by
  ext p
  constructor
  · rintro ⟨q,rfl⟩
    have hN := lensStrictCone_norm_pos u v n q
    have hcap (w : Pt) (h : Real.sqrt (2/3)*‖(q:Pt)‖≤⟪(q:Pt),w⟫) :
        Real.sqrt (2/3)≤⟪rayPoint (q:Pt),w⟫ := by
      have H := (le_div_iff₀ hN).mpr h
      simpa only [rayPoint,real_inner_smul_left,div_eq_mul_inv,mul_comm] using H
    refine ⟨⟨hcap u q.property.1,hcap v q.property.2.1⟩,?_⟩
    change 0<⟪‖(q:Pt)‖⁻¹ • (q:Pt),n⟫
    rw [real_inner_smul_left]
    exact mul_pos (inv_pos.mpr hN) q.property.2.2
  · intro hp
    have hN : ‖(p:Pt)‖=1 := by simpa only [Metric.mem_sphere,dist_zero_right] using p.property
    have hcone : (p:Pt)∈lensStrictCone u v n := by
      refine ⟨?_,?_,hp.2⟩
      · rw [hN,mul_one]; exact hp.1.1
      · rw [hN,mul_one]; exact hp.1.2
    refine ⟨⟨(p:Pt),hcone⟩,?_⟩
    apply Subtype.ext
    change rayPoint (p:Pt)=(p:Pt)
    simp only [rayPoint,hN,inv_one,one_smul]

theorem actualRLensStrictPos_isPreconnected (u v n : Pt) :
    IsPreconnected (actualRLensStrictPos u v n) := by
  letI : PreconnectedSpace (lensStrictCone u v n) :=
    isPreconnected_iff_preconnectedSpace.mp (lensStrictCone_convex u v n).isPreconnected
  rw [←lensStrictProjection_range]
  exact isPreconnected_range (lensStrictProjection_continuous u v n)

theorem actualRLensStrictNeg_isPreconnected (u v n : Pt) :
    IsPreconnected (actualRLensStrictNeg u v n) := by
  have he : actualRLensStrictNeg u v n=actualRLensStrictPos u v (-n) := by
    ext p
    simp only [actualRLensStrictNeg,actualRLensStrictPos,Set.mem_inter_iff,
      Set.mem_setOf_eq,inner_neg_right,neg_pos]
  rw [he]
  exact actualRLensStrictPos_isPreconnected u v (-n)

#print axioms lensStrictCone_convex
#print axioms lensStrictProjection_range
#print axioms actualRLensStrictPos_isPreconnected
#print axioms actualRLensStrictNeg_isPreconnected
end
end Erdos1084.PaperBCompletion
