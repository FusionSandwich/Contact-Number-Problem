import PaperBCompletion.ActualLensRegionAssignmentCone

/-! Genuine strict halfcaps are normalized convex norm cones. -/
namespace Erdos1084.PaperBCompletion
open Set Erdos1084.Chain3D Erdos1084.Chain3D.PaperB Classical
open scoped RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 500000

def auxiliaryCapStrictPos (a n : Pt) (c : ℝ) : Set UnitDirections :=
  unitCap a c∩{p|0<⟪(p:Pt),n⟫}
def auxiliaryCapStrictNeg (a n : Pt) (c : ℝ) : Set UnitDirections :=
  unitCap a c∩{p|⟪(p:Pt),n⟫<0}
def auxiliaryCapCone (a n : Pt) (c : ℝ) : Set Pt :=
  {p|c*‖p‖≤⟪p,a⟫ ∧ 0<⟪p,n⟫}

theorem auxiliaryCapCone_convex (a n : Pt) (c : ℝ) (hc : 0≤c) :
    Convex ℝ (auxiliaryCapCone a n c) := by
  intro x hx y hy A B hA hB hAB
  have hnorm : ‖A • x+B • y‖≤A*‖x‖+B*‖y‖ := by
    simpa only [norm_smul,Real.norm_eq_abs,abs_of_nonneg hA,abs_of_nonneg hB] using
      norm_add_le (A • x) (B • y)
  constructor
  · calc
      c*‖A • x+B • y‖≤c*(A*‖x‖+B*‖y‖) := mul_le_mul_of_nonneg_left hnorm hc
      _=A*(c*‖x‖)+B*(c*‖y‖) := by ring
      _≤A*⟪x,a⟫+B*⟪y,a⟫ := add_le_add (mul_le_mul_of_nonneg_left hx.1 hA)
        (mul_le_mul_of_nonneg_left hy.1 hB)
      _=⟪A • x+B • y,a⟫ := by rw [inner_add_left,real_inner_smul_left,real_inner_smul_left]
  · rw [inner_add_left,real_inner_smul_left,real_inner_smul_left]
    rcases hA.eq_or_lt with rfl|hA
    · have hB1 : B=1 := by linarith
      simpa only [zero_mul,zero_add,hB1,one_mul] using hy.2
    · exact add_pos_of_pos_of_nonneg (mul_pos hA hx.2) (mul_nonneg hB hy.2.le)

theorem auxiliaryCapCone_norm_pos (a n : Pt) (c : ℝ) (q : auxiliaryCapCone a n c) :
    0<‖(q:Pt)‖ := by
  apply norm_pos_iff.mpr
  intro hz
  have H := q.property.2
  rw [hz,inner_zero_left] at H
  exact lt_irrefl _ H

def auxiliaryCapProjection (a n : Pt) (c : ℝ) (q : auxiliaryCapCone a n c) : UnitDirections :=
  ⟨rayPoint (q:Pt),by simpa only [Metric.mem_sphere,dist_zero_right] using
    (rayPoint_norm_one _ (auxiliaryCapCone_norm_pos a n c q))⟩

theorem auxiliaryCapProjection_continuous (a n : Pt) (c : ℝ) :
    Continuous (auxiliaryCapProjection a n c) := by
  apply Continuous.subtype_mk
  exact (continuous_subtype_val.norm.inv₀ (fun q=>(auxiliaryCapCone_norm_pos a n c q).ne')).smul continuous_subtype_val

theorem auxiliaryCapProjection_range (a n : Pt) (c : ℝ) :
    Set.range (auxiliaryCapProjection a n c)=auxiliaryCapStrictPos a n c := by
  ext p
  constructor
  · rintro ⟨q,rfl⟩
    have hN := auxiliaryCapCone_norm_pos a n c q
    constructor
    · have H := (le_div_iff₀ hN).mpr q.property.1
      simpa only [unitCap,Set.mem_setOf_eq,auxiliaryCapProjection,rayPoint,
        real_inner_smul_left,div_eq_mul_inv,mul_comm] using H
    · change 0<⟪‖(q:Pt)‖⁻¹ • (q:Pt),n⟫
      rw [real_inner_smul_left]
      exact mul_pos (inv_pos.mpr hN) q.property.2
  · intro hp
    have hN : ‖(p:Pt)‖=1 := by simpa only [Metric.mem_sphere,dist_zero_right] using p.property
    have hcone : (p:Pt)∈auxiliaryCapCone a n c := ⟨by rw [hN,mul_one]; exact hp.1,hp.2⟩
    refine ⟨⟨p.val,hcone⟩,Subtype.ext ?_⟩
    change rayPoint (p:Pt)=(p:Pt)
    simp only [rayPoint,hN,inv_one,one_smul]

theorem auxiliaryCapStrictPos_preconnected (a n : Pt) (c : ℝ) (hc : 0≤c) :
    IsPreconnected (auxiliaryCapStrictPos a n c) := by
  letI : PreconnectedSpace (auxiliaryCapCone a n c) :=
    isPreconnected_iff_preconnectedSpace.mp (auxiliaryCapCone_convex a n c hc).isPreconnected
  rw [←auxiliaryCapProjection_range]
  exact isPreconnected_range (auxiliaryCapProjection_continuous a n c)

theorem auxiliaryCapStrictNeg_eq (a n : Pt) (c : ℝ) :
    auxiliaryCapStrictNeg a n c=auxiliaryCapStrictPos a (-n) c := by
  ext p
  simp only [auxiliaryCapStrictPos,auxiliaryCapStrictNeg,Set.mem_inter_iff,Set.mem_setOf_eq,inner_neg_right,neg_pos]

theorem auxiliaryCapStrictNeg_preconnected (a n : Pt) (c : ℝ) (hc : 0≤c) :
    IsPreconnected (auxiliaryCapStrictNeg a n c) := by
  rw [auxiliaryCapStrictNeg_eq]
  exact auxiliaryCapStrictPos_preconnected a (-n) c hc

#print axioms auxiliaryCapCone_convex
#print axioms auxiliaryCapProjection_range
#print axioms auxiliaryCapStrictPos_preconnected
#print axioms auxiliaryCapStrictNeg_preconnected
end
end Erdos1084.PaperBCompletion
