import PaperBCompletion.ActualProperConeSplitLinear
import PaperBCompletion.ActualPlaneEdgeCut

/-! Actual normalized independent three-ray cones. Pairwise nonnegative inner
products follow from membership in a common parent cone. No mesh premise. -/
namespace Erdos1084.PaperBCompletion
open Erdos1084.Chain3D Erdos1084.Chain3D.PaperB Set
open scoped RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 400000
set_option maxRecDepth 4096

structure ActualProperConeTriangle (a b c : Pt) : Prop where
  norm_a : ‖a‖=1
  norm_b : ‖b‖=1
  norm_c : ‖c‖=1
  independent : LinearIndependent ℝ ![a,b,c]
  inner_ab : 0≤⟪a,b⟫
  inner_ac : 0≤⟪a,c⟫
  inner_bc : 0≤⟪b,c⟫

theorem properSplit_inner_cone_nonneg (a b c p q : Pt)
    (hab : 0≤⟪a,b⟫) (hac : 0≤⟪a,c⟫) (hbc : 0≤⟪b,c⟫)
    (hp : p∈nonnegativeThreeCone a b c) (hq : q∈nonnegativeThreeCone a b c) :
    0≤⟪p,q⟫ := by
  obtain ⟨A,B,C,hA,hB,hC,rfl⟩ := hp
  obtain ⟨D,E,F,hD,hE,hF,rfl⟩ := hq
  have hba : 0≤⟪b,a⟫ := by simpa only [real_inner_comm b a] using hab
  have hca : 0≤⟪c,a⟫ := by simpa only [real_inner_comm c a] using hac
  have hcb : 0≤⟪c,b⟫ := by simpa only [real_inner_comm c b] using hbc
  have haa : 0≤⟪a,a⟫ := real_inner_self_nonneg
  have hbb : 0≤⟪b,b⟫ := real_inner_self_nonneg
  have hcc : 0≤⟪c,c⟫ := real_inner_self_nonneg
  simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right]
  positivity

theorem properSplit_rayPoint_cone (a b c p : Pt)
    (hp : p∈nonnegativeThreeCone a b c) : rayPoint p∈nonnegativeThreeCone a b c := by
  obtain ⟨A,B,C,hA,hB,hC,hp⟩ := hp
  refine ⟨‖p‖⁻¹*A,‖p‖⁻¹*B,‖p‖⁻¹*C,
    mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) hA,
    mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) hB,
    mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) hC,?_⟩
  change ‖p‖⁻¹ • p=_
  rw [hp]
  module

theorem properSplit_li_norm_pos (a b c : Pt) (h : LinearIndependent ℝ ![a,b,c]) :
    0<‖a‖ ∧ 0<‖b‖ ∧ 0<‖c‖ := by
  have ha : a≠0 := by
    intro hz
    have H := properSplit_coeff_zero a b c h 1 0 0 (by simp [hz])
    norm_num at H
  have hb : b≠0 := by
    intro hz
    have H := properSplit_coeff_zero a b c h 0 1 0 (by simp [hz])
    norm_num at H
  have hc : c≠0 := by
    intro hz
    have H := properSplit_coeff_zero a b c h 0 0 1 (by simp [hz])
    norm_num at H
  exact ⟨norm_pos_iff.mpr ha,norm_pos_iff.mpr hb,norm_pos_iff.mpr hc⟩

theorem properSplit_normalized_cone (a b c : Pt) (h : LinearIndependent ℝ ![a,b,c]) :
    nonnegativeThreeCone (rayPoint a) (rayPoint b) (rayPoint c)=nonnegativeThreeCone a b c := by
  obtain ⟨ha,hb,hc⟩ := properSplit_li_norm_pos a b c h
  exact properSplit_cone_smul a b c _ _ _ (inv_pos.mpr ha) (inv_pos.mpr hb) (inv_pos.mpr hc)

theorem properSplit_normalized_child (a b c u v w : Pt) (h : ActualProperConeTriangle a b c)
    (hu : u∈nonnegativeThreeCone a b c) (hv : v∈nonnegativeThreeCone a b c)
    (hw : w∈nonnegativeThreeCone a b c) (hli : LinearIndependent ℝ ![u,v,w]) :
    ActualProperConeTriangle (rayPoint u) (rayPoint v) (rayPoint w) := by
  obtain ⟨hnu,hnv,hnw⟩ := properSplit_li_norm_pos u v w hli
  have hru := properSplit_rayPoint_cone a b c u hu
  have hrv := properSplit_rayPoint_cone a b c v hv
  have hrw := properSplit_rayPoint_cone a b c w hw
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · simp only [rayPoint,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hnu,
      inv_mul_cancel₀ hnu.ne']
  · simp only [rayPoint,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hnv,
      inv_mul_cancel₀ hnv.ne']
  · simp only [rayPoint,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hnw,
      inv_mul_cancel₀ hnw.ne']
  · exact properSplit_li_smul u v w hli _ _ _ (inv_ne_zero hnu.ne')
      (inv_ne_zero hnv.ne') (inv_ne_zero hnw.ne')
  · exact properSplit_inner_cone_nonneg a b c _ _ h.inner_ab h.inner_ac h.inner_bc hru hrv
  · exact properSplit_inner_cone_nonneg a b c _ _ h.inner_ab h.inner_ac h.inner_bc hru hrw
  · exact properSplit_inner_cone_nonneg a b c _ _ h.inner_ab h.inner_ac h.inner_bc hrv hrw

theorem properSplit_rayPoint_unit (a : Pt) (h : ‖a‖=1) : rayPoint a=a := by
  simp only [rayPoint,h,inv_one,one_smul]

#print axioms properSplit_inner_cone_nonneg
#print axioms properSplit_normalized_cone
#print axioms properSplit_normalized_child
end
end Erdos1084.PaperBCompletion
