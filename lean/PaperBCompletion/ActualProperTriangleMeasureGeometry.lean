import PaperBCompletion.ActualProperConeSplitSphere
import PaperBCompletion.SphericalTriangleMeasureRegistration
import PaperBCompletion.SphericalTriangleMeasureLongDiagonal

/-! Derived general-cosine geometry for actual proper refinement triangles.
No short-edge cosine interval, Gram positivity, registration or measured-area
premise is supplied. -/
namespace Erdos1084.PaperBCompletion
open Erdos1084.Chain3D Erdos1084.Chain3D.PaperB Set
open scoped RealInnerProductSpace
noncomputable section

private theorem proper_unit_inner_lt_one (u v : Pt) (hu : ‖u‖=1) (hv : ‖v‖=1)
    (hne : u≠v) : ⟪u,v⟫<1 := by
  have hp : 0<‖u-v‖^2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
  have H := norm_sub_sq_real u v
  rw [hu,hv] at H
  nlinarith only [H,hp]

theorem actual_proper_triangle_cosine_bounds {a b c : Pt} (h : ActualProperConeTriangle a b c) :
    ⟪a,b⟫∈Ico (0:ℝ) 1 ∧ ⟪a,c⟫∈Ico (0:ℝ) 1 ∧ ⟪b,c⟫∈Ico (0:ℝ) 1 := by
  have hab : a≠b :=
    h.independent.injective.ne (by decide : (0:Fin 3)≠1)
  have hac : a≠c :=
    h.independent.injective.ne (by decide : (0:Fin 3)≠2)
  have hbc : b≠c :=
    h.independent.injective.ne (by decide : (1:Fin 3)≠2)
  exact ⟨⟨h.inner_ab,proper_unit_inner_lt_one a b h.norm_a h.norm_b hab⟩,
    ⟨h.inner_ac,proper_unit_inner_lt_one a c h.norm_a h.norm_c hac⟩,
    ⟨h.inner_bc,proper_unit_inner_lt_one b c h.norm_b h.norm_c hbc⟩⟩

theorem actual_proper_triangle_gram_pos {a b c : Pt} (h : ActualProperConeTriangle a b c) :
    0<quadGram ⟪a,c⟫ ⟪b,c⟫ ⟪a,b⟫ := by
  obtain ⟨hab,hac,hbc⟩ := actual_proper_triangle_cosine_bounds h
  obtain ⟨e,he0,he1,he2⟩ := exists_actual_triangle_registration a b c h.norm_a h.norm_b h.norm_c
    ⟪a,c⟫ ⟪b,c⟫ ⟪a,b⟫ (by linarith only [hab.1]) hab.2 rfl rfl rfl
  by_contra hG
  have hs : Real.sqrt (quadGram ⟪a,c⟫ ⟪b,c⟫ ⟪a,b⟫)=0 :=
    Real.sqrt_eq_zero_of_nonpos (le_of_not_gt hG)
  let L : Pt→ₗ[ℝ] ℝ := (EuclideanSpace.proj (2:Fin 3) : Pt →L[ℝ] ℝ).toLinearMap.comp e.symm.toLinearEquiv.toLinearMap
  have ha0 : L a=0 := by
    rw [←he0]
    change (e.symm (e (quadCoord 1 0 0))) 2=0
    rw [e.symm_apply_apply]
    simp [quadCoord,PiLp.single_apply]
  have hb0 : L b=0 := by
    rw [←he1]
    change (e.symm (e (quadDiagonal ⟪a,b⟫))) 2=0
    rw [e.symm_apply_apply]
    simp [quadDiagonal,quadCoord,PiLp.single_apply]
  have hc0 : L c=0 := by
    rw [←he2]
    change (e.symm (e (quadTip ⟪a,c⟫ ⟪b,c⟫ 1 ⟪a,b⟫))) 2=0
    rw [e.symm_apply_apply]
    simp only [quadTip,hs,mul_zero,zero_div]
    simp [quadCoord,PiLp.single_apply]
  have hL : L=0 := properSplit_linear_zero L a b c h.independent ha0 hb0 hc0
  have H := congrArg (fun M : Pt→ₗ[ℝ] ℝ=>M (e (EuclideanSpace.single 2 1))) hL
  change (e.symm (e (EuclideanSpace.single 2 1))) 2=0 at H
  rw [e.symm_apply_apply] at H
  norm_num [PiLp.single_apply] at H

#print axioms actual_proper_triangle_cosine_bounds
#print axioms actual_proper_triangle_gram_pos
end
end Erdos1084.PaperBCompletion
