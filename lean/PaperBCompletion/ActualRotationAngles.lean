import PaperBCompletion.IncidentArcs
import PaperBCompletion.PairAxisIsometry
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Actual tangent angles for the short graph

The frame is a concrete orthogonal reflection. Every short edge receives
the argument of its actual unit tangent in the perpendicular plane. Distinct
actual incident edges receive distinct angles. Facial topology is not assumed.
-/
namespace Erdos1084.PaperBCompletion

open Erdos1084.Chain3D Erdos1084.Chain3D.PaperB
open scoped RealInnerProductSpace

noncomputable def tangentFrame (u : Pt) : Pt ≃ₗᵢ[ℝ] Pt :=
  (ℝ ∙ (EuclideanSpace.single 0 1-u))ᗮ.reflection

theorem tangentFrame_axis (u : Pt) (hu : ‖u‖ = 1) :
    tangentFrame u (EuclideanSpace.single 0 1) = u := by
  apply Submodule.reflection_sub
  simpa using hu.symm

theorem shortTangent_orthogonal (u v : Pt) (hu : ‖u‖ = 1) :
    ⟪u,shortTangent u v⟫ = 0 := by
  have huu : ⟪u,u⟫ = 1 := by rw [real_inner_self_eq_norm_sq,hu]; norm_num
  simp only [shortTangent,inner_sub_right,real_inner_smul_right,huu,mul_one,sub_self]

theorem rayPoint_norm_one (q : Pt) (hq : 0 < ‖q‖) : ‖rayPoint q‖ = 1 := by
  simp only [rayPoint,norm_smul,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hq),inv_mul_cancel₀ hq.ne']

theorem tangentFrame_first_coordinate (u q : Pt) (hu : ‖u‖ = 1)
    (hq : ⟪u,q⟫ = 0) : (tangentFrame u).symm q 0 = 0 := by
  have H := (tangentFrame u).inner_map_map ((tangentFrame u).symm q)
    (EuclideanSpace.single 0 1)
  rw [LinearIsometryEquiv.apply_symm_apply,tangentFrame_axis u hu] at H
  have hqu : ⟪q,u⟫ = 0 := by rw [real_inner_comm]; exact hq
  rw [hqu] at H
  simpa [EuclideanSpace.inner_single_right] using H.symm

noncomputable def tangentComplex (u q : Pt) : ℂ :=
  ⟨(tangentFrame u).symm q 1,(tangentFrame u).symm q 2⟩

theorem tangentComplex_abs_one (u q : Pt) (hu : ‖u‖ = 1)
    (hq : ⟪u,q⟫ = 0) (hqn : ‖q‖ = 1) : norm (tangentComplex u q) = 1 := by
  have hz := tangentFrame_first_coordinate u q hu hq
  have hn := EuclideanSpace.real_norm_sq_eq ((tangentFrame u).symm q)
  rw [LinearIsometryEquiv.norm_map,hqn] at hn
  simp only [Fin.sum_univ_succ,hz,zero_pow (by norm_num : (2 : ℕ) ≠ 0),
    zero_add,Fin.sum_univ_zero,add_zero] at hn
  have hc := (Complex.normSq_eq_norm_sq (tangentComplex u q)).symm
  rw [Complex.normSq_apply] at hc
  change norm (tangentComplex u q)^2 =
    (tangentFrame u).symm q 1 * (tangentFrame u).symm q 1 +
      (tangentFrame u).symm q 2 * (tangentFrame u).symm q 2 at hc
  have hn' : (tangentFrame u).symm q 1 ^ 2 + (tangentFrame u).symm q 2 ^ 2 = 1 := by
    simpa using hn.symm
  nlinarith [norm_nonneg (tangentComplex u q)]

theorem tangentComplex_injective_on_plane (u q r : Pt) (hu : ‖u‖ = 1)
    (hq : ⟪u,q⟫ = 0) (hr : ⟪u,r⟫ = 0)
    (h : tangentComplex u q = tangentComplex u r) : q = r := by
  have hzero := tangentFrame_first_coordinate u q hu hq
  have hzero' := tangentFrame_first_coordinate u r hu hr
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  apply (tangentFrame u).symm.injective
  ext i
  fin_cases i
  · exact hzero.trans hzero'.symm
  · exact hre
  · exact him

noncomputable def actualTangentAngle (u v : Pt) : ℝ :=
  Complex.arg (tangentComplex u (rayPoint (shortTangent u v)))

theorem shortTangent_ray_orthogonal (u v : Pt) (hu : ‖u‖ = 1) :
    ⟪u,rayPoint (shortTangent u v)⟫ = 0 := by
  rw [rayPoint_inner,shortTangent_orthogonal u v hu,zero_div]

theorem actualTangentAngle_distinct (u v w : Pt)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (huv0 : (1/3 : ℝ) ≤ ⟪u,v⟫) (huv1 : ⟪u,v⟫ ≤ (1/2 : ℝ))
    (huw0 : (1/3 : ℝ) ≤ ⟪u,w⟫) (huw1 : ⟪u,w⟫ ≤ (1/2 : ℝ))
    (hvw : ⟪v,w⟫ ≤ (1/2 : ℝ)) : actualTangentAngle u v ≠ actualTangentAngle u w := by
  have hnv : 0 < ‖shortTangent u v‖ := by
    have H := shortTangent_norm_lower u v hu hv huv0 huv1
    linarith
  have hnw : 0 < ‖shortTangent u w‖ := by
    have H := shortTangent_norm_lower u w hu hw huw0 huw1
    linarith
  intro he
  have habsv := tangentComplex_abs_one u (rayPoint (shortTangent u v)) hu
    (shortTangent_ray_orthogonal u v hu) (rayPoint_norm_one _ hnv)
  have habsw := tangentComplex_abs_one u (rayPoint (shortTangent u w)) hu
    (shortTangent_ray_orthogonal u w hu) (rayPoint_norm_one _ hnw)
  have hc := Complex.ext_norm_arg (habsv.trans habsw.symm) he
  have hq := tangentComplex_injective_on_plane u _ _ hu
    (shortTangent_ray_orthogonal u v hu) (shortTangent_ray_orthogonal u w hu) hc
  exact shortTangent_ray_distinct u v w hu hv hw huv0 huv1 huw0 huw1 hvw hq

theorem actual_neighbor_angles_injective {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (u : ContactStarVertex X o) :
    Function.Injective (fun v : {v : ContactStarVertex X o //
      (contactShortGraph X o).Adj u v} =>
      actualTangentAngle (contactStarRay u) (contactStarRay v.1)) := by
  intro v w he
  by_contra H
  have hvw : v.1 ≠ w.1 := fun h => H (Subtype.ext h)
  exact actualTangentAngle_distinct _ _ _
    (contactStarRay_norm u) (contactStarRay_norm v.1) (contactStarRay_norm w.1)
    v.2.2.le (contactStarRay_inner_le_half hX u v.1 v.2.1)
    w.2.2.le (contactStarRay_inner_le_half hX u w.1 w.2.1)
    (contactStarRay_inner_le_half hX v.1 w.1 hvw) he

#print axioms actualTangentAngle_distinct
#print axioms actual_neighbor_angles_injective

end Erdos1084.PaperBCompletion
