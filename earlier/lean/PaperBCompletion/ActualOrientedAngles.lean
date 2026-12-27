import PaperBCompletion.OrientedTangentFrame
import PaperBCompletion.ActualAngleOrder

/-! Actual angle construction in the checked determinant +1 frame.
The coordinate/argument proofs reuse the checked ActualRotationAngles proof
bodies with the corrected frame, whose axis property is now derived everywhere.
No globally facial representation or Euler formula is assumed or claimed. -/
namespace Erdos1084.PaperBCompletion
open Erdos1084.Chain3D Erdos1084.Chain3D.PaperB Classical
open scoped RealInnerProductSpace

theorem orientedFrame_first_coordinate (u q : Pt) (hu : ‖u‖ = 1)
    (hq : ⟪u,q⟫ = 0) : (orientedTangentFrame u).symm q 0 = 0 := by
  have H := (orientedTangentFrame u).inner_map_map ((orientedTangentFrame u).symm q)
    (EuclideanSpace.single 0 1)
  rw [LinearIsometryEquiv.apply_symm_apply,orientedTangentFrame_axis u hu] at H
  have hqu : ⟪q,u⟫ = 0 := by rw [real_inner_comm]; exact hq
  rw [hqu] at H
  simpa [EuclideanSpace.inner_single_right] using H.symm

noncomputable def orientedTangentComplex (u q : Pt) : ℂ :=
  ⟨(orientedTangentFrame u).symm q 1,(orientedTangentFrame u).symm q 2⟩

theorem orientedTangentComplex_abs_one (u q : Pt) (hu : ‖u‖ = 1)
    (hq : ⟪u,q⟫ = 0) (hqn : ‖q‖ = 1) : norm (orientedTangentComplex u q) = 1 := by
  have hz := orientedFrame_first_coordinate u q hu hq
  have hn := EuclideanSpace.real_norm_sq_eq ((orientedTangentFrame u).symm q)
  rw [LinearIsometryEquiv.norm_map,hqn] at hn
  simp only [Fin.sum_univ_succ,hz,zero_pow (by norm_num : (2 : ℕ) ≠ 0),
    zero_add,Fin.sum_univ_zero,add_zero] at hn
  have hc := (Complex.normSq_eq_norm_sq (orientedTangentComplex u q)).symm
  rw [Complex.normSq_apply] at hc
  change norm (orientedTangentComplex u q)^2 =
    (orientedTangentFrame u).symm q 1 * (orientedTangentFrame u).symm q 1 +
      (orientedTangentFrame u).symm q 2 * (orientedTangentFrame u).symm q 2 at hc
  have hn' : (orientedTangentFrame u).symm q 1 ^ 2 + (orientedTangentFrame u).symm q 2 ^ 2 = 1 := by
    simpa using hn.symm
  nlinarith [norm_nonneg (orientedTangentComplex u q)]

theorem orientedTangentComplex_injective_on_plane (u q r : Pt) (hu : ‖u‖ = 1)
    (hq : ⟪u,q⟫ = 0) (hr : ⟪u,r⟫ = 0)
    (h : orientedTangentComplex u q = orientedTangentComplex u r) : q = r := by
  have hzero := orientedFrame_first_coordinate u q hu hq
  have hzero' := orientedFrame_first_coordinate u r hu hr
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  apply (orientedTangentFrame u).symm.injective
  ext i
  fin_cases i
  · exact hzero.trans hzero'.symm
  · exact hre
  · exact him

noncomputable def actualOrientedTangentAngle (u v : Pt) : ℝ :=
  Complex.arg (orientedTangentComplex u (rayPoint (shortTangent u v)))

theorem actualOrientedTangentAngle_distinct (u v w : Pt)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (huv0 : (1/3 : ℝ) ≤ ⟪u,v⟫) (huv1 : ⟪u,v⟫ ≤ (1/2 : ℝ))
    (huw0 : (1/3 : ℝ) ≤ ⟪u,w⟫) (huw1 : ⟪u,w⟫ ≤ (1/2 : ℝ))
    (hvw : ⟪v,w⟫ ≤ (1/2 : ℝ)) : actualOrientedTangentAngle u v ≠ actualOrientedTangentAngle u w := by
  have hnv : 0 < ‖shortTangent u v‖ := by
    have H := shortTangent_norm_lower u v hu hv huv0 huv1
    linarith
  have hnw : 0 < ‖shortTangent u w‖ := by
    have H := shortTangent_norm_lower u w hu hw huw0 huw1
    linarith
  intro he
  have habsv := orientedTangentComplex_abs_one u (rayPoint (shortTangent u v)) hu
    (shortTangent_ray_orthogonal u v hu) (rayPoint_norm_one _ hnv)
  have habsw := orientedTangentComplex_abs_one u (rayPoint (shortTangent u w)) hu
    (shortTangent_ray_orthogonal u w hu) (rayPoint_norm_one _ hnw)
  have hc := Complex.ext_norm_arg (habsv.trans habsw.symm) he
  have hq := orientedTangentComplex_injective_on_plane u _ _ hu
    (shortTangent_ray_orthogonal u v hu) (shortTangent_ray_orthogonal u w hu) hc
  exact shortTangent_ray_distinct u v w hu hv hw huv0 huv1 huw0 huw1 hvw hq

theorem actual_oriented_neighbor_angles_injective {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (u : ContactStarVertex X o) :
    Function.Injective (fun v : {v : ContactStarVertex X o //
      (contactShortGraph X o).Adj u v} =>
      actualOrientedTangentAngle (contactStarRay u) (contactStarRay v.1)) := by
  intro v w he
  by_contra H
  have hvw : v.1 ≠ w.1 := fun h => H (Subtype.ext h)
  exact actualOrientedTangentAngle_distinct _ _ _
    (contactStarRay_norm u) (contactStarRay_norm v.1) (contactStarRay_norm w.1)
    v.2.2.le (contactStarRay_inner_le_half hX u v.1 v.2.1)
    w.2.2.le (contactStarRay_inner_le_half hX u w.1 w.2.1)
    (contactStarRay_inner_le_half hX v.1 w.1 hvw) he


#print axioms actualOrientedTangentAngle_distinct
#print axioms actual_oriented_neighbor_angles_injective
end Erdos1084.PaperBCompletion
