import PaperBCompletion.ActualRotationAngles
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# A consistently oriented actual tangent frame

A single Householder reflection has determinant -1 away from its reference
pole and is the identity at the pole. Correct it by a fixed transverse
reflection. The resulting actual isometry maps the reference axis to u and
has determinant +1 everywhere on the unit sphere. No facial or Euler theorem
is inferred merely from constructing this frame.
-/
namespace Erdos1084.PaperBCompletion

open Erdos1084.Chain3D Classical
open scoped RealInnerProductSpace

theorem normal_reflection_det (v : Pt) (hv : v ≠ 0) :
    LinearMap.det ((ℝ ∙ v)ᗮ.reflection).toLinearMap = -1 := by
  rw [Submodule.det_reflection,Submodule.orthogonal_orthogonal,finrank_span_singleton hv]
  norm_num

noncomputable def tangentPoleFlip : Pt ≃ₗᵢ[ℝ] Pt :=
  (ℝ ∙ (EuclideanSpace.single 2 1 : Pt))ᗮ.reflection

theorem tangentPoleFlip_axis :
    tangentPoleFlip (EuclideanSpace.single 0 1) = EuclideanSpace.single 0 1 := by
  apply Submodule.reflection_mem_subspace_eq_self
  rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
  norm_num [EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right, PiLp.single_apply]

theorem tangentPoleFlip_det : LinearMap.det tangentPoleFlip.toLinearMap = -1 := by
  apply normal_reflection_det
  intro H
  have h := congrArg (fun p : Pt => p 2) H
  simp at h

theorem tangentFrame_det_of_ne_axis (u : Pt)
    (hu : u ≠ EuclideanSpace.single 0 1) :
    LinearMap.det (tangentFrame u).toLinearMap = -1 := by
  apply normal_reflection_det
  exact sub_ne_zero.mpr (Ne.symm hu)

noncomputable def orientedTangentFrame (u : Pt) : Pt ≃ₗᵢ[ℝ] Pt :=
  if u = EuclideanSpace.single 0 1 then LinearIsometryEquiv.refl ℝ Pt
  else tangentPoleFlip.trans (tangentFrame u)

theorem orientedTangentFrame_axis (u : Pt) (hu : ‖u‖ = 1) :
    orientedTangentFrame u (EuclideanSpace.single 0 1) = u := by
  by_cases hp : u = EuclideanSpace.single 0 1
  · rw [orientedTangentFrame,if_pos hp]
    exact hp.symm
  · rw [orientedTangentFrame,if_neg hp]
    change tangentFrame u (tangentPoleFlip (EuclideanSpace.single 0 1)) = u
    rw [tangentPoleFlip_axis,tangentFrame_axis u hu]

theorem orientedTangentFrame_det (u : Pt) :
    LinearMap.det (orientedTangentFrame u).toLinearMap = 1 := by
  by_cases hp : u = EuclideanSpace.single 0 1
  · rw [orientedTangentFrame,if_pos hp]
    change LinearMap.det (1 : Pt →ₗ[ℝ] Pt) = 1
    exact map_one _
  · rw [orientedTangentFrame,if_neg hp]
    change LinearMap.det ((tangentFrame u).toLinearMap.comp tangentPoleFlip.toLinearMap) = 1
    rw [LinearMap.det_comp,tangentPoleFlip_det,tangentFrame_det_of_ne_axis u hp]
    norm_num

#print axioms orientedTangentFrame_axis
#print axioms orientedTangentFrame_det

end Erdos1084.PaperBCompletion
