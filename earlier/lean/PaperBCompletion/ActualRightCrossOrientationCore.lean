import PaperBCompletion.ActualDartRightTransportCross
import Mathlib.LinearAlgebra.Determinant

/-! The literal ambient cross product has the standard scalar-triple
orientation. Its covariance is derived from Basis.det_comp, not assumed. -/
namespace Erdos1084.PaperBCompletion
open Erdos1084.Chain3D Erdos1084.Chain3D.PaperB Classical
open scoped RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 300000
set_option maxRecDepth 4096

theorem rightCross_inner_eq_basis_det (u v w : Pt) :
    ⟪u,rightTransportCross v w⟫ =
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det ![u,v,w] := by
  rw [rightTransport_inner_coords]
  simp [Module.Basis.det_apply,Matrix.det_fin_three,Module.Basis.toMatrix_apply,
    OrthonormalBasis.coe_toBasis_repr_apply,EuclideanSpace.basisFun_repr,
    rightTransportCross,quadCoord,PiLp.single_apply]
  ring

theorem rightCross_scalar_triple_linear (f : Pt →ₗ[ℝ] Pt) (u v w : Pt) :
    ⟪f u,rightTransportCross (f v) (f w)⟫ =
      LinearMap.det f * ⟪u,rightTransportCross v w⟫ := by
  rw [rightCross_inner_eq_basis_det,rightCross_inner_eq_basis_det]
  have he : (![f u,f v,f w] : Fin 3 → Pt) = f ∘ ![u,v,w] := by
    funext i
    fin_cases i <;> rfl
  rw [he]
  exact Module.Basis.det_comp _ _ _

theorem rightCross_isometry_covariance (e : Pt ≃ₗᵢ[ℝ] Pt)
    (he : LinearMap.det e.toLinearMap=1) (u v : Pt) :
    e (rightTransportCross u v) = rightTransportCross (e u) (e v) := by
  apply ext_inner_left ℝ
  intro w
  obtain ⟨z,rfl⟩ := e.surjective w
  rw [e.inner_map_map]
  have H := rightCross_scalar_triple_linear e.toLinearMap z u v
  rw [he,one_mul] at H
  exact H.symm

theorem rightCross_antisymm (u v : Pt) :
    rightTransportCross u v = -rightTransportCross v u := by
  ext i
  fin_cases i <;> simp [rightTransportCross,quadCoord,PiLp.single_apply] <;> ring

#print axioms rightCross_scalar_triple_linear
#print axioms rightCross_isometry_covariance
end
end Erdos1084.PaperBCompletion
