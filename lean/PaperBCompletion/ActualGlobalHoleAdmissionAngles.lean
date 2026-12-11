import Chain3D.PaperBFaceNumerics
import PaperBCompletion.ActualRCapAccounting
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic

/-! Actual unit-vector angular triangle inequality. The installed Mathlib
4.14 `angle_triangle` is proof_wanted, and is deliberately not used. -/
namespace Erdos1084.PaperBCompletion
open Erdos1084.Chain3D Erdos1084.Chain3D.PaperB
open scoped RealInnerProductSpace

theorem unit_angle_cos (x y : Pt) (hx : ‖x‖=1) (hy : ‖y‖=1) :
    Real.cos (InnerProductGeometry.angle x y)=⟪x,y⟫ := by
  simpa only [hx,hy,one_mul,div_one] using InnerProductGeometry.cos_angle x y

theorem unit_angle_projection_norm (x y : Pt) (hx : ‖x‖=1) (hy : ‖y‖=1) :
    ‖x-⟪x,y⟫ • y‖=Real.sin (InnerProductGeometry.angle x y) := by
  have H := norm_sub_sq_real x (⟪x,y⟫ • y)
  simp only [hx,norm_smul,Real.norm_eq_abs,hy,mul_one,sq_abs,real_inner_smul_right] at H
  have Hsq : ‖x-⟪x,y⟫ • y‖^2=1-⟪x,y⟫^2 := by nlinarith only [H]
  rw [InnerProductGeometry.angle,hx,hy,one_mul,div_one,Real.sin_arccos,
    ← Hsq,Real.sqrt_sq (norm_nonneg _)]

theorem actual_unit_angle_triangle (x y z : Pt)
    (hx : ‖x‖=1) (hy : ‖y‖=1) (hz : ‖z‖=1) :
    InnerProductGeometry.angle x z ≤
      InnerProductGeometry.angle x y+InnerProductGeometry.angle y z := by
  by_cases hsum : InnerProductGeometry.angle x y+InnerProductGeometry.angle y z ≤ Real.pi
  · let a := ⟪x,y⟫
    let b := ⟪y,z⟫
    let P := x-a • y
    let Q := z-b • y
    have hP : ‖P‖=Real.sin (InnerProductGeometry.angle x y) := unit_angle_projection_norm x y hx hy
    have hQ : ‖Q‖=Real.sin (InnerProductGeometry.angle y z) := by
      simpa only [Q,b,real_inner_comm z y,InnerProductGeometry.angle_comm z y] using
        unit_angle_projection_norm z y hz hy
    have hyy : ⟪y,y⟫=(1 : ℝ) := by rw [real_inner_self_eq_norm_sq,hy]; norm_num
    have hPQ : ⟪P,Q⟫=⟪x,z⟫-a*b := by
      change ⟪x-a • y,z-b • y⟫=⟪x,z⟫-a*b
      simp only [inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,hyy]
      dsimp [a,b]
      ring
    have hCS := (abs_le.mp (abs_real_inner_le_norm P Q)).1
    rw [hP,hQ,hPQ] at hCS
    have hc : Real.cos (InnerProductGeometry.angle x y+InnerProductGeometry.angle y z) ≤
        Real.cos (InnerProductGeometry.angle x z) := by
      rw [Real.cos_add,unit_angle_cos x y hx hy,unit_angle_cos y z hy hz,unit_angle_cos x z hx hz]
      change -(Real.sin (InnerProductGeometry.angle x y)*Real.sin (InnerProductGeometry.angle y z))≤
        ⟪x,z⟫-⟪x,y⟫*⟪y,z⟫ at hCS
      linarith only [hCS]
    have H := Real.arccos_le_arccos hc
    rw [Real.arccos_cos (InnerProductGeometry.angle_nonneg x z) (InnerProductGeometry.angle_le_pi x z),
      Real.arccos_cos (add_nonneg (InnerProductGeometry.angle_nonneg x y)
        (InnerProductGeometry.angle_nonneg y z)) hsum] at H
    exact H
  · exact (InnerProductGeometry.angle_le_pi x z).trans (le_of_not_ge hsum)

#print axioms unit_angle_projection_norm
#print axioms actual_unit_angle_triangle
end Erdos1084.PaperBCompletion
