import PaperBCompletion.ActualFaceEnvelopeIntercepts
import PaperBCompletion.TriangleCalculus

/-! Scalar contradiction for an actual isolated R-cap in the exceptional
10-vertex component's unique quad. Actual placement and the fourteen
triangles must be derived separately; no such geometry is claimed here. -/
namespace Erdos1084.PaperBCompletion
open Erdos1084.Chain3D.PaperB
noncomputable section
set_option maxHeartbeats 600000

theorem isolated_quad_area_le_twelve_fifths (A : ℝ) (hA0 : 0≤A)
    (hA : A≤4*Real.pi-14*triangleBaseArea)
    (hP : Real.sqrt (A*(4*Real.pi-A))<4*triangleThreshold) : A≤12/5 := by
  have HR := faceEnvelope_lensRadius_bounds
  have Ht : triangleThreshold=2*lensRadius := lensRadius_double.symm
  have Ht0 : 0≤triangleThreshold := Real.arccos_nonneg _
  have HtU : triangleThreshold≤(1231/1000:ℝ) := by linarith only [Ht,HR.2]
  have HA5 : A≤5 := by
    unfold triangleBaseArea at hA
    nlinarith only [hA,Ht,HR.1,Real.pi_lt_d20]
  have Hprod0 : 0≤A*(4*Real.pi-A) :=
    mul_nonneg hA0 (by linarith only [HA5,Real.pi_gt_d20])
  have Hsqrt := Real.sq_sqrt Hprod0
  have Hsqrt0 := Real.sqrt_nonneg (A*(4*Real.pi-A))
  have Hsq : A*(4*Real.pi-A)<16*triangleThreshold^2 := by
    have HP : 0<(4*triangleThreshold-Real.sqrt (A*(4*Real.pi-A)))*
        (4*triangleThreshold+Real.sqrt (A*(4*Real.pi-A))) :=
      mul_pos (sub_pos.mpr hP) (by linarith only [hP,Hsqrt0])
    nlinarith only [HP,Hsqrt]
  have HtSq : 16*triangleThreshold^2≤16*(1231/1000:ℝ)^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr HtU)
      (show 0≤(1231/1000:ℝ)+triangleThreshold by linarith only [Ht0])]
  have Hmin : 16*(1231/1000:ℝ)^2<(12/5:ℝ)*(4*Real.pi-12/5) := by
    linarith only [Real.pi_gt_d20]
  by_contra Hbad
  have Hdiff : 0<(A-12/5)*(4*Real.pi-A-12/5) :=
    mul_pos (sub_pos.mpr (lt_of_not_ge Hbad))
      (by linarith only [HA5,Real.pi_gt_d20])
  nlinarith only [Hsq,HtSq,Hmin,Hdiff]

theorem isolated_quad_Rfree_lt_one (A Z : ℝ) (hA : A≤12/5)
    (hZ : Z≤Real.sqrt (2/3)*A-2*Real.pi*(1-Real.sqrt (2/3))+2*lensClosed (1/2)) :
    Z<1 := by
  have HA := mul_le_mul_of_nonneg_left hA (Real.sqrt_nonneg (2/3:ℝ))
  have HG := mul_le_mul_of_nonneg_right faceEnvelope_gamma_bounds.2
    (by norm_num : (0:ℝ)≤12/5)
  have HC := faceEnvelope_cap_product_lower
  have HL := faceEnvelope_contact_lens_bounds.2
  nlinarith only [hZ,HA,HG,HC,HL]

theorem isolated_Rcap_area_gt_one : 1<2*Real.pi*(1-Real.sqrt (2/3)) := by
  have HC := faceEnvelope_cap_product_lower
  nlinarith only [HC]

#print axioms isolated_quad_area_le_twelve_fifths
#print axioms isolated_quad_Rfree_lt_one
#print axioms isolated_Rcap_area_gt_one
end
end Erdos1084.PaperBCompletion
