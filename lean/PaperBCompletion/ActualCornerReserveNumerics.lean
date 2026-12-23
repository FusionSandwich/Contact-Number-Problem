import PaperBCompletion.ActualArctanLowerNineteen
import PaperBCompletion.ActualFaceEnvelopeConstants
import PaperBCompletion.ActualDenseTrianglePayment

/-! Exact lower base-triangle and good-vertex reserve constants. The actual
eta-payment identity is proved in ActualDenseTrianglePayment; the only
numerical operations here are positive squaring and rational polynomial
comparisons. No scalar-certificate or favorable actual budget is assumed. -/
namespace Erdos1084.PaperBCompletion
open Erdos1084.Chain3D.PaperB
noncomputable section
set_option maxHeartbeats 600000

theorem actual_triangle_base_area_lower :
    6*(6154797086703872/10^16:ℝ)-(3.14159265358979323847:ℝ)≤triangleBaseArea := by
  have HR := faceEnvelope_lensRadius_bounds.1
  have Ht : triangleThreshold=2*lensRadius := lensRadius_double.symm
  unfold triangleBaseArea
  linarith only [HR,Ht,Real.pi_lt_d20]

theorem actual_good_vertex_corner_reserve_lower :
    (2002867499/50000000000:ℝ)≤cornerPayment wheelLossEta := by
  have HS : (1414213562373095048/10^18:ℝ)≤Real.sqrt 2 := by
    nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ)≤2),Real.sqrt_nonneg (2:ℝ)]
  have HX : (14*(1414213562373095048/10^18:ℝ)/65)≤14*Real.sqrt 2/65 := by linarith only [HS]
  have HP := actual_arctan_lower_nineteen (14*(1414213562373095048/10^18:ℝ)/65) (by norm_num)
  have HM := Real.arctan_strictMono.monotone HX
  have HR := faceEnvelope_lensRadius_bounds.2
  have Ht : triangleThreshold=2*lensRadius := lensRadius_double.symm
  have HB : triangleBaseArea≤6*(6154797086703875/10^16:ℝ)-(3.14159265358979323846:ℝ) := by
    unfold triangleBaseArea
    linarith only [HR,Ht,Real.pi_gt_d20]
  have Hnum : (2002867499/50000000000:ℝ)≤2*((14*(1414213562373095048/10^18:ℝ)/65)-(14*(1414213562373095048/10^18:ℝ)/65)^3/3+(14*(1414213562373095048/10^18:ℝ)/65)^5/5-(14*(1414213562373095048/10^18:ℝ)/65)^7/7+(14*(1414213562373095048/10^18:ℝ)/65)^9/9-(14*(1414213562373095048/10^18:ℝ)/65)^11/11+(14*(1414213562373095048/10^18:ℝ)/65)^13/13-(14*(1414213562373095048/10^18:ℝ)/65)^15/15+(14*(1414213562373095048/10^18:ℝ)/65)^17/17-(14*(1414213562373095048/10^18:ℝ)/65)^19/19)-
      (6*(6154797086703875/10^16:ℝ)-(3.14159265358979323846:ℝ)) := by norm_num
  rw [actualDenseTriangle_eta_payment_formula]
  linarith only [Hnum,HP,HM,HB]

#print axioms actual_triangle_base_area_lower
#print axioms actual_good_vertex_corner_reserve_lower
end
end Erdos1084.PaperBCompletion
