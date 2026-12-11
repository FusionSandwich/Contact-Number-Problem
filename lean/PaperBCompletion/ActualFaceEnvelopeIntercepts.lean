import PaperBCompletion.ActualFaceEnvelopeConstants
import Mathlib.Tactic.IntervalCases

/-! The EIGHT stored PR face-envelope coefficient sets enclose the actual
formulas. These are exact rational comparisons, not table assumptions. -/
namespace Erdos1084.PaperBCompletion
open Erdos1084.Chain3D.PaperB
noncomputable section
set_option maxHeartbeats 600000

def actualFaceAffineIntercept : ℕ→ℝ
  | 4=>-984492403823/1000000000000
  | 5=>-379715500353/250000000000
  | 6=>-2053231599001/1000000000000
  | 7=>-258760119659/100000000000
  | _=>0

def actualFaceCurvedIntercept : ℕ→ℝ
  | 4=>-6075926171/250000000000
  | 5=>-2489266621/7812500000
  | 6=>-153237137573/250000000000
  | 7=>-113408871637/125000000000
  | _=>0

theorem faceEnvelope_cap_product_lower :
    (3.14159265358979323846:ℝ)*(1-816496580927726034/10^18)≤
      Real.pi*(1-Real.sqrt (2/3)) := by
  exact mul_le_mul Real.pi_gt_d20.le
    (sub_le_sub_left faceEnvelope_gamma_bounds.2 1)
    (by norm_num : (0:ℝ)≤1-816496580927726034/10^18) Real.pi_pos.le

theorem faceEnvelope_curved_product_upper :
    actualWholeWalkLensSlope*(2*lensRadius)≤
      (229228166653578/10^15:ℝ)*(2*(6154797086703875/10^16)) := by
  exact mul_le_mul faceEnvelope_lens_slope_bounds.2
    (mul_le_mul_of_nonneg_left faceEnvelope_lensRadius_bounds.2 (by norm_num))
    (by linarith only [faceEnvelope_lensRadius_bounds.1] : 0≤2*lensRadius)
    (by norm_num : (0:ℝ)≤229228166653578/10^15)

theorem faceEnvelope_intercepts_enclose_actual (m : ℕ) (hm4 : 4≤m) (hm7 : m≤7) :
    -((m:ℝ)-2)*Real.pi*(1-Real.sqrt (2/3))+(m:ℝ)*lensClosed (1/2)/2≤
      actualFaceAffineIntercept m ∧
    -((m:ℝ)-2)*Real.pi*(1-Real.sqrt (2/3))+
      actualWholeWalkLensSlope*((m:ℝ)*(2*lensRadius))≤actualFaceCurvedIntercept m := by
  have hmR : (4:ℝ)≤(m:ℝ) := by exact_mod_cast hm4
  have Hcap := mul_le_mul_of_nonneg_left faceEnvelope_cap_product_lower
    (show 0≤(m:ℝ)-2 by linarith only [hmR])
  have Hlens := mul_le_mul_of_nonneg_left faceEnvelope_contact_lens_bounds.2 (Nat.cast_nonneg m : (0:ℝ)≤m)
  have Hcurved := mul_le_mul_of_nonneg_left faceEnvelope_curved_product_upper (Nat.cast_nonneg m : (0:ℝ)≤m)
  have HnumA : -((m:ℝ)-2)*
        ((3.14159265358979323846:ℝ)*(1-816496580927726034/10^18))+
        (m:ℝ)*(2*(3.14159265358979323847:ℝ)/3-
          4*(816496580927726032/10^18)*(6154797086703872/10^16))/2≤
      actualFaceAffineIntercept m := by
    interval_cases m <;> norm_num [actualFaceAffineIntercept]
  have HnumC : -((m:ℝ)-2)*
        ((3.14159265358979323846:ℝ)*(1-816496580927726034/10^18))+
        (m:ℝ)*((229228166653578/10^15:ℝ)*(2*(6154797086703875/10^16)))≤
      actualFaceCurvedIntercept m := by
    interval_cases m <;> norm_num [actualFaceCurvedIntercept]
  constructor <;> nlinarith only [Hcap,Hlens,Hcurved,HnumA,HnumC]

#print axioms faceEnvelope_cap_product_lower
#print axioms faceEnvelope_curved_product_upper
#print axioms faceEnvelope_intercepts_enclose_actual
end
end Erdos1084.PaperBCompletion
