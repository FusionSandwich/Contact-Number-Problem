import PaperBCompletion.ActualFaceEnvelopeCosine
import PaperBCompletion.ActualWholeWalkLensPerimeter

/-! Tight exact enclosures for the actual constants of the RECOVERED face
envelopes. All decimal endpoints below denote rational numbers. -/
namespace Erdos1084.PaperBCompletion
open Erdos1084.Chain3D.PaperB
noncomputable section
set_option maxHeartbeats 600000

theorem faceEnvelope_gamma_bounds :
    (816496580927726032/10^18 : ℝ)≤Real.sqrt (2/3) ∧
      Real.sqrt (2/3)≤(816496580927726034/10^18 : ℝ) := by
  have HS := Real.sq_sqrt (by norm_num : (0:ℝ)≤2/3)
  have HN := Real.sqrt_nonneg (2/3:ℝ)
  constructor <;> nlinarith only [HS,HN]

theorem faceEnvelope_lensRadius_bounds :
    (6154797086703872/10^16 : ℝ)≤lensRadius ∧
      lensRadius≤(6154797086703875/10^16 : ℝ) := by
  constructor
  · have H := sparse_cos_lower_fourteen (6154797086703872/10^16:ℝ) (by norm_num)
    have Hnum : (816496580927726034/10^18 : ℝ)≤
        1-(6154797086703872/10^16:ℝ)^2/2+(6154797086703872/10^16:ℝ)^4/24-
        (6154797086703872/10^16:ℝ)^6/720+(6154797086703872/10^16:ℝ)^8/40320-
        (6154797086703872/10^16:ℝ)^10/3628800+
        (6154797086703872/10^16:ℝ)^12/479001600-
        (6154797086703872/10^16:ℝ)^14/87178291200 := by norm_num
    have HA := Real.arccos_le_arccos (faceEnvelope_gamma_bounds.2.trans (Hnum.trans H))
    rw [Real.arccos_cos (by norm_num) (by linarith [Real.pi_gt_d20])] at HA
    exact HA
  · have H := faceEnvelope_cos_upper_sixteen (6154797086703875/10^16:ℝ) (by norm_num)
    have Hnum :
        1-(6154797086703875/10^16:ℝ)^2/2+(6154797086703875/10^16:ℝ)^4/24-
        (6154797086703875/10^16:ℝ)^6/720+(6154797086703875/10^16:ℝ)^8/40320-
        (6154797086703875/10^16:ℝ)^10/3628800+
        (6154797086703875/10^16:ℝ)^12/479001600-
        (6154797086703875/10^16:ℝ)^14/87178291200+
        (6154797086703875/10^16:ℝ)^16/20922789888000≤
          (816496580927726032/10^18 : ℝ) := by norm_num
    have HA := Real.arccos_le_arccos ((H.trans Hnum).trans faceEnvelope_gamma_bounds.1)
    rw [Real.arccos_cos (by norm_num) (by linarith [Real.pi_gt_d20])] at HA
    exact HA

theorem faceEnvelope_contact_lens_bounds :
    2*(3.14159265358979323846:ℝ)/3-
      4*(816496580927726034/10^18)*(6154797086703875/10^16)≤lensClosed (1/2) ∧
    lensClosed (1/2)≤2*(3.14159265358979323847:ℝ)/3-
      4*(816496580927726032/10^18)*(6154797086703872/10^16) := by
  have HG := faceEnvelope_gamma_bounds
  have HR := faceEnvelope_lensRadius_bounds
  have HL := mul_le_mul HG.1 HR.1 (by norm_num : (0:ℝ)≤6154797086703872/10^16)
    (Real.sqrt_nonneg (2/3:ℝ))
  have HU := mul_le_mul HG.2 HR.2 (by linarith only [HR.1] : 0≤lensRadius)
    (by norm_num : (0:ℝ)≤816496580927726034/10^18)
  rw [sparse_contact_lens_formula]
  constructor <;> nlinarith only [HL,HU,Real.pi_gt_d20,Real.pi_lt_d20]

theorem faceEnvelope_lens_slope_bounds :
    (229228166653573/10^15 : ℝ)≤actualWholeWalkLensSlope ∧
      actualWholeWalkLensSlope≤(229228166653578/10^15 : ℝ) := by
  have HR := faceEnvelope_lensRadius_bounds
  have HL := faceEnvelope_contact_lens_bounds
  have HD : 0<2*(2*lensRadius-Real.pi/3) := by
    linarith only [HR.1,Real.pi_lt_d20]
  have HE : actualWholeWalkLensSlope*(2*(2*lensRadius-Real.pi/3))=lensClosed (1/2) := by
    unfold actualWholeWalkLensSlope
    have Hne : 2*lensRadius-Real.pi/3≠0 := by linarith only [HD]
    calc
      _=(lensClosed (1/2)/(2*lensRadius-Real.pi/3))*(2*lensRadius-Real.pi/3) := by ring
      _=lensClosed (1/2) := div_mul_cancel₀ _ Hne
  constructor
  · apply (mul_le_mul_iff_of_pos_right HD).mp
    rw [HE]
    have HC : (229228166653573/10^15 : ℝ)*
        (2*(2*(6154797086703875/10^16)-(3.14159265358979323846:ℝ)/3))≤
        2*(3.14159265358979323846:ℝ)/3-
          4*(816496580927726034/10^18)*(6154797086703875/10^16) := by norm_num
    nlinarith only [HC,HL.1,HR.2,Real.pi_gt_d20]
  · apply (mul_le_mul_iff_of_pos_right HD).mp
    rw [HE]
    have HC : 2*(3.14159265358979323847:ℝ)/3-
        4*(816496580927726032/10^18)*(6154797086703872/10^16)≤
        (229228166653578/10^15 : ℝ)*
          (2*(2*(6154797086703872/10^16)-(3.14159265358979323847:ℝ)/3)) := by norm_num
    nlinarith only [HL.2,HC,HR.1,Real.pi_lt_d20]

#print axioms faceEnvelope_gamma_bounds
#print axioms faceEnvelope_lensRadius_bounds
#print axioms faceEnvelope_contact_lens_bounds
#print axioms faceEnvelope_lens_slope_bounds
end
end Erdos1084.PaperBCompletion
