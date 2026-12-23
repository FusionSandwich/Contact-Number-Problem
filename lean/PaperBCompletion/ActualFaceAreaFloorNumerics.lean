import PaperBCompletion.ActualFaceEnvelopeIntercepts

/-! Exact lower bounds matching the recovered PR face-area floors. The
long-walk floors use the STRONG coarse free-area inequality, not only
(m-2) times the triangle base area. -/
namespace Erdos1084.PaperBCompletion
open Erdos1084.Chain3D.PaperB
noncomputable section
set_option maxHeartbeats 600000

def actualFaceAreaFloor : ℕ→ℝ
  | 4=>1236773283/1000000000
  | 5=>930109223/500000000
  | 6=>251468487/100000000
  | 7=>1584575647/500000000
  | _=>0

theorem faceAreaFloor_quad_numerical :
    (1236773283/1000000000:ℝ)≤
      2*(Real.arccos (1/9)+2*Real.arccos (1/Real.sqrt 6)-Real.pi) := by
  have HC0 := sparse_cos_lower_fourteen (14594553123/10^10:ℝ) (by norm_num)
  have Hnum0 : (1/9:ℝ)≤
      1-(14594553123/10^10:ℝ)^2/2+(14594553123/10^10:ℝ)^4/24-
      (14594553123/10^10:ℝ)^6/720+(14594553123/10^10:ℝ)^8/40320-
      (14594553123/10^10:ℝ)^10/3628800+(14594553123/10^10:ℝ)^12/479001600-
      (14594553123/10^10:ℝ)^14/87178291200 := by norm_num
  have HA0 := Real.arccos_le_arccos (Hnum0.trans HC0)
  rw [Real.arccos_cos (by norm_num) (by linarith [Real.pi_gt_d20])] at HA0
  have HSpos : 0<Real.sqrt (6:ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have HS : (244948974278317/10^14:ℝ)≤Real.sqrt 6 := by
    nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ)≤6),Real.sqrt_nonneg (6:ℝ)]
  have Hrec : 1/Real.sqrt (6:ℝ)≤(40824829046387/10^14:ℝ) := by
    apply (div_le_iff₀ HSpos).mpr
    nlinarith only [HS]
  have HC1 := sparse_cos_lower_fourteen (11502619915/10^10:ℝ) (by norm_num)
  have Hnum1 : (40824829046387/10^14:ℝ)≤
      1-(11502619915/10^10:ℝ)^2/2+(11502619915/10^10:ℝ)^4/24-
      (11502619915/10^10:ℝ)^6/720+(11502619915/10^10:ℝ)^8/40320-
      (11502619915/10^10:ℝ)^10/3628800+(11502619915/10^10:ℝ)^12/479001600-
      (11502619915/10^10:ℝ)^14/87178291200 := by norm_num
  have HA1 := Real.arccos_le_arccos (Hrec.trans (Hnum1.trans HC1))
  rw [Real.arccos_cos (by norm_num) (by linarith [Real.pi_gt_d20])] at HA1
  nlinarith only [HA0,HA1,Real.pi_lt_d20]

theorem faceAreaFloor_long_numerical (m : ℕ) (hm5 : 5≤m) (hm7 : m≤7) :
    (816496580927726034/10^18:ℝ)*actualFaceAreaFloor m≤
      ((m:ℝ)-2)*((3.14159265358979323846:ℝ)*(1-816496580927726034/10^18))-
        (m:ℝ)*(2*(3.14159265358979323847:ℝ)/3-
          4*(816496580927726032/10^18)*(6154797086703872/10^16))/2 := by
  interval_cases m <;> norm_num [actualFaceAreaFloor]

#print axioms faceAreaFloor_quad_numerical
#print axioms faceAreaFloor_long_numerical
end
end Erdos1084.PaperBCompletion
