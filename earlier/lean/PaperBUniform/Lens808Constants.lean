import PaperBUniform.IntermediateLensClosedForm
import PaperBUniform.IntermediateCapAccounting
import PaperBCompletion.ActualFaceEnvelopeCosine

/-! Rational enclosures for the marked-wheel cap comparison. The
trigonometric bounds use Taylor inequalities already proved in the older
development. Each square-root comparison is checked over the rationals. -/
namespace Erdos1084.PaperBUniform

open Chain3D Chain3D.PaperB PaperBCompletion
noncomputable section
set_option maxHeartbeats 1000000

private theorem lens808_upper (p a b u v M : ℝ)
    (hp0 : 2*(0.808:ℝ)^2-1 ≤ p) (hp1 : p ≤ 1/2)
    (ha : 0 ≤ a) (hapi : a ≤ Real.pi) (hb : 0 ≤ b) (hbpi : b ≤ Real.pi)
    (hu : u^2 ≤ ((1-p)/2)/(1-(0.808:ℝ)^2))
    (hv : 0 ≤ v ∧ (0.808:ℝ)^2*((1-p)/2)/((1-(0.808:ℝ)^2)*((1+p)/2)) ≤ v^2)
    (hca : Real.cos a ≤ u) (hcb : v ≤ Real.cos b) (hM : 4*(a-0.808*b) ≤ M) :
    intermediateLensEndpoint 0.808 p ≤ M := by
  exact intermediate_lens_upper_of_cos_brackets _ _ _ _ _ _ _
    (by norm_num) (by norm_num) hp0 hp1 ha hapi hb hbpi hu hv hca hcb hM

theorem lens808_contact_upper : intermediateLensEndpoint 0.808 (1/2) ≤ 0.10588561 := by
  have hc := faceEnvelope_cos_upper_sixteen 0.55739966 (by norm_num)
  have hd := sparse_cos_lower_fourteen 0.65708943 (by norm_num)
  apply lens808_upper _ 0.55739966 0.65708943 0.848633510004 0.791773399938
  all_goals first
    | norm_num; done
    | linarith only [Real.pi_gt_three]
    | exact hc.trans (by norm_num)
    | exact le_trans (by norm_num) hd

theorem lens808_rim_upper : intermediateLensEndpoint 0.808 (11/27) ≤ 0.03977274 := by
  have hc := faceEnvelope_cos_upper_sixteen 0.39271055 (by norm_num)
  have hd := sparse_cos_lower_fourteen 0.47372199 (by norm_num)
  apply lens808_upper _ 0.39271055 0.47372199 0.923875144943 0.889876477247
  all_goals first
    | norm_num; done
    | linarith only [Real.pi_gt_three]
    | exact hc.trans (by norm_num)
    | exact le_trans (by norm_num) hd

theorem lens808_eligible_upper : intermediateLensEndpoint 0.808 (1/3) ≤ 0.00561829 := by
  have hc := faceEnvelope_cos_upper_sixteen 0.20074865 (by norm_num)
  have hd := sparse_cos_lower_fourteen 0.24671297 (by norm_num)
  apply lens808_upper _ 0.20074865 0.24671297 0.979917570321 0.969720409055
  all_goals first
    | norm_num; done
    | linarith only [Real.pi_gt_three]
    | exact hc.trans (by norm_num)
    | exact le_trans (by norm_num) hd

theorem lens808_other_upper : intermediateLensEndpoint 0.808 (23/72) ≤ 0.00196816 := by
  have hc := faceEnvelope_cos_upper_sixteen 0.14102512 (by norm_num)
  have hd := sparse_cos_lower_fourteen 0.17392708 (by norm_num)
  apply lens808_upper _ 0.14102512 0.17392708 0.990072428096 0.984912775749
  all_goals first
    | norm_num; done
    | linarith only [Real.pi_gt_three]
    | exact hc.trans (by norm_num)
    | exact le_trans (by norm_num) hd

theorem lens808_spoke_upper : intermediateLensEndpoint 0.808 0.48 ≤ 0.08974965 := by
  have hc := faceEnvelope_cos_upper_sixteen 0.52476887 (by norm_num)
  have hd := sparse_cos_lower_fourteen 0.62169735 (by norm_num)
  apply lens808_upper _ 0.52476887 0.62169735 0.865439764827 0.812891062518
  all_goals first
    | norm_num; done
    | linarith only [Real.pi_gt_three]
    | exact hc.trans (by norm_num)
    | exact le_trans (by norm_num) hd
 
end
end Erdos1084.PaperBUniform

