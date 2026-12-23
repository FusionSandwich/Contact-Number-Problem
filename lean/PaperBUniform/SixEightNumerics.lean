import PaperBUniform.IntermediateLensClosedForm
import PaperBUniform.IntermediateCapAccounting
import PaperBCompletion.ActualFaceEnvelopeCosine
import Chain3D.PaperBHubIncome

/-! Rational lens, disk and erosion bounds for the distorted eight-edge
case. The three intervals use a single selected distorted short pair. -/
namespace Erdos1084.PaperBUniform
open Set Chain3D Chain3D.PaperB PaperBCompletion
noncomputable section
set_option maxHeartbeats 1000000

private theorem eightLens_upper (p a b u v M : ℝ)
    (hp0 : 2*(0.7906:ℝ)^2-1 ≤ p) (hp1 : p ≤ 1/2)
    (ha : 0 ≤ a) (hapi : a ≤ Real.pi) (hb : 0 ≤ b) (hbpi : b ≤ Real.pi)
    (hu : u^2 ≤ ((1-p)/2)/(1-(0.7906:ℝ)^2))
    (hv : 0 ≤ v ∧ (0.7906:ℝ)^2*((1-p)/2)/((1-(0.7906:ℝ)^2)*((1+p)/2)) ≤ v^2)
    (hca : Real.cos a ≤ u) (hcb : v ≤ Real.cos b) (hM : 4*(a-0.7906*b) ≤ M) :
    intermediateLensEndpoint 0.7906 p ≤ M := by
  rw [intermediate_lens_closed_form_sqrt _ _ (by norm_num) (by norm_num) hp0 hp1]
  have Ha := Real.arccos_le_arccos (hca.trans (Real.le_sqrt_of_sq_le hu))
  have Hb := Real.arccos_le_arccos ((Real.sqrt_le_iff.mpr hv).trans hcb)
  rw [Real.arccos_cos ha hapi] at Ha
  rw [Real.arccos_cos hb hbpi] at Hb
  linarith only [Ha,Hb,hM]

theorem eightLens_half : intermediateLensEndpoint 0.7906 (1/2) ≤ 0.154239 := by
  have hc := faceEnvelope_cos_upper_sixteen 0.615390 (by norm_num)
  have hd := sparse_cos_lower_fourteen 0.729611 (by norm_num)
  apply eightLens_upper _ 0.615390 0.729611 0.8165488023 0.7454333268
  all_goals first
    | norm_num; done
    | linarith only [Real.pi_gt_three]
    | exact hc.trans (by norm_num)
    | exact le_trans (by norm_num) hd

theorem eightLens_first : intermediateLensEndpoint 0.7906 (493/1000) ≤ 0.147696 := by
  have hc := faceEnvelope_cos_upper_sixteen 0.605453 (by norm_num)
  have hd := sparse_cos_lower_fourteen 0.719111 (by norm_num)
  apply eightLens_upper _ 0.605453 0.719111 0.8222447879 0.7523910224
  all_goals first
    | norm_num; done
    | linarith only [Real.pi_gt_three]
    | exact hc.trans (by norm_num)
    | exact le_trans (by norm_num) hd

theorem eightLens_second : intermediateLensEndpoint 0.7906 (47/100) ≤ 0.126954 := by
  have hc := faceEnvelope_cos_upper_sixteen 0.572244 (by norm_num)
  have hd := sparse_cos_lower_fourteen 0.683665 (by norm_num)
  apply eightLens_upper _ 0.572244 0.683665 0.8406884062 0.7752624443
  all_goals first
    | norm_num; done
    | linarith only [Real.pi_gt_three]
    | exact hc.trans (by norm_num)
    | exact le_trans (by norm_num) hd

theorem eightLens_third : intermediateLensEndpoint 0.7906 (1/3) ≤ 0.029461 := by
  have hc := faceEnvelope_cos_upper_sixteen 0.339656 (by norm_num)
  have hd := sparse_cos_lower_fourteen 0.420302 (by norm_num)
  apply eightLens_upper _ 0.339656 0.420302 0.9428695845 0.9129654353
  all_goals first
    | norm_num; done
    | linarith only [Real.pi_gt_three]
    | exact hc.trans (by norm_num)
    | exact le_trans (by norm_num) hd

theorem eightLens_low : intermediateLensEndpoint 0.7906 (23/72) ≤ 0.022417 := by
  have hc := faceEnvelope_cos_upper_sixteen 0.308993 (by norm_num)
  have hd := sparse_cos_lower_fourteen 0.383745 (by norm_num)
  apply eightLens_upper _ 0.308993 0.383745 0.9526405268 0.9272686706
  all_goals first
    | norm_num; done
    | linarith only [Real.pi_gt_three]
    | exact hc.trans (by norm_num)
    | exact le_trans (by norm_num) hd

theorem eightEpsilon_bounds :
    0 ≤ intermediateEpsilon 0.7906 ∧ intermediateEpsilon 0.7906 ≤ Real.pi / 2 := by
  have h₁ := Real.arccos_le_arccos (show (100000 / 158731 : ℝ) ≤ 0.7906 by norm_num)
  have h₂ := Real.arccos_le_pi_div_two.mpr (by norm_num : (0 : ℝ) ≤ 100000 / 158731)
  unfold intermediateEpsilon
  constructor <;> linarith [Real.arccos_nonneg (0.7906 : ℝ)]

private theorem eightEpsilon_trig :
    (0.9736117 : ℝ) ≤ Real.cos (intermediateEpsilon 0.7906) ∧
    (0.2282104 : ℝ) ≤ Real.sin (intermediateEpsilon 0.7906) := by
  let a := Real.sqrt (1 - (100000 / 158731 : ℝ)^2)
  let b := Real.sqrt (1 - (0.7906 : ℝ)^2)
  have ha : (0.7765978 : ℝ) ≤ a := Real.le_sqrt_of_sq_le (by norm_num)
  have hb0 : (0.61233294 : ℝ) ≤ b := Real.le_sqrt_of_sq_le (by norm_num)
  have hb1 : b ≤ (0.61233296 : ℝ) := Real.sqrt_le_iff.mpr (by norm_num)
  have hab := mul_le_mul ha hb0 (by norm_num) (by positivity : 0 ≤ a)
  unfold intermediateEpsilon
  constructor
  · rw [Real.cos_sub, Real.cos_arccos (by norm_num) (by norm_num),
      Real.cos_arccos (by norm_num) (by norm_num), Real.sin_arccos, Real.sin_arccos]
    change (0.9736117 : ℝ) ≤ (100000 / 158731) * 0.7906 + a * b
    linarith only [hab]
  · rw [Real.sin_sub, Real.cos_arccos (by norm_num) (by norm_num),
      Real.cos_arccos (by norm_num) (by norm_num), Real.sin_arccos, Real.sin_arccos]
    change (0.2282104 : ℝ) ≤ a * 0.7906 - (100000 / 158731) * b
    linarith only [ha,hb1]

theorem eightEpsilon_threshold : holeThreshold (intermediateEpsilon 0.7906) ≤ 12 := by
  unfold holeThreshold
  have H := mul_le_mul_of_nonneg_left (sub_le_sub_left eightEpsilon_trig.1 1)
    (by positivity : 0 ≤ 2*Real.pi)
  linarith only [H,Real.pi_lt_d20]

theorem eight_endpoint_hole (G S W : ℝ) (hG : 0 ≤ G) (hS : 0 ≤ S) (hW : 0 ≤ W)
    (hGpi : G ≤ 2*3.14159) (hroot : S^2 ≤ G*(4*3.14159-G))
    (hcheck : 2*3.14160-(2*3.14159-G)*0.9736117-S*0.2282104 ≤ W) :
    holePhi (intermediateEpsilon 0.7906) G ≤ W := by
  have hpi0 : (3.14159 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_d20]
  have hpi1 : Real.pi ≤ 3.14160 := by linarith [Real.pi_lt_d20]
  have hS' : S ≤ sphericalPerimeterProfile (4*Real.pi) G := by
    unfold sphericalPerimeterProfile
    apply Real.le_sqrt_of_sq_le
    apply hroot.trans
    gcongr
  have hcos := mul_le_mul (show 2*3.14159-G ≤ 2*Real.pi-G by linarith)
    eightEpsilon_trig.1 (by linarith) (by linarith : 0 ≤ 2*Real.pi-G)
  have hsin := mul_le_mul hS' eightEpsilon_trig.2 (by norm_num) (hS.trans hS')
  unfold holePhi
  split_ifs
  · exact hW
  · unfold holeBranch
    linarith only [hpi1,hcos,hsin,hcheck]

theorem eightDisk_first : (0.187 : ℝ) ≤ physicalDiskArea (Real.sqrt 1.014) :=
  physicalDiskArea_floor 1.014 1.0069757 2.130114 0.988178028157 0.187
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

theorem eightDisk_second : (0.1565 : ℝ) ≤ physicalDiskArea (Real.sqrt 1.06) :=
  physicalDiskArea_floor 1.06 1.0295631 2.1136429 0.990104652445 0.1565
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

theorem eightEligibleDisk :
    (0.01364 : ℝ) ≤ (158731 / 100000 : ℝ)^2 * Real.pi * (1 - physicalDiskCos (7 / 6)) := by
  have hs : Real.sqrt ((4 - (7/6 : ℝ)^2) * ((158731/100000 : ℝ)^2 - 1)) ≤ 2.00248137 :=
    Real.sqrt_le_iff.mpr (by norm_num)
  have hp : (3.14159 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_d20]
  let C : ℝ := 1 - (7/6 + 2.00248137) / (2 * (158731/100000 : ℝ))
  have hC : C ≤ 1 - physicalDiskCos (7 / 6) := by unfold C physicalDiskCos; gcongr
  have H := mul_le_mul_of_nonneg_left (mul_le_mul hp hC (by norm_num [C]) Real.pi_pos.le)
    (sq_nonneg (158731 / 100000 : ℝ))
  calc
    _ ≤ (158731 / 100000 : ℝ)^2 * (3.14159 * C) := by norm_num [C]
    _ ≤ _ := by convert H using 1; ring

#print axioms eightLens_half
#print axioms eightLens_first
#print axioms eightLens_second
#print axioms eightLens_third
#print axioms eightLens_low
#print axioms eight_endpoint_hole
#print axioms eightDisk_first
#print axioms eightDisk_second
#print axioms eightEligibleDisk
end
end Erdos1084.PaperBUniform
