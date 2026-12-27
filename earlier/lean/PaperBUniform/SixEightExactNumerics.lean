import PaperBUniform.SixEightNumerics
import PaperBUniform.SevenPairCensus

/-! The lens, erosion and credit estimates for the eight exact short pairs.
Each of the two selected triples contributes a correction of 0.01635. -/
namespace Erdos1084.PaperBUniform

open MeasureTheory Set Chain3D Chain3D.PaperB PaperBCompletion

noncomputable section

private theorem exactEightLens_upper (p a b u v M : ℝ)
    (hp0 : 2*(0.779:ℝ)^2-1 ≤ p) (hp1 : p ≤ 1/2)
    (ha : 0 ≤ a) (hapi : a ≤ Real.pi) (hb : 0 ≤ b) (hbpi : b ≤ Real.pi)
    (hu : u^2 ≤ ((1-p)/2)/(1-(0.779:ℝ)^2))
    (hv : 0 ≤ v ∧ (0.779:ℝ)^2*((1-p)/2)/((1-(0.779:ℝ)^2)*((1+p)/2)) ≤ v^2)
    (hca : Real.cos a ≤ u) (hcb : v ≤ Real.cos b) (hM : 4*(a-0.779*b) ≤ M) :
    intermediateLensEndpoint 0.779 p ≤ M := by
  rw [intermediate_lens_closed_form_sqrt _ _ (by norm_num) (by norm_num) hp0 hp1]
  have Ha := Real.arccos_le_arccos (hca.trans (Real.le_sqrt_of_sq_le hu))
  have Hb := Real.arccos_le_arccos ((Real.sqrt_le_iff.mpr hv).trans hcb)
  rw [Real.arccos_cos ha hapi] at Ha
  rw [Real.arccos_cos hb hbpi] at Hb
  linarith only [Ha,Hb,hM]

theorem exactEightLens_half : intermediateLensEndpoint 0.779 (1/2) ≤ 0.1890589 := by
  have hc := faceEnvelope_cos_upper_sixteen 0.6477927 (by norm_num)
  have hd := sparse_cos_lower_fourteen 0.770896 (by norm_num)
  apply exactEightLens_upper _ 0.6477927 0.770896 0.7974177406 0.7172866030
  all_goals first
    | norm_num; done
    | linarith only [Real.pi_gt_three]
    | exact hc.trans (by norm_num)
    | exact le_trans (by norm_num) hd

theorem exactEightLens_third : intermediateLensEndpoint 0.779 (1/3) ≤ 0.0508262 := by
  have hc := faceEnvelope_cos_upper_sixteen 0.4007244 (by norm_num)
  have hd := sparse_cos_lower_fourteen 0.4980974 (by norm_num)
  apply exactEightLens_upper _ 0.4007244 0.4980974 0.9207786944 0.8784930884
  all_goals first
    | norm_num; done
    | linarith only [Real.pi_gt_three]
    | exact hc.trans (by norm_num)
    | exact le_trans (by norm_num) hd

theorem exactEightLens_low : intermediateLensEndpoint 0.779 (23/72) ≤ 0.0422608 := by
  have hc := faceEnvelope_cos_upper_sixteen 0.3755101 (by norm_num)
  have hd := sparse_cos_lower_fourteen 0.4684787 (by norm_num)
  apply exactEightLens_upper _ 0.3755101 0.4684787 0.9303206974 0.8922562201
  all_goals first
    | norm_num; done
    | linarith only [Real.pi_gt_three]
    | exact hc.trans (by norm_num)
    | exact le_trans (by norm_num) hd

private theorem exactEightEpsilon_trig :
    (0.97771279 : ℝ) ≤ Real.cos (intermediateEpsilon 0.779) ∧
    (0.20994670 : ℝ) ≤ Real.sin (intermediateEpsilon 0.779) := by
  let a := Real.sqrt (1 - (100000 / 158731 : ℝ)^2)
  let b := Real.sqrt (1 - (0.779 : ℝ)^2)
  have ha : (0.7765978 : ℝ) ≤ a := Real.le_sqrt_of_sq_le (by norm_num)
  have hb0 : (0.62702392 : ℝ) ≤ b := Real.le_sqrt_of_sq_le (by norm_num)
  have hb1 : b ≤ (0.62702393 : ℝ) := Real.sqrt_le_iff.mpr (by norm_num)
  have hab := mul_le_mul ha hb0 (by norm_num) (by positivity : 0 ≤ a)
  unfold intermediateEpsilon
  constructor
  · rw [Real.cos_sub, Real.cos_arccos (by norm_num) (by norm_num),
      Real.cos_arccos (by norm_num) (by norm_num), Real.sin_arccos, Real.sin_arccos]
    change (0.97771279 : ℝ) ≤ (100000 / 158731) * 0.779 + a * b
    linarith only [hab]
  · rw [Real.sin_sub, Real.cos_arccos (by norm_num) (by norm_num),
      Real.cos_arccos (by norm_num) (by norm_num), Real.sin_arccos, Real.sin_arccos]
    change (0.20994670 : ℝ) ≤ a * 0.779 - (100000 / 158731) * b
    linarith only [ha,hb1]

private theorem exactEightEpsilon_bounds :
    0 ≤ intermediateEpsilon 0.779 ∧ intermediateEpsilon 0.779 ≤ Real.pi / 2 := by
  have h₁ := Real.arccos_le_arccos (show (100000/158731:ℝ) ≤ 0.779 by norm_num)
  have h₂ := Real.arccos_le_pi_div_two.mpr (by norm_num : (0 : ℝ) ≤ 100000/158731)
  unfold intermediateEpsilon
  constructor <;> linarith [Real.arccos_nonneg (0.779:ℝ)]

private theorem exactEightEpsilon_threshold : holeThreshold (intermediateEpsilon 0.779) ≤ 12 := by
  unfold holeThreshold
  have H := mul_le_mul_of_nonneg_left (sub_le_sub_left exactEightEpsilon_trig.1 1)
    (by positivity : 0 ≤ 2*Real.pi)
  linarith only [H,Real.pi_lt_d20]

private theorem exactEight_endpoint_hole (G S W : ℝ) (hG : 0 ≤ G) (hS : 0 ≤ S) (hW : 0 ≤ W)
    (hGpi : G ≤ 2*3.14159) (hroot : S^2 ≤ G*(4*3.14159-G))
    (hcheck : 2*3.14160-(2*3.14159-G)*0.97771279-S*0.20994670 ≤ W) :
    holePhi (intermediateEpsilon 0.779) G ≤ W := by
  have hpi0 : (3.14159 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_d20]
  have hpi1 : Real.pi ≤ 3.14160 := by linarith [Real.pi_lt_d20]
  have hS' : S ≤ sphericalPerimeterProfile (4*Real.pi) G := by
    unfold sphericalPerimeterProfile
    apply Real.le_sqrt_of_sq_le
    apply hroot.trans
    gcongr
  have hcos := mul_le_mul (show 2*3.14159-G ≤ 2*Real.pi-G by linarith)
    exactEightEpsilon_trig.1 (by linarith) (by linarith : 0 ≤ 2*Real.pi-G)
  have hsin := mul_le_mul hS' exactEightEpsilon_trig.2 (by norm_num) (hS.trans hS')
  unfold holePhi
  split_ifs
  · exact hW
  · unfold holeBranch
    linarith only [hpi1,hcos,hsin,hcheck]

theorem exactEight_area_from_free_bound (hInner : GeneralSphericalInnerIsoperimetry)
    (X : Finset Pt) (o : Pt) (j : ℝ) (hj0 : 0 ≤ j) (hj2 : j ≤ 2)
    (hfree : solidAngle.real (intermediateFree X o 0.779) ≤
      (12*0.779-8)*Real.pi+8*0.1890589+j*0.0508262+(2-j)*0.0422608-2*0.01635) :
    actualContactArea X o ≤ 6*1.89035+j*0.01364 := by
  let t := j/2
  let G := (1-t)*5.799170+t*5.816301
  let base := (12*0.779-8)*Real.pi+8*0.1890589-2*0.01635
  have ht0 : 0 ≤ t := by unfold t; positivity
  have ht1 : t ≤ 1 := by unfold t; linarith only [hj2]
  have h0 : base + 2*0.0422608 ≤ 5.799170 := by dsimp [base]; linarith only [Real.pi_lt_d20]
  have h2 : base + 2*0.0508262 ≤ 5.816301 := by dsimp [base]; linarith only [Real.pi_lt_d20]
  have hG : solidAngle.real (intermediateFree X o 0.779) ≤ G := by
    calc
      _ ≤ _ := hfree
      _ = (1-t)*(base+2*0.0422608)+t*(base+2*0.0508262) := by dsimp [base,t]; ring
      _ ≤ G := add_le_add (mul_le_mul_of_nonneg_left h0 (sub_nonneg.mpr ht1))
        (mul_le_mul_of_nonneg_left h2 ht0)
  have hG12 : G ≤ 12 := by unfold G; linarith only [ht1]
  have h12 : (12:ℝ) < 4*Real.pi := by linarith only [Real.pi_gt_three]
  have hm := holePhi_monotone _ 12 exactEightEpsilon_bounds.1 exactEightEpsilon_bounds.2
    exactEightEpsilon_threshold h12 ⟨ENNReal.toReal_nonneg,hG.trans hG12⟩
    ⟨ENNReal.toReal_nonneg.trans hG,hG12⟩ hG
  have hA := physical_area_from_intermediate_free hInner X o 0.779 (by norm_num)
    ((hG.trans hG12).trans_lt h12)
  have hW0 := exactEight_endpoint_hole 5.799170 6.264509 4.494766
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hW2 := exactEight_endpoint_hole 5.816301 6.265809 4.511242
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have H := pair_paid_scalar_two_endpoints (intermediateEpsilon 0.779) (158731/100000)
    5.799170 5.816301 0.01364 (6*1.89035) 12 2 exactEightEpsilon_bounds.1
    exactEightEpsilon_bounds.2 exactEightEpsilon_threshold h12 (by norm_num [Set.mem_Icc])
    (by norm_num [Set.mem_Icc])
    ((mul_le_mul_of_nonneg_left hW0 (sq_nonneg _)).trans (by norm_num))
    ((mul_le_mul_of_nonneg_left hW2 (sq_nonneg _)).trans (by norm_num)) (by norm_num) j hj0 hj2
  exact (hA.trans (mul_le_mul_of_nonneg_left hm (sq_nonneg _))).trans H

#print axioms exactEightLens_half
#print axioms exactEightLens_third
#print axioms exactEightLens_low
#print axioms exactEight_area_from_free_bound

end
end Erdos1084.PaperBUniform
