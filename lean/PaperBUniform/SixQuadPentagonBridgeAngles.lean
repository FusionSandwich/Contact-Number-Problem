import Mathlib.Analysis.Real.Pi.Bounds
import PaperBUniform.FourWheelTurns
import PaperBCompletion.ActualFaceEnvelopeCosine
import PaperBCompletion.TriangleArea

/-! Locate the bridge bearing on the complementary arc of three short
corners. Both intermediate rim bearings are far enough away to give
the physical `-0.15` lens enclosure. -/
namespace Erdos1084.PaperBUniform

open Set PaperBCompletion

noncomputable section

private theorem cos_two_pi_sub (x : ℝ) : Real.cos (2*Real.pi-x) = Real.cos x := by
  rw [Real.cos_sub,Real.cos_two_pi,Real.sin_two_pi,one_mul,zero_mul,add_zero]

theorem short_corner_arccos_upper : Real.arccos (1/9:ℝ) ≤ 1.4595 := by
  have H : Real.cos (1.4595:ℝ) ≤ 1/9 :=
    (faceEnvelope_cos_upper_sixteen _ (by norm_num)).trans (by norm_num)
  have h := Real.arccos_le_arccos H
  rwa [Real.arccos_cos (by norm_num) (by linarith only [Real.pi_gt_three])] at h

theorem equilateral_bearing_arccos_upper : Real.arccos (1/3:ℝ) ≤ 1.231 := by
  have H : Real.cos (1.231:ℝ) ≤ 1/3 :=
    (faceEnvelope_cos_upper_sixteen _ (by norm_num)).trans (by norm_num)
  have h := Real.arccos_le_arccos H
  rwa [Real.arccos_cos (by norm_num) (by linarith only [Real.pi_gt_three])] at h

theorem exact_bridge_bearing_arccos_upper : Real.arccos (2/5:ℝ) ≤ 1.160 := by
  have H : Real.cos (1.160:ℝ) ≤ 2/5 :=
    (faceEnvelope_cos_upper_sixteen _ (by norm_num)).trans (by norm_num)
  have h := Real.arccos_le_arccos H
  rwa [Real.arccos_cos (by norm_num) (by linarith only [Real.pi_gt_three])] at h

private theorem bearing_den_le_arithmetic_mean {x y : ℝ}
    (hx : 0 ≤ 1-x^2) (hy : 0 ≤ 1-y^2) :
    triangleAngleDen x y ≤ 1-(x^2+y^2)/2 := by
  unfold triangleAngleDen
  rw [←Real.sqrt_mul hx]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by linarith only [hx,hy],?_⟩
  nlinarith only [sq_nonneg (x^2-y^2)]

theorem exact_rim_bearing_cos_lower {x y : ℝ}
    (hx : x ∈ Icc (1/3:ℝ) (1/2)) (hy : y ∈ Icc (1/3:ℝ) (1/2)) :
    (1/3:ℝ) ≤ triangleAngleCos (1/2) x y := by
  have hx0 : 0 ≤ x := by linarith only [hx.1]
  have hy0 : 0 ≤ y := by linarith only [hy.1]
  have hxSq := pow_le_pow_left₀ hx0 hx.2 2
  have hySq := pow_le_pow_left₀ hy0 hy.2 2
  have hMean := bearing_den_le_arithmetic_mean
    (by nlinarith only [hxSq] : 0 ≤ 1-x^2) (by nlinarith only [hySq] : 0 ≤ 1-y^2)
  have hD := triangle_angle_den_pos x y hx.1 hx.2 hy.1 hy.2
  have hProd := mul_le_mul hx.2 hy.2 hy0 (by norm_num : (0:ℝ) ≤ 1/2)
  apply (le_div_iff₀ hD).mpr
  nlinarith only [hMean,hProd,sq_nonneg (x-y)]

theorem exact_bridge_bearing_cos_lower {h z : ℝ}
    (hh : h ∈ Icc (1/3:ℝ) (1/2)) (hz : -1 < z ∧ z ≤ 1/3) :
    (2/5:ℝ) ≤ triangleAngleCos (1/2) h z := by
  have hh0 : 0 ≤ h := by linarith only [hh.1]
  have hhSq := pow_le_pow_left₀ hh0 hh.2 2
  have hhRad : 0 < 1-h^2 := by nlinarith only [hhSq]
  have hzRad : 0 < 1-z^2 := by
    have H := mul_pos (show 0 < 1-z by linarith only [hz.2])
      (show 0 < 1+z by linarith only [hz.1])
    nlinarith only [H]
  have hMean := bearing_den_le_arithmetic_mean hhRad.le hzRad.le
  have hProd : h*z ≤ (1/6:ℝ) := by
    have H := mul_le_mul_of_nonneg_left hz.2 hh0
    linarith only [H,hh.2]
  have hD : 0 < triangleAngleDen h z := mul_pos (Real.sqrt_pos.mpr hhRad) (Real.sqrt_pos.mpr hzRad)
  apply (le_div_iff₀ hD).mpr
  nlinarith only [hMean,hProd,sq_nonneg (h-z)]

/-- Bearings (0,a,a+b,a+b+c) are in the order of the three short
corners. A bearing close to both endpoints belongs to the shorter,
complementary arc. The returned lengths add to that arc. -/
theorem quad_pentagon_bridge_complementary_angles {a b c d : ℝ}
    (ha : Real.pi/3 < a ∧ a ≤ 1.4595) (hb : Real.pi/3 < b ∧ b ≤ 1.4595)
    (hc : Real.pi/3 < c ∧ c ≤ 1.4595)
    (hd : -2*Real.pi ≤ d ∧ d ≤ 2*Real.pi)
    (hFirst : (0.176:ℝ) ≤ Real.cos d) (hLast : (0.176:ℝ) ≤ Real.cos (d-(a+b+c))) :
    let S := a+b+c
    let t := minorBearingTurn d
    0 < -t ∧ -t ≤ 1.394 ∧ 0 < 2*Real.pi-S+t ∧ 2*Real.pi-S+t ≤ 1.394 ∧
      Real.cos (d-a) ≤ -(0.3886:ℝ) ∧ Real.cos (d-(a+b)) ≤ -(0.3886:ℝ) := by
  let S := a+b+c
  let t := minorBearingTurn d
  have hS : Real.pi < S ∧ S ≤ 4.3785 := by
    unfold S
    constructor <;> linarith only [ha.1,ha.2,hb.1,hb.2,hc.1,hc.2]
  have hPhiCos : Real.cos (1.394:ℝ) < 0.176 :=
    (faceEnvelope_cos_upper_sixteen _ (by norm_num)).trans_lt (by norm_num)
  have hMidCos : Real.cos (1.97:ℝ) ≤ -(0.3886:ℝ) :=
    (faceEnvelope_cos_upper_sixteen _ (by norm_num)).trans (by norm_num)
  have hControl {x : ℝ} (hx0 : 0 ≤ x) (hxπ : x ≤ Real.pi)
      (hx : (0.176:ℝ) ≤ Real.cos x) : x ≤ 1.394 := by
    by_contra! h
    have H := Real.cos_le_cos_of_nonneg_of_le_pi (by norm_num : (0:ℝ) ≤ 1.394) hxπ h.le
    linarith only [H,hx,hPhiCos]
  have htπ : |t| ≤ Real.pi := abs_le.mpr (minorBearingTurn_bounds _ hd.1 hd.2)
  have htCos : (0.176:ℝ) ≤ Real.cos |t| := by
    rw [Real.cos_abs]
    have H := minorBearingTurn_cos_sub d 0
    simp only [sub_zero] at H
    linarith only [H,hFirst]
  have ht := abs_le.mp (hControl (abs_nonneg _) htπ htCos)
  let x := 2*Real.pi-S+t
  have hx0 : 0 < x := by unfold x; linarith only [Real.pi_gt_d20,hS.2,ht.1]
  have hxCos : (0.176:ℝ) ≤ Real.cos x := by
    have he : Real.cos x = Real.cos (t-S) := by
      unfold x
      rw [show 2*Real.pi-S+t = (t-S)+2*Real.pi by ring,Real.cos_add_two_pi]
    rw [he,minorBearingTurn_cos_sub]
    exact hLast
  have hxπ : x ≤ Real.pi := by
    by_contra! h
    have hxUpper : x < 2*Real.pi := by unfold x; linarith only [hS.1,ht.2,Real.pi_gt_three]
    have H := hControl (sub_nonneg.mpr hxUpper.le)
      (show 2*Real.pi-x ≤ Real.pi by linarith only [h]) (by rwa [cos_two_pi_sub])
    unfold x at H
    linarith only [H,hS.1,ht.2,Real.pi_gt_three]
  have hx := hControl hx0.le hxπ hxCos
  have htNeg : 0 < -t := by unfold x at hx; linarith only [hx,hS.2,Real.pi_gt_d20]
  have hAngleA : (1.97:ℝ) ≤ a-t ∧ a-t ≤ Real.pi := by
    unfold x S at hx
    constructor
    · linarith only [hx,hb.2,hc.2,Real.pi_gt_d20]
    · linarith only [ha.2,ht.1,Real.pi_gt_three]
  have hAngleB : (1.97:ℝ) ≤ 2*Real.pi-(a+b-t) ∧ 2*Real.pi-(a+b-t) ≤ Real.pi := by
    unfold x S at hx
    constructor
    · linarith only [ha.2,hb.2,ht.1,Real.pi_gt_d20]
    · linarith only [hx,hc.2,Real.pi_gt_three]
  refine ⟨htNeg,by linarith only [ht.1],hx0,hx,?_,?_⟩
  · rw [←minorBearingTurn_cos_sub,←Real.cos_neg,neg_sub]
    exact (Real.cos_le_cos_of_nonneg_of_le_pi (by norm_num) hAngleA.2 hAngleA.1).trans hMidCos
  · rw [←minorBearingTurn_cos_sub,←Real.cos_neg,neg_sub,←cos_two_pi_sub]
    exact (Real.cos_le_cos_of_nonneg_of_le_pi (by norm_num) hAngleB.2 hAngleB.1).trans hMidCos

theorem short_bridge_bearing_cos_lower {p h z : ℝ}
    (hp : (1/3:ℝ) ≤ p) (hh : h ∈ Icc (1/3:ℝ) (1/2)) (hz : -1 < z ∧ z ≤ 1/3) :
    (0.176:ℝ) ≤ triangleAngleCos p h z := by
  have hh0 : 0 ≤ h := by linarith only [hh.1]
  have hz2 : 0 < 1-z^2 := by
    have H := mul_pos (show 0 < 1-z by linarith only [hz.2]) (show 0 < 1+z by linarith only [hz.1])
    nlinarith only [H]
  have hHsq := pow_le_pow_left₀ hh0 hh.2 2
  have hh2 : 0 < 1-h^2 := by nlinarith only [hHsq]
  have hD : 0 < triangleAngleDen h z := mul_pos (Real.sqrt_pos.mpr hh2) (Real.sqrt_pos.mpr hz2)
  have hDhi : triangleAngleDen h z ≤ 0.943 := by
    unfold triangleAngleDen
    rw [←Real.sqrt_mul hh2.le]
    apply Real.sqrt_le_iff.mpr
    refine ⟨by norm_num,?_⟩
    have hHlo := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/3) hh.1 2
    have H := mul_le_mul (show 1-h^2 ≤ (8/9:ℝ) by nlinarith only [hHlo])
      (show 1-z^2 ≤ 1 by nlinarith only [sq_nonneg z]) hz2.le (by norm_num)
    linarith only [H]
  have hHz : h*z ≤ (1/6:ℝ) := by
    have H := mul_le_mul_of_nonneg_left hz.2 hh0
    linarith only [H,hh.2]
  apply (le_div_iff₀ hD).mpr
  linarith only [hp,hHz,hDhi]

theorem bridge_rim_dot_upper {p h z C : ℝ}
    (hh : h ∈ Icc (1/3:ℝ) (1/2)) (hz : -1 < z ∧ z ≤ 1/3)
    (hc : C ≤ -(0.3886:ℝ)) (hDot : triangleAngleCos p h z = C) : p ≤ -(0.15:ℝ) := by
  let D := triangleAngleDen h z
  have hh0 : 0 ≤ h := by linarith only [hh.1]
  have hHsq := pow_le_pow_left₀ hh0 hh.2 2
  have hh2 : (3/4:ℝ) ≤ 1-h^2 := by nlinarith only [hHsq]
  have hz2 : 0 < 1-z^2 := by
    have H := mul_pos (show 0 < 1-z by linarith only [hz.2]) (show 0 < 1+z by linarith only [hz.1])
    nlinarith only [H]
  have hD : 0 < D :=
    mul_pos (Real.sqrt_pos.mpr ((by norm_num : (0:ℝ) < 3/4).trans_le hh2)) (Real.sqrt_pos.mpr hz2)
  have hP : p-h*z = C*D := (div_eq_iff hD.ne').mp hDot
  have hL := mul_le_mul_of_nonneg_right hc hD.le
  have lowerDen {Z M : ℝ} (hZ : Z ≤ 1-z^2) (hZ0 : 0 ≤ Z)
      (hM : M^2 ≤ (3/4)*Z) : M ≤ D := by
    unfold D triangleAngleDen
    rw [←Real.sqrt_mul ((by norm_num : (0:ℝ) ≤ 3/4).trans hh2)]
    exact Real.le_sqrt_of_sq_le (hM.trans (mul_le_mul hh2 hZ hZ0
      ((by norm_num : (0:ℝ) ≤ 3/4).trans hh2)))
  by_cases hZ : z ≤ -0.45
  · have H := mul_le_mul_of_nonpos_right hh.1 (show z ≤ 0 by linarith only [hZ])
    linarith only [H,hP,hL,hD,hZ]
  · by_cases hZ0 : z ≤ 0
    · have hzSq := pow_le_pow_left₀ (neg_nonneg.mpr hZ0)
        (show -z ≤ (0.45:ℝ) by linarith only [hZ]) 2
      have hDl : (0.7:ℝ) ≤ D := lowerDen (Z:=1-0.45^2)
        (by nlinarith only [hzSq]) (by norm_num) (by norm_num)
      have H := mul_nonpos_of_nonneg_of_nonpos hh0 hZ0
      linarith only [hP,hL,hDl,H]
    · have hzSq := pow_le_pow_left₀ (le_of_not_ge hZ0) hz.2 2
      have hDl : (0.8164:ℝ) ≤ D := lowerDen (Z:=8/9)
        (by nlinarith only [hzSq]) (by norm_num) (by norm_num)
      have H := mul_le_mul hh.2 hz.2 (le_of_not_ge hZ0) (by norm_num : (0:ℝ) ≤ 1/2)
      linarith only [hP,hL,hDl,H]

#print axioms quad_pentagon_bridge_complementary_angles
#print axioms short_bridge_bearing_cos_lower
#print axioms bridge_rim_dot_upper

end
end Erdos1084.PaperBUniform
