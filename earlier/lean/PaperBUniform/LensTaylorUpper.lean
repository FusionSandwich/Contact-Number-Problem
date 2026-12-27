import PaperBUniform.SevenPairCensus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Elementary polynomial bounds for the three intermediate lens endpoints
at cosine 0.81. The interval variable is measured from cap tangency. -/
namespace Erdos1084.PaperBUniform
open MeasureTheory Set
open scoped Interval

private theorem inverse_square_cubic_upper (x : ℝ) (hx : 0 ≤ x) :
    1 - (1 / (1 + x))^2 ≤ 2*x - 3*x^2 + 4*x^3 := by
  rw [div_pow, one_pow, sub_le_comm]
  apply (le_div_iff₀ (by positivity : 0 < (1+x)^2)).2
  have he : (1 - (2*x - 3*x^2 + 4*x^3)) * (1+x)^2 = 1 - 5*x^4 - 4*x^5 := by ring
  rw [he]
  linarith [pow_nonneg hx 4, pow_nonneg hx 5]

private theorem cosine_small_quadratic_upper (w : ℝ) (hw : 0 ≤ w) (hw1 : w ≤ 0.104) :
    Real.cos w ≤ 1 - 0.4994*w^2 := by
  have H := (abs_le.mp (Real.cos_bound (show |w| ≤ 1 by
    rw [abs_of_nonneg hw]; linarith))).2
  rw [abs_of_nonneg hw] at H
  have hsq := pow_le_pow_left₀ hw hw1 2
  have hfour := mul_le_mul_of_nonneg_right hsq (sq_nonneg w)
  nlinarith only [H, hfour, sq_nonneg w]

/-- The square of the kernel is bounded by a cubic with rational
coefficients. A separate tangent-line estimate will bound its integral. -/
theorem lens081_kernel_squared_upper (w : ℝ) (hw : 0 ≤ w) (hw1 : w ≤ 0.104)
    (hθ : 0 ≤ Real.arccos (0.81 : ℝ) - w) :
    (param_lensAngularKernel 0.81 (Real.arccos 0.81 - w))^2 ≤
      1.448*w - 2.57*w^2 + 3.7*w^3 := by
  let R := Real.arccos (0.81 : ℝ)
  let t := Real.sin R / 0.81
  have hRc : Real.cos R = (0.81 : ℝ) := Real.cos_arccos (by norm_num) (by norm_num)
  have hRs : Real.sin R = Real.sqrt (1 - (0.81 : ℝ)^2) := Real.sin_arccos _
  have ht : (0.7239 : ℝ) ≤ t ∧ t ≤ 0.724 := by
    dsimp [t]
    rw [hRs]
    constructor
    · rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 0.81)]
      apply Real.le_sqrt_of_sq_le
      norm_num
    · rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 0.81)]
      apply Real.sqrt_le_iff.mpr
      norm_num
  let x := t*w - 0.4994*w^2
  have hx : 0 ≤ x := by
    have ht' : 0 ≤ t - 0.4994*w := by linarith [ht.1]
    dsimp [x]
    nlinarith only [mul_nonneg hw ht']
  have hx1 : x ≤ t*w := by
    dsimp [x]
    nlinarith only [sq_nonneg w]
  have hcos : Real.cos (R-w) ≤ 0.81 * (1+x) := by
    have hs0 : 0 ≤ Real.sin R := by rw [hRs]; positivity
    have hc := mul_le_mul_of_nonneg_left (cosine_small_quadratic_upper w hw hw1)
      (by norm_num : (0 : ℝ) ≤ 0.81)
    have hs := mul_le_mul_of_nonneg_left (Real.sin_le hw) hs0
    rw [Real.cos_sub, hRc]
    dsimp [x,t]
    ring_nf at hc hs ⊢
    linarith only [hc, hs]
  have hθc : (0.81 : ℝ) ≤ Real.cos (R-w) := by
    rw [← hRc]
    exact Real.cos_le_cos_of_nonneg_of_le_pi hθ (Real.arccos_le_pi _) (by linarith)
  have hθc0 : 0 < Real.cos (R-w) := (by norm_num : (0 : ℝ) < 0.81).trans_le hθc
  have hratio : 1 / (1+x) ≤ 0.81 / Real.cos (R-w) := by
    rw [div_le_div_iff₀ (by positivity : 0 < 1+x) hθc0, one_mul]
    exact hcos
  have hratio2 := pow_le_pow_left₀ (by positivity : 0 ≤ 1 / (1+x)) hratio 2
  have hbound : 1 - (0.81 / Real.cos (R-w))^2 ≤ 2*x - 3*x^2 + 4*x^3 :=
    (sub_le_sub_left hratio2 1).trans (inverse_square_cubic_upper x hx)
  have hx3 := pow_le_pow_left₀ hx hx1 3
  have ht2 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 0.7239) ht.1 2
  have ht3 := pow_le_pow_left₀ (by linarith [ht.1] : 0 ≤ t) ht.2 3
  have hA : (2.57 : ℝ) ≤ 2*0.4994 + 3*t^2 := by nlinarith only [ht2]
  have hC : 6*t*0.4994 + 4*t^3 ≤ (3.7 : ℝ) := by linarith [ht.2, ht3]
  have hmain : 2*x - 3*x^2 + 4*x^3 ≤ 1.448*w - 2.57*w^2 + 3.7*w^3 := by
    have hB := mul_le_mul_of_nonneg_right ht.2 hw
    have hA' := mul_le_mul_of_nonneg_right hA (sq_nonneg w)
    have hC' := mul_le_mul_of_nonneg_right hC (pow_nonneg hw 3)
    dsimp [x] at hx3 ⊢
    nlinarith only [hx3, hB, hA', hC', pow_nonneg hw 4]
  unfold param_lensAngularKernel
  exact ((Real.sq_sqrt (by
    have hd := (div_le_one hθc0).mpr hθc
    have hh := pow_le_pow_left₀ (by positivity : 0 ≤ 0.81 / Real.cos (R-w)) hd 2
    exact sub_nonneg.mpr (hh.trans (by norm_num)))).le).trans (hbound.trans hmain)

private noncomputable def lens081KernelEnvelope (w : ℝ) : ℝ :=
  1.204 * Real.sqrt w * (1 - 0.887*w + 1.278*w^2)

private theorem lens081KernelEnvelope_nonneg (w : ℝ) (hw : w ≤ 0.104) :
    0 ≤ lens081KernelEnvelope w := by
  unfold lens081KernelEnvelope
  have h : 0 ≤ 1 - 0.887*w + 1.278*w^2 := by nlinarith only [hw, sq_nonneg w]
  positivity

private theorem lens081_kernel_upper (w : ℝ) (hw : 0 ≤ w) (hw1 : w ≤ 0.104)
    (hθ : 0 ≤ Real.arccos (0.81 : ℝ) - w) :
    param_lensAngularKernel 0.81 (Real.arccos 0.81 - w) ≤ lens081KernelEnvelope w := by
  apply le_of_pow_le_pow_left₀ two_ne_zero (lens081KernelEnvelope_nonneg w hw1)
  have H := lens081_kernel_squared_upper w hw hw1 hθ
  apply H.trans
  unfold lens081KernelEnvelope
  rw [mul_pow, mul_pow, Real.sq_sqrt hw]
  let p : ℝ := -0.887*w + 1.278*w^2
  have hh := mul_nonneg hw (sq_nonneg p)
  dsimp [p] at hh
  have hw3 := pow_nonneg hw 3
  nlinarith only [hh, hw3, hw, sq_nonneg w]

private theorem lens081_envelope_integral (W : ℝ) (hW : 0 ≤ W) :
    (∫ w in (0 : ℝ)..W, lens081KernelEnvelope w) =
      1.204 * Real.sqrt W * (2*W/3 - 0.887*(2*W^2/5) + 1.278*(2*W^3/7)) := by
  have hhalf (w n : ℝ) (hw : 0 ≤ w) (hn : 0 ≤ n) :
      w ^ (1/2 + n) = Real.sqrt w * w ^ n := by
    rw [Real.rpow_add_of_nonneg hw (by norm_num) hn, Real.sqrt_eq_rpow]
  have hrewrite : (∫ w in (0 : ℝ)..W, lens081KernelEnvelope w) =
      ∫ w in (0 : ℝ)..W, (1.204 : ℝ) *
        (w^(1/2 : ℝ) - 0.887*w^(3/2 : ℝ) + 1.278*w^(5/2 : ℝ)) := by
    apply intervalIntegral.integral_congr
    intro w hw
    change lens081KernelEnvelope w =
      1.204 * (w^(1/2 : ℝ) - 0.887*w^(3/2 : ℝ) + 1.278*w^(5/2 : ℝ))
    rw [uIcc_of_le hW] at hw
    rw [show (3/2 : ℝ) = 1/2 + 1 by norm_num, show (5/2 : ℝ) = 1/2 + 2 by norm_num,
      hhalf w 1 hw.1 (by norm_num), hhalf w 2 hw.1 (by norm_num),
      ← Real.sqrt_eq_rpow, Real.rpow_one, Real.rpow_two]
    unfold lens081KernelEnvelope
    ring
  have hint (n : ℝ) (hn : 0 ≤ n) : IntervalIntegrable (fun w : ℝ => w^n) volume 0 W :=
    (Real.continuous_rpow_const hn).intervalIntegrable 0 W
  have h1 := hint (1/2) (by norm_num)
  have h2 := (hint (3/2) (by norm_num)).const_mul (0.887 : ℝ)
  have h3 := (hint (5/2) (by norm_num)).const_mul (1.278 : ℝ)
  rw [hrewrite, intervalIntegral.integral_const_mul, intervalIntegral.integral_add (h1.sub h2) h3,
    intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by norm_num)),
    integral_rpow (Or.inl (by norm_num)), integral_rpow (Or.inl (by norm_num))]
  norm_num [Real.zero_rpow]
  rw [show (3/2 : ℝ) = 1/2 + 1 by norm_num, show (5/2 : ℝ) = 1/2 + 2 by norm_num,
    show (7/2 : ℝ) = 1/2 + 3 by norm_num,
    hhalf W 1 hW (by norm_num), hhalf W 2 hW (by norm_num), hhalf W 3 hW (by norm_num),
    Real.rpow_one, Real.rpow_two, (show W ^ (3 : ℝ) = W ^ (3 : ℕ) from Real.rpow_natCast W 3)]
  ring

set_option maxHeartbeats 1000000 in
theorem lens081_upper_of_width (p W : ℝ) (hW : W ≤ 0.104)
    (hlower : Real.arccos p / 2 ≤ Real.arccos (0.81 : ℝ))
    (hwidth : Real.arccos (0.81 : ℝ) - Real.arccos p / 2 ≤ W) :
    intermediateLensEndpoint 0.81 p ≤
      4*1.204 * Real.sqrt W * (2*W/3 - 0.887*(2*W^2/5) + 1.278*(2*W^3/7)) := by
  let R := Real.arccos (0.81 : ℝ)
  let L := Real.arccos p / 2
  have hL0 : 0 ≤ L := div_nonneg (Real.arccos_nonneg p) (by norm_num)
  have hRL : 0 ≤ R-L := sub_nonneg.mpr hlower
  have hW0 : 0 ≤ W := hRL.trans hwidth
  have hi : Continuous lens081KernelEnvelope := by unfold lens081KernelEnvelope; fun_prop
  have hk : IntervalIntegrable (fun w => param_lensAngularKernel 0.81 (R-w)) volume 0 (R-L) := by
    have hcc : Continuous (fun w : ℝ => Real.cos (R-w)) := by fun_prop
    apply ContinuousOn.intervalIntegrable_of_Icc hRL
    intro w hw
    have hθ : 0 ≤ R-w := by linarith [hw.2]
    have hc := (by
      apply Real.cos_pos_of_mem_Ioo
      have hR' : R < Real.pi/2 := Real.arccos_lt_pi_div_two.mpr (by norm_num)
      exact ⟨by linarith [Real.pi_pos], by linarith [hw.1]⟩ : 0 < Real.cos (R-w))
    unfold param_lensAngularKernel
    exact (continuousWithinAt_const.sub ((continuousWithinAt_const.div
      hcc.continuousWithinAt hc.ne').pow 2)).sqrt
  have hmono := intervalIntegral.integral_mono_on hRL hk (hi.intervalIntegrable _ _)
    (fun w hw => lens081_kernel_upper w hw.1 (hw.2.trans (hwidth.trans hW))
      (by change 0 ≤ R-w; linarith only [hw.2,hL0]))
  have hmono' := intervalIntegral.integral_mono_interval (μ := volume) le_rfl hRL hwidth
    ((ae_restrict_iff' measurableSet_Ioc).mpr <| Filter.Eventually.of_forall fun w hw =>
      lens081KernelEnvelope_nonneg w (hw.2.trans hW)) (hi.intervalIntegrable 0 W)
  have he : (∫ θ in L..R, param_lensAngularKernel 0.81 θ) =
      ∫ w in (0 : ℝ)..(R-L), param_lensAngularKernel 0.81 (R-w) := by
    rw [intervalIntegral.integral_comp_sub_left, sub_zero]
    congr 2 <;> ring
  unfold intermediateLensEndpoint
  change 4 * (∫ θ in L..R, param_lensAngularKernel 0.81 θ) ≤ _
  rw [he]
  calc
    _ ≤ 4 * (∫ w in (0 : ℝ)..W, lens081KernelEnvelope w) :=
      mul_le_mul_of_nonneg_left (hmono.trans hmono') (by norm_num)
    _ = _ := by rw [lens081_envelope_integral W hW0]; ring

#print axioms lens081_kernel_squared_upper
#print axioms lens081_upper_of_width
end Erdos1084.PaperBUniform
