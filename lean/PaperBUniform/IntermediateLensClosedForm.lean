import PaperBUniform.IntermediateLensDerivative

/-! Close the variable-radius angular integral by its small-circle
antiderivative. The two arccosines use arguments in [0,1] and extend
continuously to the tangency endpoint. -/
namespace Erdos1084.PaperBUniform

open Set MeasureTheory
open scoped Interval
noncomputable section
set_option maxHeartbeats 1000000

private def lensPrimitive (g θ : ℝ) : ℝ :=
  -Real.arccos (Real.sin θ / Real.sqrt (1-g^2))+
    g*Real.arccos (g*Real.tan θ / Real.sqrt (1-g^2))

private theorem lensPrimitive_deriv (g θ : ℝ) (hg : 0 < g) (hg1 : g < 1)
    (hθ : 0 ≤ θ) (hcos : g < Real.cos θ) (hθpi : θ ≤ Real.pi/2) :
    HasDerivAt (lensPrimitive g) (param_lensAngularKernel g θ) θ := by
  let A := Real.sqrt (1-g^2)
  let C := Real.cos θ
  let Y := Real.sqrt (C^2-g^2)
  let x₁ := Real.sin θ/A
  let x₂ := g*Real.tan θ/A
  have hAarg : 0 < 1-g^2 := by nlinarith only [mul_pos (sub_pos.mpr hg1) (show 0 < 1+g by linarith)]
  have hA : 0 < A := Real.sqrt_pos.mpr hAarg
  have hA2 : A^2 = 1-g^2 := Real.sq_sqrt hAarg.le
  have hC : 0 < C := hg.trans hcos
  have hYarg : 0 < C^2-g^2 := by nlinarith only [mul_pos (sub_pos.mpr hcos) (add_pos hC hg)]
  have hY : 0 < Y := Real.sqrt_pos.mpr hYarg
  have hY2 : Y^2 = C^2-g^2 := Real.sq_sqrt hYarg.le
  have hS : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ (by linarith [Real.pi_pos])
  have hsum : Real.sin θ^2+C^2 = 1 := Real.sin_sq_add_cos_sq θ
  have he₁ : 1-x₁^2 = (Y/A)^2 := by
    unfold x₁
    rw [div_pow,div_pow]
    field_simp [hA.ne']
    nlinarith only [hsum,hY2,hA2]
  have he₂ : 1-x₂^2 = (Y/(A*C))^2 := by
    unfold x₂
    rw [Real.tan_eq_sin_div_cos]
    change 1-(g*(Real.sin θ/C)/A)^2 = _
    simp only [div_pow,mul_pow]
    field_simp [hA.ne',hC.ne']
    linear_combination C^2*hA2 - g^2*hsum - hY2
  have hx₁ : 0 ≤ x₁ := div_nonneg hS hA.le
  have hx₂ : 0 ≤ x₂ := by
    unfold x₂
    rw [Real.tan_eq_sin_div_cos]
    exact div_nonneg (mul_nonneg hg.le (div_nonneg hS hC.le)) hA.le
  have hY_A : 0 < Y/A := div_pos hY hA
  have hY_AC : 0 < Y/(A*C) := div_pos hY (mul_pos hA hC)
  have hx₁' : x₁ < 1 := by nlinarith only [he₁,sq_pos_of_pos hY_A,hx₁]
  have hx₂' : x₂ < 1 := by nlinarith only [he₂,sq_pos_of_pos hY_AC,hx₂]
  have hs₁ : Real.sqrt (1-x₁^2) = Y/A := by rw [he₁,Real.sqrt_sq hY_A.le]
  have hs₂ : Real.sqrt (1-x₂^2) = Y/(A*C) := by rw [he₂,Real.sqrt_sq hY_AC.le]
  have hK : param_lensAngularKernel g θ = Y/C := by
    unfold param_lensAngularKernel
    change Real.sqrt (1-(g/C)^2) = Y/C
    have H : 1-(g/C)^2 = (Y/C)^2 := by
      rw [div_pow,div_pow]
      field_simp [hC.ne']
      linarith only [hY2]
    rw [H,Real.sqrt_sq (div_nonneg hY.le hC.le)]
  have hne1 : x₁ ≠ -1 := by intro h; linarith only [h,hx₁]
  have hne2 : x₂ ≠ -1 := by intro h; linarith only [h,hx₂]
  have h1 := HasDerivAt.comp (h := fun t => Real.sin t / A) θ
    (Real.hasDerivAt_arccos hne1 hx₁'.ne) ((Real.hasDerivAt_sin θ).div_const A)
  have h2 := HasDerivAt.comp (h := fun t => g * Real.tan t / A) θ
    (Real.hasDerivAt_arccos hne2 hx₂'.ne)
    (((Real.hasDerivAt_tan (x:=θ) hC.ne').const_mul g).div_const A)
  have H := h1.neg.add (h2.const_mul g)
  refine H.congr_deriv ?_
  symm
  change param_lensAngularKernel g θ = -(-(1/Real.sqrt (1-x₁^2))*(C/A))+
    g*(-(1/Real.sqrt (1-x₂^2))*(g*(1/C^2)/A))
  rw [hK,hs₁,hs₂]
  calc
    Y/C = Y^2/(Y*C) := by field_simp [hC.ne',hY.ne']
    _ = (C^2-g^2)/(Y*C) := by rw [hY2]
    _ = -(-(1/(Y/A))*(C/A))+g*(-(1/(Y/(A*C)))*(g*(1/C^2)/A)) := by
      field_simp [hA.ne',hC.ne',hY.ne']
      <;> ring

theorem intermediate_lens_closed_form (g p : ℝ) (hg : 1/2 < g) (hg1 : g < 1)
    (hp0 : 2*g^2-1 ≤ p) (hp1 : p ≤ 1/2) :
    intermediateLensEndpoint g p =
      4*(Real.arccos (Real.sqrt ((1-p)/2)/Real.sqrt (1-g^2))-
        g*Real.arccos (g*Real.sqrt ((1-p)/2)/(Real.sqrt (1-g^2)*Real.sqrt ((1+p)/2)))) := by
  let R := Real.arccos g
  let L := Real.arccos p/2
  let A := Real.sqrt (1-g^2)
  have hAg : 0 < (1-g)*(1+g) := mul_pos (sub_pos.mpr hg1) (by linarith)
  have hA : 0 < A := Real.sqrt_pos.mpr (by nlinarith only [hAg])
  have hL := intermediate_lens_angle_bounds g p hg hg1 hp0 hp1
  have hLR : L ≤ R := hL.2
  have hL0 : 0 ≤ L := (by positivity : 0 ≤ Real.pi/6).trans hL.1
  have hR : R < Real.pi/2 := Real.arccos_lt_pi_div_two.mpr (by linarith)
  have hRcos : Real.cos R = g := Real.cos_arccos (by linarith) hg1.le
  have hnon (θ : ℝ) (hθ : θ ∈ Icc L R) : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1,Real.pi_pos],hθ.2.trans_lt hR⟩
  have hcont : ContinuousOn (lensPrimitive g) (Icc L R) := by
    have ht : ContinuousOn Real.tan (Icc L R) := by
      intro θ hθ
      exact (Real.continuousAt_tan.mpr (hnon θ hθ).ne').continuousWithinAt
    unfold lensPrimitive
    exact (Real.continuous_arccos.comp_continuousOn (Real.continuous_sin.div_const _).continuousOn).neg.add
      (continuousOn_const.mul (Real.continuous_arccos.comp_continuousOn
        ((continuousOn_const.mul ht).div_const _)))
  have hderiv (θ : ℝ) (hθ : θ ∈ Ioo L R) :
      HasDerivAt (lensPrimitive g) (param_lensAngularKernel g θ) θ := by
    apply lensPrimitive_deriv g θ (by linarith) hg1 (hL0.trans hθ.1.le) _ (hθ.2.trans hR).le
    rw [←hRcos]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (hL0.trans hθ.1.le) (by linarith [Real.pi_pos]) hθ.2
  have hi : IntervalIntegrable (param_lensAngularKernel g) volume L R := by
    apply ContinuousOn.intervalIntegrable_of_Icc hLR
    intro θ hθ
    unfold param_lensAngularKernel
    exact (continuousWithinAt_const.sub ((continuousWithinAt_const.div
      Real.continuous_cos.continuousWithinAt (hnon θ hθ).ne').pow 2)).sqrt
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hLR hcont hderiv hi
  have hEnd : lensPrimitive g R = 0 := by
    have hg0 : g ≠ 0 := by linarith
    have hRatio : g*(A/g)/A = 1 := by field_simp [hA.ne',hg0]
    change -Real.arccos (Real.sin R/A)+g*Real.arccos (g*Real.tan R/A) = 0
    rw [show Real.sin R = A from Real.sin_arccos _,Real.tan_eq_sin_div_cos,
      show Real.sin R = A from Real.sin_arccos _,hRcos,div_self hA.ne',hRatio]
    simp
  have hp : -1 ≤ p := by nlinarith only [hp0,sq_nonneg g]
  have hcosL2 : Real.cos L^2 = (1+p)/2 := by
    have H := Real.cos_two_mul L
    rw [show 2*L=Real.arccos p by dsimp [L]; ring,Real.cos_arccos hp (by linarith)] at H
    linarith only [H]
  have hsinL : Real.sin L = Real.sqrt ((1-p)/2) := by
    have H := Real.sin_sq_add_cos_sq L
    rw [hcosL2] at H
    nlinarith only [H,Real.sq_sqrt (show 0 ≤ (1-p)/2 by linarith),Real.sqrt_nonneg ((1-p)/2),
      Real.sin_nonneg_of_nonneg_of_le_pi hL0 (by linarith [Real.pi_pos])]
  have hcosL : Real.cos L = Real.sqrt ((1+p)/2) := by
    rw [←hcosL2,Real.sqrt_sq (hnon L ⟨le_rfl,hLR⟩).le]
  unfold intermediateLensEndpoint
  change 4*(∫ θ in (L)..(R), param_lensAngularKernel g θ) = _
  rw [he,hEnd,lensPrimitive,Real.tan_eq_sin_div_cos,hsinL,hcosL]
  have H : g*(Real.sqrt ((1-p)/2)/Real.sqrt ((1+p)/2))/A =
      g*Real.sqrt ((1-p)/2)/(A*Real.sqrt ((1+p)/2)) := by
    have hC : 0 < Real.sqrt ((1+p)/2) := hcosL ▸ hnon L ⟨le_rfl,hLR⟩
    field_simp [hA.ne',hC.ne']
  rw [H]
  ring

theorem intermediate_lens_closed_form_sqrt (g p : ℝ) (hg : 1/2 < g) (hg1 : g < 1)
    (hp0 : 2*g^2-1 ≤ p) (hp1 : p ≤ 1/2) :
    intermediateLensEndpoint g p =
      4*(Real.arccos (Real.sqrt (((1-p)/2)/(1-g^2)))-
        g*Real.arccos (Real.sqrt (g^2*((1-p)/2)/((1-g^2)*((1+p)/2))))) := by
  have hp : 0 ≤ (1-p)/2 := by linarith
  have hG' : 0 ≤ (1-g)*(1+g) := mul_nonneg (sub_nonneg.mpr hg1.le) (by linarith)
  have hG : 0 ≤ 1-g^2 := by nlinarith only [hG']
  have hg0 : 0 ≤ g := by linarith
  rw [intermediate_lens_closed_form g p hg hg1 hp0 hp1, Real.sqrt_div hp,
    Real.sqrt_div (mul_nonneg (sq_nonneg g) hp), Real.sqrt_mul (sq_nonneg g),
    Real.sqrt_sq hg0, Real.sqrt_mul hG]

/-- Turn cosine brackets and rational square comparisons into an upper
bound on the actual lens integral at a specified radius. -/
theorem intermediate_lens_upper_of_cos_brackets (g p a b u v M : ℝ)
    (hg : 1/2 < g) (hg1 : g < 1) (hp0 : 2*g^2-1 ≤ p) (hp1 : p ≤ 1/2)
    (ha : 0 ≤ a) (hapi : a ≤ Real.pi) (hb : 0 ≤ b) (hbpi : b ≤ Real.pi)
    (hu : u^2 ≤ ((1-p)/2)/(1-g^2))
    (hv : 0 ≤ v ∧ g^2*((1-p)/2)/((1-g^2)*((1+p)/2)) ≤ v^2)
    (hca : Real.cos a ≤ u) (hcb : v ≤ Real.cos b) (hM : 4*(a-g*b) ≤ M) :
    intermediateLensEndpoint g p ≤ M := by
  rw [intermediate_lens_closed_form_sqrt _ _ hg hg1 hp0 hp1]
  have Ha := Real.arccos_le_arccos (hca.trans (Real.le_sqrt_of_sq_le hu))
  have Hb := Real.arccos_le_arccos ((Real.sqrt_le_iff.mpr hv).trans hcb)
  rw [Real.arccos_cos ha hapi] at Ha
  rw [Real.arccos_cos hb hbpi] at Hb
  have H := mul_le_mul_of_nonneg_left Hb (show 0 ≤ g by linarith only [hg])
  linarith only [Ha,H,hM]

#print axioms intermediate_lens_closed_form
#print axioms intermediate_lens_closed_form_sqrt
#print axioms intermediate_lens_upper_of_cos_brackets
end
end Erdos1084.PaperBUniform
