import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith

/-! Exact active azimuth interval for two hemispheres. No measure premise. -/

namespace Erdos1084.PaperBCompletion

private theorem hemisphere_cos_upper (a : ℝ) (ha : a < Real.pi) (hc : 0 ≤ Real.cos a) :
    a ≤ Real.pi/2 := by
  by_contra hn
  have hneg := Real.cos_neg_of_pi_div_two_lt_of_lt (lt_of_not_ge hn)
    (by linarith only [ha,Real.pi_pos] : a < Real.pi+Real.pi/2)
  linarith only [hc,hneg]

theorem hemisphere_lens_azimuth_iff (beta theta : ℝ)
    (hbeta0 : Real.pi/2 < beta) (hbeta1 : beta < Real.pi)
    (htheta0 : -Real.pi < theta) (htheta1 : theta < Real.pi) :
    (0 ≤ Real.cos theta ∧
      0 ≤ Real.cos beta*Real.cos theta+Real.sin beta*Real.sin theta) ↔
      beta-Real.pi/2 ≤ theta ∧ theta ≤ Real.pi/2 := by
  have hcb : Real.cos beta < 0 := Real.cos_neg_of_pi_div_two_lt_of_lt hbeta0
    (by linarith only [hbeta1,Real.pi_pos])
  have hsb : 0 < Real.sin beta := Real.sin_pos_of_pos_of_lt_pi
    (by linarith only [hbeta0,Real.pi_pos]) hbeta1
  constructor
  · rintro ⟨hc,hs⟩
    have hcc : Real.cos beta*Real.cos theta ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hcb.le hc
    have hss : 0 ≤ Real.sin beta*Real.sin theta := by linarith only [hs,hcc]
    have hst : 0 ≤ Real.sin theta := by
      apply (mul_le_mul_iff_of_pos_left hsb).mp
      simpa only [mul_zero] using hss
    have ht0 : 0 ≤ theta := by
      by_contra hn
      have hneg := Real.sin_neg_of_neg_of_neg_pi_lt (lt_of_not_ge hn) htheta0
      linarith only [hst,hneg]
    have ht1 := hemisphere_cos_upper theta htheta1 hc
    have hdiff : beta-theta < Real.pi := by linarith only [hbeta1,ht0]
    have hcdiff : 0 ≤ Real.cos (beta-theta) := by
      rw [Real.cos_sub]
      exact hs
    have hdiff1 := hemisphere_cos_upper (beta-theta) hdiff hcdiff
    exact ⟨by linarith only [hdiff1],ht1⟩
  · rintro ⟨hl,hu⟩
    have ht0 : 0 ≤ theta := by linarith only [hbeta0,hl,Real.pi_pos]
    have hd0 : 0 ≤ beta-theta := by linarith only [hbeta0,hu]
    have hd1 : beta-theta ≤ Real.pi/2 := by linarith only [hl]
    constructor
    · exact Real.cos_nonneg_of_mem_Icc ⟨by linarith only [ht0,Real.pi_pos],hu⟩
    · rw [← Real.cos_sub]
      exact Real.cos_nonneg_of_mem_Icc ⟨by linarith only [hd0,Real.pi_pos],hd1⟩

#print axioms hemisphere_lens_azimuth_iff

end Erdos1084.PaperBCompletion
