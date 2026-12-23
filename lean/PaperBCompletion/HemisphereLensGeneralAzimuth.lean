import PaperBCompletion.HemisphereLensEvaluation

/-! Every nondegenerate hemisphere lune, retaining the original actual
solidAngle and Euclidean integration normalization. -/
namespace Erdos1084.PaperBCompletion

private theorem hemisphere_general_cos_upper (a : ℝ)
    (ha : a < Real.pi+Real.pi/2) (hc : 0 ≤ Real.cos a) : a ≤ Real.pi/2 := by
  by_contra hn
  have hneg := Real.cos_neg_of_pi_div_two_lt_of_lt (lt_of_not_ge hn) ha
  linarith only [hc,hneg]

theorem hemisphere_lens_general_azimuth_iff (beta theta : ℝ)
    (hb0 : 0 < beta) (hb1 : beta < Real.pi)
    (ht0 : -Real.pi < theta) (ht1 : theta < Real.pi) :
    (0 ≤ Real.cos theta ∧
      0 ≤ Real.cos beta*Real.cos theta+Real.sin beta*Real.sin theta) ↔
      beta-Real.pi/2 ≤ theta ∧ theta ≤ Real.pi/2 := by
  constructor
  · rintro ⟨hc,hs⟩
    have htu := hemisphere_general_cos_upper theta (by linarith [Real.pi_pos]) hc
    have htl : -Real.pi/2 ≤ theta := by
      have H := hemisphere_general_cos_upper (-theta) (by linarith [Real.pi_pos])
        (by simpa only [Real.cos_neg] using hc)
      linarith only [H]
    have hdu : beta-theta < Real.pi+Real.pi/2 := by linarith only [hb1,htl]
    have hcd : 0 ≤ Real.cos (beta-theta) := by rw [Real.cos_sub]; exact hs
    have H := hemisphere_general_cos_upper (beta-theta) hdu hcd
    exact ⟨by linarith only [H],htu⟩
  · rintro ⟨hl,hu⟩
    constructor
    · exact Real.cos_nonneg_of_mem_Icc ⟨by linarith only [hl,hb0],hu⟩
    · rw [← Real.cos_sub]
      exact Real.cos_nonneg_of_mem_Icc ⟨by linarith only [hu,hb0],by linarith only [hl]⟩

end Erdos1084.PaperBCompletion

#print axioms Erdos1084.PaperBCompletion.hemisphere_lens_general_azimuth_iff
