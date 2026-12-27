import PaperBUniform.SixNineIntermediateChord
import PaperBUniform.SixQuadPentagonWindowCredit

/-! The intermediate-cap chord and the original two-pair disk income
pay the three intervals between 0.185 and one third. -/
namespace Erdos1084.PaperBUniform

open Set MeasureTheory Chain3D Chain3D.PaperB PaperBCompletion
open Classical

noncomputable section

local notation "πl" => (3.14159265358979323846:ℝ)
local notation "πu" => (3.14159265358979323847:ℝ)
local notation "R₀" => (158731/100000:ℝ)

private theorem uniform_paid_six_nine_two_of_intermediate_window
    {X : Finset Pt} {o : Pt} (hInner : GeneralSphericalInnerIsoperimetry)
    (hX : UnitSeparated X) (ho : o ∈ X) (hd : contactDegree X o = 6)
    (he : (contactShortGraph X o).edgeFinset.card = 9)
    (hCount : 2 ≤ (starDistortedShortPairs X o).card)
    {lo hi : ℝ} (hW : starTotalShortDistortion X o ∈ Icc lo hi)
    (G root exposure s t diskLower : ℝ)
    (hu₀ : 0 ≤ hi/2) (hu₁ : hi/2 ≤ 1/6)
    (hG : (12*0.7906-8)*πu+9*0.154239+0.029461-0.748668*lo ≤ G)
    (hG₀ : 0 ≤ G) (hGπ : G ≤ 2*3.14159) (hRoot₀ : 0 ≤ root) (hE₀ : 0 ≤ exposure)
    (hRoot : root^2 ≤ G*(4*3.14159-G))
    (hE : 2*3.14160-(2*3.14159-G)*0.9736117-root*0.2282104 ≤ exposure)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hS : 1+2*(hi/2) ≤ s^2)
    (hT : (3-2*(hi/2))*(R₀^2-1) ≤ t^2)
    (hMargin : 0 ≤ 1-(s+t)/(2*R₀))
    (hD : diskLower ≤ 2*πl*R₀^2*(1-(s+t)/(2*R₀)))
    (hPrice : R₀^2*exposure/6-2*diskLower/15 ≤ 1.89035) :
    actualContactArea X o ≤ degreePriceBill X o+commonContactIncome X o := by
  have hC := actual_nine_intermediate_free_chord hX hd he
  have hPi := mul_le_mul_of_nonneg_left Real.pi_lt_d20.le (show (0:ℝ) ≤ 12*0.7906-8 by norm_num)
  have hW' := mul_le_mul_of_nonneg_left hW.1 (show (0:ℝ) ≤ 0.748668 by norm_num)
  let F := solidAngle.real (intermediateFree X o 0.7906)
  have hFG : F ≤ G := by
    change F ≤ _ at hC
    linarith only [hG,hC,hPi,hW']
  have hG₁₂ : G ≤ 12 := by linarith only [hGπ]
  have h12 : (12:ℝ) < 4*Real.pi := by linarith only [Real.pi_gt_three]
  have hF : F < 4*Real.pi := hFG.trans_lt (hG₁₂.trans_lt h12)
  have hA := physical_area_from_intermediate_free hInner X o 0.7906 (by norm_num) hF
  have hMono := holePhi_monotone (intermediateEpsilon 0.7906) 12 eightEpsilon_bounds.1
    eightEpsilon_bounds.2 eightEpsilon_threshold h12
    ⟨ENNReal.toReal_nonneg, hFG.trans hG₁₂⟩ ⟨hG₀,hG₁₂⟩ hFG
  have hE' := eight_endpoint_hole G root exposure hG₀ hRoot₀ hE₀ hGπ hRoot hE
  have hArea := hA.trans (mul_le_mul_of_nonneg_left (hMono.trans hE') (sq_nonneg R₀))
  have hI := actual_star_distorted_credit_of_average_bound hX ho (n:=2)
    (by decide) hCount (u:=hi/2) ⟨hu₀,hu₁⟩ (by norm_num; linarith only [hW.2])
  have hD' := short_distortion_disk_area_rational_lower hu₀ hs ht hS hT hMargin hD
  rw [degreePriceBill_at_degree X o (0:DegreeIndex) hd]
  norm_num [missing,price] at hI ⊢
  linarith only [hArea,hI,hD',hPrice]

theorem uniform_paid_six_nine_two_of_intermediate
    {X : Finset Pt} {o : Pt} (hInner : GeneralSphericalInnerIsoperimetry)
    (hX : UnitSeparated X) (ho : o ∈ X) (hd : contactDegree X o = 6)
    (he : (contactShortGraph X o).edgeFinset.card = 9)
    (hCount : 2 ≤ (starDistortedShortPairs X o).card)
    (hLo : (0.185:ℝ) ≤ starTotalShortDistortion X o)
    (hHi : starTotalShortDistortion X o ≤ 1/3) :
    actualContactArea X o ≤ degreePriceBill X o+commonContactIncome X o := by
  let W := starTotalShortDistortion X o
  rcases le_or_gt W 0.196 with h | h0
  · apply uniform_paid_six_nine_two_of_intermediate_window hInner hX ho hd he hCount
      ⟨hLo,h⟩ 5.951285016 6.274408069 4.528177987 1.093617851 2.064177008 0.083901617 <;> norm_num
  rcases le_or_gt W 0.257 with h | h1
  · apply uniform_paid_six_nine_two_of_intermediate_window hInner hX ho hd he hCount
      ⟨h0.le,h⟩ 5.943049668 6.273967027 4.520260606 1.121160115 2.041600839 0.059137283 <;> norm_num
  apply uniform_paid_six_nine_two_of_intermediate_window hInner hX ho hd he hCount
    ⟨h1.le,hHi⟩ 5.89738092 6.271324419 4.476400049 1.15470054 2.012993153 0.034539285 <;> norm_num

#print axioms uniform_paid_six_nine_two_of_intermediate

end
end Erdos1084.PaperBUniform
