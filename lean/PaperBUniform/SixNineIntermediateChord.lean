import PaperBUniform.SixEightDistorted
import PaperBUniform.IntermediateLensDerivative
import PaperBUniform.ShortDistortionChord

/-! The quarter-dot census leaves at most one nonshort lens at the
intermediate cap. The short lenses pay a common affine charge that
decreases with the sum of the original dot deficits. -/
namespace Erdos1084.PaperBUniform

open Classical Set Finset BigOperators MeasureTheory Chain3D Chain3D.PaperB PaperBCompletion
open scoped RealInnerProductSpace

noncomputable section

private theorem nine_intermediate_lens_chord {p : ℝ} (hp : p ∈ Icc (1/3:ℝ) (1/2)) :
    intermediateLensEndpoint 0.7906 p ≤ 0.154239-(6*(0.154239-0.029461))*(1/2-p) := by
  let a : ℝ := 6*(1/2-p)
  have ha : 0 ≤ a := by dsimp [a]; linarith only [hp.2]
  have hb : 0 ≤ 1-a := by dsimp [a]; linarith only [hp.1]
  have H := (intermediate_lens_convexOn 0.7906 (by norm_num) (by norm_num) (by norm_num)).2
    (show (1/3:ℝ) ∈ Icc (1/3:ℝ) (1/2) by constructor <;> norm_num)
    (show (1/2:ℝ) ∈ Icc (1/3:ℝ) (1/2) by constructor <;> norm_num)
    ha hb (show a+(1-a)=1 by ring)
  simp only [smul_eq_mul] at H
  rw [show a*(1/3)+(1-a)*(1/2)=p by dsimp [a]; ring] at H
  have h := H.trans (add_le_add (mul_le_mul_of_nonneg_left eightLens_third ha)
    (mul_le_mul_of_nonneg_left eightLens_half hb))
  dsimp [a] at h
  linarith only [h]

theorem actual_nine_intermediate_free_chord {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (hd : contactDegree X o = 6)
    (he : (contactShortGraph X o).edgeFinset.card = 9) :
    solidAngle.real (intermediateFree X o 0.7906) ≤
      (12*0.7906-8)*Real.pi+9*0.154239+0.029461-0.748668*starTotalShortDistortion X o := by
  let A := intermediateCaps X o 0.7906
  let cost (p : StarIndexPair X o) := solidAngle.real (A p.1 ∩ A p.2)
  let Q := starQuarterPairs X o
  let S := actualRShortPairs X o
  have hSQ : S ⊆ Q := by
    intro p hp
    have H := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,H.2.1⟩,
      (by norm_num : (1/4:ℝ) ≤ 1/3).trans_lt H.2.2.2⟩
  have hCard : S.card = 9 := (actual_R_short_pairs_card X o).trans he
  have hQ := star_quarter_pairs_card_le_ten hX hd
  have hU : (Q \ S).card ≤ 1 := by
    have H := Finset.card_sdiff_add_card_eq_card hSQ
    change Q.card ≤ 10 at hQ
    omega
  have hPair : finiteCapPairSum solidAngle A = ∑ p ∈ upperIndexPairs _, cost p := by
    rw [upperIndexPairs,Finset.sum_filter,Fintype.sum_prod_type]
    rfl
  have hQsum : (∑ p ∈ upperIndexPairs _, cost p) = ∑ p ∈ Q, cost p := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro p hp hpQ
    exact quarter_lens_null p (le_of_not_gt fun h => hpQ (Finset.mem_filter.mpr ⟨hp,h⟩))
  have hLens (p : StarIndexPair X o) (b : ℝ) (hb₀ : 2*(0.7906:ℝ)^2-1 ≤ b)
      (hb₁ : b ≤ 1/2) (hp : starPairDot p ≤ b) :
      cost p ≤ intermediateLensEndpoint 0.7906 b :=
    actual_param_lens_upper 0.7906 b (by norm_num) (by norm_num) hb₀ hb₁ _ _
      (contactStarRay_norm _) (contactStarRay_norm _) hp
  have hS : (∑ p ∈ S, cost p) ≤
      9*0.154239-0.748668*starTotalShortDistortion X o := by
    calc
      _ ≤ ∑ p ∈ S, (0.154239-0.748668*starShortDistortion p) := by
        apply Finset.sum_le_sum
        intro p hp
        have hB := star_short_distortion_bounds hX p hp
        have hp' : starPairDot p ∈ Icc (1/3:ℝ) (1/2) := by
          unfold starShortDistortion at hB
          exact ⟨by linarith only [hB.2], by linarith only [hB.1]⟩
        have HC := (hLens p (starPairDot p)
          ((by norm_num : 2*(0.7906:ℝ)^2-1 ≤ 1/3).trans hp'.1) hp'.2 le_rfl).trans
          (nine_intermediate_lens_chord hp')
        unfold starShortDistortion
        linarith only [HC]
      _ = _ := by
        rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,hCard,← Finset.mul_sum] <;> rfl
  have hUsum : (∑ p ∈ Q \ S, cost p) ≤ (0.029461:ℝ) := by
    calc
      _ ≤ ∑ _p ∈ Q \ S, (0.029461:ℝ) := by
        apply Finset.sum_le_sum
        intro p hp
        have hpQ := (Finset.mem_sdiff.mp hp).1
        have hpIndex : p.1 < p.2 :=
          (Finset.mem_filter.mp (Finset.mem_filter.mp hpQ).1).2
        have hpDot : starPairDot p ≤ 1/3 := by
          apply le_of_not_gt
          intro h
          exact (Finset.mem_sdiff.mp hp).2 (Finset.mem_filter.mpr
            ⟨Finset.mem_univ _,hpIndex,
              fun eq => hpIndex.ne ((actualRCapEnumeration X o).injective eq),h⟩)
        exact (hLens p (1/3) (by norm_num) (by norm_num) hpDot).trans eightLens_third
      _ ≤ _ := by
        rw [Finset.sum_const,nsmul_eq_mul]
        have H : ((Q \ S).card:ℝ) ≤ 1 := by exact_mod_cast hU
        linarith only [H]
  have H := intermediate_free_pair_upper X o 0.7906 (by norm_num) (by norm_num)
  change _ ≤ 4*Real.pi-(contactDeg X o:ℝ)*(2*Real.pi*(1-0.7906))+
    finiteCapPairSum solidAngle A at H
  rw [show contactDeg X o = 6 from hd,hPair,hQsum,← Finset.sum_sdiff hSQ] at H
  norm_num only [Nat.cast_ofNat] at H
  linarith only [H,hS,hUsum]

#print axioms actual_nine_intermediate_free_chord

end
end Erdos1084.PaperBUniform
