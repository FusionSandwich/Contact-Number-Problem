import Chain3D.PaperBHubIncome
import PaperBCompletion.WheelOriginalPairBridge

/-! A distorted short pair pays at the original common-contact site.
The distance breakpoint selects the existing four- or five-recipient
bound. The general estimate is also valid for a longer upper distance
used as the endpoint of an interval certificate. -/
namespace Erdos1084.PaperBUniform

open Classical Chain3D Chain3D.PaperB PaperBCompletion
open scoped RealInnerProductSpace

theorem distorted_short_pair_credit {X : Finset Pt} (hX : UnitSeparated X)
    (o : Pt) (ho : o ∈ X) (x z : ContactStarVertex X o)
    (hshort : (1/3 : ℝ) ≤ ⟪contactStarRay x, contactStarRay z⟫)
    (hstrict : ⟪contactStarRay x, contactStarRay z⟫ < (1/2 : ℝ))
    (U : ℝ) (hU0 : ‖z.val-x.val‖ ≤ U) (hU1 : U ≤ 7/6) :
    z.val ∈ nearNoncontacts X x.val ∧
      min (physicalDiskArea (16/15) / 5) (physicalDiskArea U / 4) ≤
        commonContactCredit X o x.val z.val := by
  have hnorm := contactStar_pair_distorted x z hstrict
  have hnormmax : ‖z.val-x.val‖ ≤ (7/6 : ℝ) := by
    apply le_of_pow_le_pow_left₀ two_ne_zero (by norm_num)
    exact (contactStar_pair_ordinary x z hshort).trans (by norm_num)
  have hm : z.val ∈ nearNoncontacts X x.val :=
    Finset.mem_filter.mpr ⟨contactStarVertex_mem z, hnorm, hnormmax⟩
  have hhub : o ∈ pairCommonHubs X x.val z.val := by
    simp [pairCommonHubs, contactNeighbors, ho, dist_comm o x.val, dist_comm o z.val,
      contactStarVertex_dist x, contactStarVertex_dist z]
  refine ⟨hm,?_⟩
  by_cases hb : (16/15 : ℝ) ≤ ‖z.val-x.val‖
  · have H := actual_commonContactCredit_lower_four X hX o x.val z.val hm hb hhub
    rw [endpointDiskArea_eq_physical] at H
    have harea := physicalDiskArea_antitone ⟨hnorm.le, hnormmax⟩
      ⟨hnorm.le.trans hU0, hU1⟩ hU0
    exact (min_le_right _ _).trans ((div_le_div_of_nonneg_right harea (by norm_num)).trans H)
  · have H := actual_commonContactCredit_lower_five X hX o x.val z.val hm hhub
    rw [endpointDiskArea_eq_physical] at H
    have harea := physicalDiskArea_antitone ⟨hnorm.le, hnormmax⟩
      ⟨by norm_num, by norm_num⟩ (le_of_lt (lt_of_not_ge hb))
    exact (min_le_left _ _).trans ((div_le_div_of_nonneg_right harea (by norm_num)).trans H)

#print axioms distorted_short_pair_credit
end Erdos1084.PaperBUniform
