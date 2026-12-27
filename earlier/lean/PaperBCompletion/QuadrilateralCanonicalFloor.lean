import PaperBCompletion.QuadrilateralNaturalEndpoint
import PaperBCompletion.QuadrilateralAreaFlip
import PaperBCompletion.TriangleArea

/-!
# Derived quadrilateral floor for the actual canonical area formula

The feasible minimum, threshold location, alternate-diagonal additivity,
and triangle monotonicity are proved dependencies, not favourable inputs.
Geometric spherical-area identification and convex actual registration
remain separately stated obligations.
-/

namespace Erdos1084.PaperBCompletion

open Set
open scoped RealInnerProductSpace

noncomputable def quadIsoArea : ℝ := quadTriangleArea (1/2) (1/2) (1/3)

theorem triangleArea_threshold_floor (x y : ℝ)
    (hx0 : (1/3 : ℝ) ≤ x) (hx1 : x ≤ 1/2)
    (hy0 : (1/3 : ℝ) ≤ y) (hy1 : y ≤ 1/2) :
    quadIsoArea ≤ quadTriangleArea x y (1/3) := by
  have hX := triangleArea_antitone_third (1/3) y (by norm_num) (by norm_num) hy0 hy1
    ⟨hx0,hx1⟩ (show (1/2 : ℝ) ∈ Icc (1/3 : ℝ) (1/2) by norm_num) hx1
  rw [triangleArea_swap_ends (1/3) y (1/2),triangleArea_swap_ends (1/3) y x] at hX
  have hY := triangleArea_antitone_third (1/2) (1/3) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ⟨hy0,hy1⟩
    (show (1/2 : ℝ) ∈ Icc (1/3 : ℝ) (1/2) by norm_num) hy1
  rw [triangleArea_swap_last (1/2) (1/3) (1/2),triangleArea_swap_last (1/2) (1/3) y] at hY
  exact hY.trans hX

/-- The complete canonical explicit-formula floor. No area, minimizer,
endpoint, concavity, monotonicity or additivity hypothesis is assumed. -/
theorem canonical_quadrilateral_area_floor (x y u v z : ℝ)
    (hx0 : (1/3 : ℝ) ≤ x) (hx1 : x ≤ 1/2)
    (hy0 : (1/3 : ℝ) ≤ y) (hy1 : y ≤ 1/2)
    (hu0 : (1/3 : ℝ) ≤ u) (hu1 : u ≤ 1/2)
    (hv0 : (1/3 : ℝ) ≤ v) (hv1 : v ≤ 1/2)
    (hz1 : z≤1/3)
    (hG : 0≤quadGram x y z) (hH : 0≤quadGram u v z)
    (hop : ⟪quadTip x y 1 z,quadTip u v (-1) z⟫≤(1/3 : ℝ)) :
    2*quadIsoArea ≤ quadFamilyArea x y u v z := by
  have hzmem := quad_mem_natural_family x y u v z hx0 hx1 hy0 hy1 hu0 hu1 hv0 hv1
    hz1 hG hH hop
  obtain ⟨m,hm,hmin,hthreshold⟩ := quadFamily_threshold_minimum_exists x y u v
    hx0 hx1 hy0 hy1 hu0 hu1 hv0 hv1 ⟨z,hzmem⟩
  have hm0 : -1<m := lt_of_lt_of_le
    (quadNaturalLo_gt_neg_one x y u v hx0 hx1 hy0 hy1) hm.1.1
  have hmpos := feasible_quad_grams_pos x y u v m hx0 hx1 hy0 hy1 hu0 hu1 hv0 hv1
    hm0 hm.1.2 hm.2.1 hm.2.2.1 hm.2.2.2
  have hcompare : quadFamilyArea x y u v m ≤ quadFamilyArea x y u v z := hmin hzmem
  have hfloor : 2*quadIsoArea ≤ quadFamilyArea x y u v m := by
    rcases hthreshold with h | h
    · rw [h,quadFamilyArea]
      have h1 := triangleArea_threshold_floor x y hx0 hx1 hy0 hy1
      have h2 := triangleArea_threshold_floor u v hu0 hu1 hv0 hv1
      linarith only [h1,h2]
    · have hflip := canonical_quad_area_flip x y u v m hx0 hx1 hy0 hy1 hu0 hu1 hv0 hv1
        hm0 hm.1.2 hmpos.1 hmpos.2
      rw [h] at hflip
      rw [hflip]
      have h1 := triangleArea_threshold_floor x u hx0 hx1 hu0 hu1
      have h2 := triangleArea_threshold_floor y v hy0 hy1 hv0 hv1
      linarith only [h1,h2]
  exact hfloor.trans hcompare

#print axioms triangleArea_threshold_floor
#print axioms canonical_quadrilateral_area_floor

end Erdos1084.PaperBCompletion
