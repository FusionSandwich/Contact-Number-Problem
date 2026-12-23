import PaperBCompletion.QuadrilateralEndpoint

/-!
# Natural Gram-root interval and derived diagonal-threshold minimum

The lower family endpoint is explicitly constructed from the two lower
Gram roots. It is excluded by the actual strict-cap geometry, not supplied
as an assumed inadmissible or favourable endpoint.
-/

namespace Erdos1084.PaperBCompletion

open Set
open scoped RealInnerProductSpace

noncomputable def quadLowerRoot (x y : ℝ) : ℝ :=
  x*y-Real.sqrt ((1-x^2)*(1-y^2))

noncomputable def quadNaturalLo (x y u v : ℝ) : ℝ :=
  max (quadLowerRoot x y) (quadLowerRoot u v)

theorem quadGram_complete_square (x y z : ℝ) :
    quadGram x y z = (1-x^2)*(1-y^2)-(z-x*y)^2 := by
  unfold quadGram
  ring

theorem quad_root_radicand_nonneg (x y : ℝ)
    (hx0 : (1/3 : ℝ) ≤ x) (hx1 : x ≤ 1/2)
    (hy0 : (1/3 : ℝ) ≤ y) (hy1 : y ≤ 1/2) :
    0 ≤ (1-x^2)*(1-y^2) := by
  have hX : 0 ≤ 1-x^2 := by
    have hh := mul_nonneg (show 0 ≤ 1-x by linarith) (show 0 ≤ 1+x by linarith)
    nlinarith
  have hY : 0 ≤ 1-y^2 := by
    have hh := mul_nonneg (show 0 ≤ 1-y by linarith) (show 0 ≤ 1+y by linarith)
    nlinarith
  exact mul_nonneg hX hY

theorem quadLowerRoot_gram_zero (x y : ℝ)
    (hx0 : (1/3 : ℝ) ≤ x) (hx1 : x ≤ 1/2)
    (hy0 : (1/3 : ℝ) ≤ y) (hy1 : y ≤ 1/2) :
    quadGram x y (quadLowerRoot x y) = 0 := by
  have hs := Real.sq_sqrt (quad_root_radicand_nonneg x y hx0 hx1 hy0 hy1)
  rw [quadGram_complete_square]
  unfold quadLowerRoot
  nlinarith

theorem quadLowerRoot_gt_neg_one (x y : ℝ)
    (hx0 : (1/3 : ℝ) ≤ x) (hx1 : x ≤ 1/2)
    (hy0 : (1/3 : ℝ) ≤ y) (hy1 : y ≤ 1/2) :
    -1 < quadLowerRoot x y := by
  have hR := quad_root_radicand_nonneg x y hx0 hx1 hy0 hy1
  have hY : 0 ≤ 1-y^2 := by
    have hh := mul_nonneg (show 0 ≤ 1-y by linarith) (show 0 ≤ 1+y by linarith)
    nlinarith
  have hR1 : (1-x^2)*(1-y^2) ≤ 1 := by
    have hh := mul_le_mul (show 1-x^2 ≤ (1 : ℝ) by nlinarith [sq_nonneg x])
      (show 1-y^2 ≤ (1 : ℝ) by nlinarith [sq_nonneg y]) hY (by norm_num : (0 : ℝ) ≤ 1)
    nlinarith
  have hs := Real.sq_sqrt hR
  have hs0 := Real.sqrt_nonneg ((1-x^2)*(1-y^2))
  have hs1 : Real.sqrt ((1-x^2)*(1-y^2)) ≤ 1 := by nlinarith
  have hxy : 0 < x*y := mul_pos (by linarith) (by linarith)
  unfold quadLowerRoot
  linarith

/-- Every nonnegative Gram parameter lies above its explicit lower root. -/
theorem quadLowerRoot_le_of_gram_nonneg (x y z : ℝ)
    (hx0 : (1/3 : ℝ) ≤ x) (hx1 : x ≤ 1/2)
    (hy0 : (1/3 : ℝ) ≤ y) (hy1 : y ≤ 1/2)
    (hG : 0 ≤ quadGram x y z) : quadLowerRoot x y ≤ z := by
  have hs := Real.sq_sqrt (quad_root_radicand_nonneg x y hx0 hx1 hy0 hy1)
  have hs0 := Real.sqrt_nonneg ((1-x^2)*(1-y^2))
  rw [quadGram_complete_square] at hG
  by_contra hn
  have hh : z < x*y-Real.sqrt ((1-x^2)*(1-y^2)) := by
    exact lt_of_not_ge hn
  have hp : 0 <
      (x*y-z-Real.sqrt ((1-x^2)*(1-y^2)))*
      (x*y-z+Real.sqrt ((1-x^2)*(1-y^2))) := mul_pos (by linarith) (by linarith)
  nlinarith

theorem quadNaturalLo_gt_neg_one (x y u v : ℝ)
    (hx0 : (1/3 : ℝ) ≤ x) (hx1 : x ≤ 1/2)
    (hy0 : (1/3 : ℝ) ≤ y) (hy1 : y ≤ 1/2) :
    -1 < quadNaturalLo x y u v :=
  lt_of_lt_of_le (quadLowerRoot_gt_neg_one x y hx0 hx1 hy0 hy1) (le_max_left _ _)

theorem quadNaturalLo_gram_zero (x y u v : ℝ)
    (hx0 : (1/3 : ℝ) ≤ x) (hx1 : x ≤ 1/2)
    (hy0 : (1/3 : ℝ) ≤ y) (hy1 : y ≤ 1/2)
    (hu0 : (1/3 : ℝ) ≤ u) (hu1 : u ≤ 1/2)
    (hv0 : (1/3 : ℝ) ≤ v) (hv1 : v ≤ 1/2) :
    quadGram x y (quadNaturalLo x y u v) = 0 ∨
      quadGram u v (quadNaturalLo x y u v) = 0 := by
  unfold quadNaturalLo
  by_cases hh : quadLowerRoot x y ≤ quadLowerRoot u v
  · rw [max_eq_right hh]
    exact Or.inr (quadLowerRoot_gram_zero u v hu0 hu1 hv0 hv1)
  · rw [max_eq_left (le_of_lt (lt_of_not_ge hh))]
    exact Or.inl (quadLowerRoot_gram_zero x y hx0 hx1 hy0 hy1)

/-- Actual strict-cap geometry excludes the explicitly derived lower
endpoint of the canonical feasible family. -/
theorem quadNaturalLo_not_feasible (x y u v : ℝ)
    (hx0 : (1/3 : ℝ) ≤ x) (hx1 : x ≤ 1/2)
    (hy0 : (1/3 : ℝ) ≤ y) (hy1 : y ≤ 1/2)
    (hu0 : (1/3 : ℝ) ≤ u) (hu1 : u ≤ 1/2)
    (hv0 : (1/3 : ℝ) ≤ v) (hv1 : v ≤ 1/2) :
    quadNaturalLo x y u v ∉ quadFeasible x y u v (quadNaturalLo x y u v) (1/3) := by
  intro hz
  have hp := feasible_quad_grams_pos x y u v (quadNaturalLo x y u v)
    hx0 hx1 hy0 hy1 hu0 hu1 hv0 hv1
    (quadNaturalLo_gt_neg_one x y u v hx0 hx1 hy0 hy1) hz.1.2
    hz.2.1 hz.2.2.1 hz.2.2.2
  rcases quadNaturalLo_gram_zero x y u v hx0 hx1 hy0 hy1 hu0 hu1 hv0 hv1 with h | h
  · linarith [hp.1]
  · linarith [hp.2]

/-- Every actual feasible signed realization is in the natural family;
the lower-bound membership is derived from its actual Grams. -/
theorem quad_mem_natural_family (x y u v z : ℝ)
    (hx0 : (1/3 : ℝ) ≤ x) (hx1 : x ≤ 1/2)
    (hy0 : (1/3 : ℝ) ≤ y) (hy1 : y ≤ 1/2)
    (hu0 : (1/3 : ℝ) ≤ u) (hu1 : u ≤ 1/2)
    (hv0 : (1/3 : ℝ) ≤ v) (hv1 : v ≤ 1/2)
    (hz : z ≤ 1/3) (hG : 0 ≤ quadGram x y z) (hH : 0 ≤ quadGram u v z)
    (hop : ⟪quadTip x y 1 z,quadTip u v (-1) z⟫ ≤ (1/3 : ℝ)) :
    z ∈ quadFeasible x y u v (quadNaturalLo x y u v) (1/3) := by
  exact ⟨⟨max_le
    (quadLowerRoot_le_of_gram_nonneg x y z hx0 hx1 hy0 hy1 hG)
    (quadLowerRoot_le_of_gram_nonneg u v z hu0 hu1 hv0 hv1 hH),hz⟩,hG,hH,hop⟩

/-- Derived threshold minimum: no interval endpoint, favorable minimum,
monotonicity, concavity or boundary-location premise remains. -/
theorem quadFamily_threshold_minimum_exists (x y u v : ℝ)
    (hx0 : (1/3 : ℝ) ≤ x) (hx1 : x ≤ 1/2)
    (hy0 : (1/3 : ℝ) ≤ y) (hy1 : y ≤ 1/2)
    (hu0 : (1/3 : ℝ) ≤ u) (hu1 : u ≤ 1/2)
    (hv0 : (1/3 : ℝ) ≤ v) (hv1 : v ≤ 1/2)
    (hne : (quadFeasible x y u v (quadNaturalLo x y u v) (1/3)).Nonempty) :
    ∃ z ∈ quadFeasible x y u v (quadNaturalLo x y u v) (1/3),
      IsMinOn (quadFamilyArea x y u v)
        (quadFeasible x y u v (quadNaturalLo x y u v) (1/3)) z ∧
      (z=(1/3 : ℝ) ∨ ⟪quadTip x y 1 z,quadTip u v (-1) z⟫=(1/3 : ℝ)) := by
  obtain ⟨z,hz,hmin,hcases⟩ := quadFamily_boundary_minimum_exists x y u v
    (quadNaturalLo x y u v) (1/3) hx0 hx1 hy0 hy1 hu0 hu1 hv0 hv1
    (quadNaturalLo_gt_neg_one x y u v hx0 hx1 hy0 hy1) (le_refl _) hne
  refine ⟨z,hz,hmin,?_⟩
  rcases hcases with h | h | h
  · subst z
    exact False.elim (quadNaturalLo_not_feasible x y u v hx0 hx1 hy0 hy1 hu0 hu1 hv0 hv1 hz)
  · exact Or.inl h
  · exact Or.inr h

#print axioms quadNaturalLo_not_feasible
#print axioms quadFamily_threshold_minimum_exists

end Erdos1084.PaperBCompletion
