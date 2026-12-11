import PaperBCompletion.QuadrilateralCalculus

/-!
# Derived boundary location of a feasible quadrilateral area minimum

The compact family, minimum, nondegeneracy, and strict concavity come from
the actual constructed family and differentiated arctan formula. No area
monotonicity, unimodality, favourable minimizer, or endpoint location is
supplied as a hypothesis.
-/

namespace Erdos1084.PaperBCompletion

open Set
open scoped RealInnerProductSpace Topology

theorem strictConcaveOn_symmetric_interval_no_minimum (f : ℝ → ℝ) (z δ : ℝ)
    (hδ : 0 < δ) (hf : StrictConcaveOn ℝ (Icc (z-δ) (z+δ)) f) :
    ¬ IsMinOn f (Icc (z-δ) (z+δ)) z := by
  intro hmin
  have hl : z-δ ∈ Icc (z-δ) (z+δ) := ⟨le_rfl,by linarith⟩
  have hr : z+δ ∈ Icc (z-δ) (z+δ) := ⟨by linarith,le_rfl⟩
  have hh := hf.2 hl hr (show z-δ ≠ z+δ by linarith)
    (by norm_num : (0 : ℝ) < 1/2) (by norm_num : (0 : ℝ) < 1/2)
    (by norm_num : (1/2 : ℝ)+(1/2 : ℝ)=1)
  simp only [smul_eq_mul] at hh
  have hmid : (1/2 : ℝ)*(z-δ)+(1/2 : ℝ)*(z+δ)=z := by ring
  rw [hmid] at hh
  have hml := hmin hl
  have hmr := hmin hr
  change f z ≤ f (z-δ) at hml
  change f z ≤ f (z+δ) at hmr
  nlinarith

/-- A canonical feasible area minimum touches one interval endpoint or
the OTHER long-diagonal threshold. Its location is derived, not assumed.
Eliminating the natural lower interval endpoint and identifying the actual
spherical area are separate remaining bridges. -/
theorem quadFamily_boundary_minimum_exists (x y u v lo hi : ℝ)
    (hx0 : (1/3 : ℝ) ≤ x) (hx1 : x ≤ 1/2)
    (hy0 : (1/3 : ℝ) ≤ y) (hy1 : y ≤ 1/2)
    (hu0 : (1/3 : ℝ) ≤ u) (hu1 : u ≤ 1/2)
    (hv0 : (1/3 : ℝ) ≤ v) (hv1 : v ≤ 1/2)
    (hlo : -1 < lo) (hhi : hi ≤ 1/3)
    (hne : (quadFeasible x y u v lo hi).Nonempty) :
    ∃ z ∈ quadFeasible x y u v lo hi,
      IsMinOn (quadFamilyArea x y u v) (quadFeasible x y u v lo hi) z ∧
      (z=lo ∨ z=hi ∨ ⟪quadTip x y 1 z,quadTip u v (-1) z⟫=(1/3 : ℝ)) := by
  obtain ⟨z,hz,hmin,hG,hH⟩ := quadFamily_nondegenerate_minimum_exists x y u v lo hi
    hx0 hx1 hy0 hy1 hu0 hu1 hv0 hv1 hlo hhi hne
  refine ⟨z,hz,hmin,?_⟩
  by_cases hl : z=lo
  · exact Or.inl hl
  by_cases hh : z=hi
  · exact Or.inr (Or.inl hh)
  by_cases hd : ⟪quadTip x y 1 z,quadTip u v (-1) z⟫=(1/3 : ℝ)
  · exact Or.inr (Or.inr hd)
  exfalso
  have hloz : lo < z := lt_of_le_of_ne hz.1.1 (Ne.symm hl)
  have hzhi : z < hi := lt_of_le_of_ne hz.1.2 hh
  have hdot : ⟪quadTip x y 1 z,quadTip u v (-1) z⟫ < (1/3 : ℝ) :=
    lt_of_le_of_ne hz.2.2.2 hd
  let O : Set ℝ := {t | lo<t ∧ t<hi ∧ 0<quadGram x y t ∧ 0<quadGram u v t ∧
    ⟪quadTip x y 1 t,quadTip u v (-1) t⟫ < (1/3 : ℝ)}
  have hS : ∀ t ∈ Ioo lo hi, -1<t ∧ t<1 := by
    intro t ht
    exact ⟨lt_trans hlo ht.1,lt_trans ht.2 (by linarith)⟩
  have hcDot : ContinuousOn
      (fun t => ⟪quadTip x y 1 t,quadTip u v (-1) t⟫) (Ioo lo hi) :=
    (continuousOn_quadTip _ x y 1 hS).inner (continuousOn_quadTip _ u v (-1) hS)
  have hopenDot := hcDot.isOpen_inter_preimage isOpen_Ioo
    (isOpen_Iio : IsOpen (Iio (1/3 : ℝ)))
  have hopenG : IsOpen {t | 0<quadGram x y t} :=
    isOpen_lt continuous_const (continuous_quadGram x y)
  have hopenH : IsOpen {t | 0<quadGram u v t} :=
    isOpen_lt continuous_const (continuous_quadGram u v)
  have hopen : IsOpen O := by
    convert (hopenDot.inter hopenG).inter hopenH using 1
    ext t
    simp [O,and_assoc,and_left_comm,and_comm]
  have hzO : z ∈ O := ⟨hloz,hzhi,hG,hH,hdot⟩
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp (hopen.mem_nhds hzO)
  let δ := ε/2
  have hδ : 0<δ := div_pos hε (by norm_num)
  have hsub : Icc (z-δ) (z+δ) ⊆ O := by
    intro t ht
    apply hball
    rw [Metric.mem_ball,Real.dist_eq]
    apply abs_lt.mpr
    dsimp [δ] at ht
    rcases ht with ⟨ht0,ht1⟩
    constructor <;> linarith
  have hOK : O ⊆ quadFeasible x y u v lo hi := by
    intro t ht
    exact ⟨⟨le_of_lt ht.1,le_of_lt ht.2.1⟩,
      le_of_lt ht.2.2.1,le_of_lt ht.2.2.2.1,le_of_lt ht.2.2.2.2⟩
  have hc1 : StrictConcaveOn ℝ (Icc (z-δ) (z+δ)) (quadTriangleArea x y) := by
    apply quadTriangleArea_strictConcaveOn _ x y (convex_Icc _ _) hx0 hx1 hy0 hy1
    intro t ht
    have ho := hsub ht
    exact ⟨lt_trans hlo ho.1,ho.2.2.1⟩
  have hc2 : StrictConcaveOn ℝ (Icc (z-δ) (z+δ)) (quadTriangleArea u v) := by
    apply quadTriangleArea_strictConcaveOn _ u v (convex_Icc _ _) hu0 hu1 hv0 hv1
    intro t ht
    have ho := hsub ht
    exact ⟨lt_trans hlo ho.1,ho.2.2.2.1⟩
  have hc : StrictConcaveOn ℝ (Icc (z-δ) (z+δ)) (quadFamilyArea x y u v) :=
    hc1.add hc2
  have hm : IsMinOn (quadFamilyArea x y u v) (Icc (z-δ) (z+δ)) z := by
    intro t ht
    exact hmin (hOK (hsub ht))
  exact strictConcaveOn_symmetric_interval_no_minimum _ z δ hδ hc hm

#print axioms quadFamily_boundary_minimum_exists

end Erdos1084.PaperBCompletion
