import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Paper B finite corner accounting

This module proves finite aggregation, incidence regrouping, five-angle valence,
and a concave reserve from an explicitly supplied truncation. Spherical embedding,
the pointwise triangle/atan inequality, actual corner incidence, and the existence
of a geometric truncation are premises, not conclusions of this module.
-/

namespace Erdos1084.PaperBCompletion

open scoped BigOperators

variable {F C V : Type*} [DecidableEq F] [DecidableEq C] [DecidableEq V]

/-- A joint per-face inequality pays all corner occurrences in one summation. -/
theorem joint_corner_sum (faces : Finset F) (corners : Finset C)
    (area : F → ℝ) (credit : F × C → ℝ) (base : ℝ)
    (hjoint : ∀ f ∈ faces, base + ∑ c ∈ corners, credit (f, c) ≤ area f) :
    (faces.card : ℝ) * base + ∑ o ∈ faces ×ˢ corners, credit o ≤
      ∑ f ∈ faces, area f := by
  have hs := Finset.sum_le_sum hjoint
  simpa [Finset.sum_add_distrib, Finset.sum_product] using hs

/-- Regroup the same occurrence credits by their actual assigned vertices. -/
theorem corner_regroup (occ : Finset (F × C)) (vertices : Finset V)
    (vertex : F × C → V) (credit : F × C → ℝ)
    (hmap : ∀ o ∈ occ, vertex o ∈ vertices) :
    (∑ v ∈ vertices, ∑ o ∈ occ.filter (fun o => vertex o = v), credit o) =
      ∑ o ∈ occ, credit o := by
  exact Finset.sum_fiberwise_of_maps_to hmap credit

/-- A selected set of vertices draws only from its disjoint occurrence fibres. -/
theorem vertex_reserve_sum (occ : Finset (F × C)) (vertices selected : Finset V)
    (vertex : F × C → V) (credit : F × C → ℝ) (reserve : ℝ)
    (hmap : ∀ o ∈ occ, vertex o ∈ vertices) (hsub : selected ⊆ vertices)
    (hnonneg : ∀ o ∈ occ, 0 ≤ credit o)
    (hreserve : ∀ v ∈ selected,
      reserve ≤ ∑ o ∈ occ.filter (fun o => vertex o = v), credit o) :
    (selected.card : ℝ) * reserve ≤ ∑ o ∈ occ, credit o := by
  have hs := Finset.sum_le_sum hreserve
  have hsubset :
      (∑ v ∈ selected, ∑ o ∈ occ.filter (fun o => vertex o = v), credit o) ≤
        ∑ v ∈ vertices, ∑ o ∈ occ.filter (fun o => vertex o = v), credit o := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub
    intro v hv hvs
    apply Finset.sum_nonneg
    intro o ho
    exact hnonneg o (Finset.mem_filter.mp ho).1
  calc
    (selected.card : ℝ) * reserve ≤
        ∑ v ∈ selected, ∑ o ∈ occ.filter (fun o => vertex o = v), credit o := by
      simpa using hs
    _ ≤ ∑ v ∈ vertices, ∑ o ∈ occ.filter (fun o => vertex o = v), credit o := hsubset
    _ = ∑ o ∈ occ, credit o := corner_regroup occ vertices vertex credit hmap

/-- The same joint corner account yields a single remaining-face area budget. -/
theorem shared_face_budget (faces : Finset F) (corners : Finset C)
    (vertices selected : Finset V) (vertex : F × C → V)
    (area : F → ℝ) (credit : F × C → ℝ) (base reserve other total : ℝ)
    (hjoint : ∀ f ∈ faces, base + ∑ c ∈ corners, credit (f, c) ≤ area f)
    (hmap : ∀ o ∈ faces ×ˢ corners, vertex o ∈ vertices)
    (hsub : selected ⊆ vertices)
    (hnonneg : ∀ o ∈ faces ×ˢ corners, 0 ≤ credit o)
    (hreserve : ∀ v ∈ selected,
      reserve ≤ ∑ o ∈ (faces ×ˢ corners).filter (fun o => vertex o = v), credit o)
    (hpartition : other + ∑ f ∈ faces, area f = total) :
    other ≤ total - (faces.card : ℝ) * base - (selected.card : ℝ) * reserve := by
  have h1 := joint_corner_sum faces corners area credit base hjoint
  have h2 := vertex_reserve_sum (faces ×ˢ corners) vertices selected vertex credit reserve
    hmap hsub hnonneg hreserve
  linarith

/-- A full angle fan with the strict short-triangle angle window has five corners. -/
theorem five_angle_fan {A : Type*} (s : Finset A) (angle : A → ℝ)
    (hlower : ∀ a ∈ s, Real.pi / 3 < angle a)
    (hupper : ∀ a ∈ s, angle a < Real.pi / 2)
    (hsum : ∑ a ∈ s, angle a = 2 * Real.pi) : s.card = 5 := by
  have hne : s.Nonempty := by
    by_contra hn
    have he : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
    simp only [he, Finset.sum_empty] at hsum
    nlinarith [Real.pi_pos]
  have hlo := Finset.sum_lt_sum_of_nonempty hne hlower
  have hup := Finset.sum_lt_sum_of_nonempty hne hupper
  have hlow : (s.card : ℝ) * (Real.pi / 3) < 2 * Real.pi := by
    simpa [hsum] using hlo
  have hupp : 2 * Real.pi < (s.card : ℝ) * (Real.pi / 2) := by
    simpa [hsum] using hup
  have hlt : (s.card : ℝ) < 6 := by
    apply (mul_lt_mul_iff_of_pos_right Real.pi_pos).mp
    nlinarith [hlow]
  have hgt : (4 : ℝ) < s.card := by
    apply (mul_lt_mul_iff_of_pos_right Real.pi_pos).mp
    nlinarith [hupp]
  have hnatlt : s.card < 6 := by exact_mod_cast hlt
  have hnatgt : 4 < s.card := by exact_mod_cast hgt
  omega

/-- Concavity and h(0)=0 provide the chord payment on [0, eta]. -/
theorem concave_reserve_chord (h : ℝ → ℝ) (eta q : ℝ) (heta : 0 < eta)
    (hc : ConcaveOn ℝ (Set.Icc 0 eta) h) (hzero : h 0 = 0)
    (hq : q ∈ Set.Icc 0 eta) : (q / eta) * h eta ≤ h q := by
  have hr0 : 0 ≤ q / eta := div_nonneg hq.1 heta.le
  have hr1 : q / eta ≤ 1 := (div_le_one heta).2 hq.2
  have hh := hc.2 (show (0 : ℝ) ∈ Set.Icc 0 eta from ⟨le_rfl, heta.le⟩)
    (show eta ∈ Set.Icc 0 eta from ⟨heta.le, le_rfl⟩)
    (sub_nonneg.mpr hr1) hr0 (by ring : 1 - q / eta + q / eta = 1)
  have hqeq : (q / eta) * eta = q := div_mul_cancel₀ q (ne_of_gt heta)
  simpa only [smul_eq_mul, hzero, mul_zero, zero_add, hqeq] using hh

/-- Exact finite reserve for any supplied nonnegative truncation of total eta. -/
theorem concave_excess_reserve {A : Type*} (s : Finset A) (q : A → ℝ)
    (h : ℝ → ℝ) (eta : ℝ) (heta : 0 < eta)
    (hc : ConcaveOn ℝ (Set.Icc 0 eta) h) (hzero : h 0 = 0)
    (hq : ∀ a ∈ s, q a ∈ Set.Icc 0 eta) (hsum : ∑ a ∈ s, q a = eta) :
    h eta ≤ ∑ a ∈ s, h (q a) := by
  calc
    h eta = (∑ a ∈ s, q a / eta) * h eta := by
      rw [← Finset.sum_div, hsum, div_self (ne_of_gt heta), one_mul]
    _ = ∑ a ∈ s, (q a / eta) * h eta := by rw [Finset.sum_mul]
    _ ≤ ∑ a ∈ s, h (q a) := by
      exact Finset.sum_le_sum fun a ha => concave_reserve_chord h eta (q a) heta hc hzero (hq a ha)

#print axioms joint_corner_sum
#print axioms corner_regroup
#print axioms vertex_reserve_sum
#print axioms shared_face_budget
#print axioms five_angle_fan
#print axioms concave_reserve_chord
#print axioms concave_excess_reserve

end Erdos1084.PaperBCompletion
