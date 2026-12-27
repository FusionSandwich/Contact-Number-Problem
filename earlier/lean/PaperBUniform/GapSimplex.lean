import PaperBUniform.FiveGapPositivePart
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-! A common bound for latitude sums when lower bounds are known for
each gap. The remaining full turn can be charged to one gap. The same
choice is used across the integral, allowing the one-gap costs to be
certified separately. -/
namespace Erdos1084.PaperBUniform

open Finset
open scoped BigOperators

private theorem positive_part_chord {l x r w : ℝ} (hl : l ≤ x) (hr : x ≤ r) :
    (r-l)*max 0 (x-w) ≤ (r-x)*max 0 (l-w)+(x-l)*max 0 (r-w) := by
  have h₀ := sub_nonneg.mpr hr
  have h₁ := sub_nonneg.mpr hl
  by_cases hx : w ≤ x
  · rw [max_eq_right (sub_nonneg.mpr hx)]
    calc
      (r-l)*(x-w) = (r-x)*(l-w)+(x-l)*(r-w) := by ring
      _ ≤ _ := add_le_add
        (mul_le_mul_of_nonneg_left (le_max_right _ _) h₀)
        (mul_le_mul_of_nonneg_left (le_max_right _ _) h₁)
  · rw [max_eq_left (sub_nonpos.mpr (le_of_not_ge hx)),mul_zero]
    exact add_nonneg (mul_nonneg h₀ (le_max_left _ _)) (mul_nonneg h₁ (le_max_left _ _))

theorem weighted_positive_part_chord {I : Type*} [Fintype I]
    (weight cut : I → ℝ) (hWeight : ∀ i, 0 ≤ weight i)
    {l x r : ℝ} (hl : l ≤ x) (hr : x ≤ r) :
    (r-l)*(∑ i, weight i*max 0 (x-cut i)) ≤
      (r-x)*(∑ i, weight i*max 0 (l-cut i))+(x-l)*(∑ i, weight i*max 0 (r-cut i)) := by
  rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  calc
    _ = weight i*((r-l)*max 0 (x-cut i)) := by ring
    _ ≤ weight i*((r-x)*max 0 (l-cut i)+(x-l)*max 0 (r-cut i)) :=
      mul_le_mul_of_nonneg_left (positive_part_chord hl hr) (hWeight i)
    _ = _ := by ring

/-- A nonnegative gap increment is bounded by a common turn budget.
The cost bound needs only the five configurations that spend that
entire budget in one gap. -/
theorem weighted_five_gap_simplex_bound {I : Type*} [Fintype I]
    (w : I → ℝ) (cut : I → Fin 5 → ℝ) (l g : Fin 5 → ℝ) (T U : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hl : ∀ j, l j ≤ g j)
    (hsum : (∑ j, g j) ≤ (∑ j, l j)+T)
    (hTip : ∀ k : Fin 5,
      (∑ j : Fin 5, ∑ i, w i*max 0 (l j-cut i j)) +
        (∑ i, w i*max 0 (l k+T-cut i k)) -
        (∑ i, w i*max 0 (l k-cut i k)) ≤ U) :
    (∑ i, w i*(∑ j : Fin 5, max 0 (g j-cut i j))) ≤ U := by
  classical
  let F (j : Fin 5) (x : ℝ) := ∑ i, w i*max 0 (x-cut i j)
  let B := ∑ j : Fin 5, F j (l j)
  let D (j : Fin 5) := g j-l j
  have hD (j : Fin 5) : 0 ≤ D j := sub_nonneg.mpr (hl j)
  have hDsum : (∑ j, D j) ≤ T := by
    unfold D
    rw [Finset.sum_sub_distrib]
    linarith only [hsum]
  have hT : 0 ≤ T := (Finset.sum_nonneg fun j _ => hD j).trans hDsum
  have hDj (j : Fin 5) : D j ≤ T :=
    (Finset.single_le_sum (fun k _ => hD k) (Finset.mem_univ j)).trans hDsum
  have hMono (j : Fin 5) : F j (l j) ≤ F j (l j+T) := by
    apply Finset.sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_left
      (max_le_max le_rfl (by linarith only [hT])) (hw i)
  have hB : B ≤ U := by
    have h := hTip 0
    change B+F 0 (l 0+T)-F 0 (l 0) ≤ U at h
    linarith only [h,hMono 0]
  have hTarget : (∑ j : Fin 5, F j (g j)) ≤ U := by
    by_cases hT₀ : T = 0
    · have he (j : Fin 5) : g j = l j := by
        have h₁ := hDj j
        change g j-l j ≤ T at h₁
        linarith only [h₁,hT₀,hl j]
      simp_rw [he]
      exact hB
    have hT' : 0 < T := lt_of_le_of_ne hT (Ne.symm hT₀)
    have hBound (j : Fin 5) : T*F j (g j) ≤ T*F j (l j)+D j*(U-B) := by
      have hG : g j ≤ l j+T := by have h := hDj j; dsimp only [D] at h; linarith only [h]
      have H := weighted_positive_part_chord w (fun i => cut i j) hw (hl j) hG
      change ((l j+T)-l j)*F j (g j) ≤
        ((l j+T)-g j)*F j (l j)+(g j-l j)*F j (l j+T) at H
      have hInc : F j (l j+T)-F j (l j) ≤ U-B := by
        have hr := hTip j
        change B+F j (l j+T)-F j (l j) ≤ U at hr
        linarith only [hr]
      have hPay := mul_le_mul_of_nonneg_left hInc (hD j)
      dsimp only [D] at hPay ⊢
      nlinarith only [H,hPay]
    have hSum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 5))) fun j _ => hBound j
    rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,←Finset.sum_mul] at hSum
    change T*(∑ j : Fin 5, F j (g j)) ≤ T*B+(∑ j, D j)*(U-B) at hSum
    have hPay := mul_le_mul_of_nonneg_right hDsum (sub_nonneg.mpr hB)
    apply (mul_le_mul_iff_of_pos_left hT').mp
    nlinarith only [hSum,hPay]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact hTarget

#print axioms weighted_five_gap_simplex_bound

end Erdos1084.PaperBUniform
