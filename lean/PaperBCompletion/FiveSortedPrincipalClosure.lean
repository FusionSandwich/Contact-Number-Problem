import PaperBCompletion.TriangleExcess
import Mathlib.Tactic.FinCases

/-! Actual cyclic gap accounting: sorted five separated arguments have no
large wrap gap. No principal-angle closure is assumed. -/
namespace Erdos1084.PaperBCompletion
open scoped BigOperators

noncomputable def fivePositiveGap (a : Fin 5 → ℝ) : Fin 5 → ℝ :=
  ![a 1-a 0, a 2-a 1, a 3-a 2, a 4-a 3, a 0+2*Real.pi-a 4]

theorem five_sorted_args_principal_closure
    (a : Fin 5 → ℝ) (ha : StrictMono a)
    (hrange : ∀ i, -Real.pi < a i ∧ a i ≤ Real.pi)
    (hcos : ∀ i, Real.cos (a (i+1)-a i) ≤ (7/16 : ℝ)) :
    ∑ i : Fin 5, Real.arccos (Real.cos (a (i+1)-a i)) = 2*Real.pi := by
  have h01 := ha (show (0 : Fin 5) < 1 by decide)
  have h12 := ha (show (1 : Fin 5) < 2 by decide)
  have h23 := ha (show (2 : Fin 5) < 3 by decide)
  have h34 := ha (show (3 : Fin 5) < 4 by decide)
  have hgpos : ∀ i, 0 < fivePositiveGap a i := by
    intro i
    fin_cases i
    · change 0 < a 1-a 0; linarith
    · change 0 < a 2-a 1; linarith
    · change 0 < a 3-a 2; linarith
    · change 0 < a 4-a 3; linarith
    · change 0 < a 0+2*Real.pi-a 4; linarith [(hrange 0).1,(hrange 4).2]
  have hsum : ∑ i : Fin 5, fivePositiveGap a i = 2*Real.pi := by
    simp [Fin.sum_univ_succ,fivePositiveGap]
  have hperiod : ∀ i, Real.cos (fivePositiveGap a i) = Real.cos (a (i+1)-a i) := by
    intro i
    fin_cases i
    · rfl
    · rfl
    · rfl
    · rfl
    · change Real.cos (a 0+2*Real.pi-a 4) = Real.cos (a 0-a 4)
      convert Real.cos_add_two_pi (a 0-a 4) using 1 <;> ring
  have hglower : ∀ i, Real.pi/3 < fivePositiveGap a i := by
    intro i
    by_contra H
    have Hle : fivePositiveGap a i ≤ Real.pi/3 := le_of_not_gt H
    have Hc := Real.cos_le_cos_of_nonneg_of_le_pi (hgpos i).le
      (show Real.pi/3 ≤ Real.pi by linarith [Real.pi_pos]) Hle
    rw [Real.cos_pi_div_three,hperiod i] at Hc
    linarith [hcos i]
  have hgupper : ∀ i, fivePositiveGap a i ≤ Real.pi := by
    have H0 := hglower 0
    have H1 := hglower 1
    have H2 := hglower 2
    have H3 := hglower 3
    have H4 := hglower 4
    simp [Fin.sum_univ_succ,fivePositiveGap] at hsum H0 H1 H2 H3 H4
    intro i
    fin_cases i <;> norm_num [fivePositiveGap] <;> linarith [Real.pi_pos]
  calc
    _ = ∑ i : Fin 5, fivePositiveGap a i := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← hperiod i,Real.arccos_cos (hgpos i).le (hgupper i)]
    _ = _ := hsum

#print axioms five_sorted_args_principal_closure
end Erdos1084.PaperBCompletion

