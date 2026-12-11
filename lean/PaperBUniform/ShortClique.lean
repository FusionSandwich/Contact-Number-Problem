import PaperBUniform.BarycentricVariance
import Mathlib.LinearAlgebra.Dimension.Finite

/-! Dot products in [1/5, 1/2] force a four-ray Gram matrix to be positive
definite. This rules out a four-clique both in the short graph and in
the graphs for the larger intermediate caps. -/

namespace Erdos1084.PaperBUniform

open Classical BigOperators Chain3D
open scoped RealInnerProductSpace

noncomputable section

private theorem short_gram_offdiag (a b h : ℝ) (h0 : -(3/20:ℝ) ≤ h) (h1 : h ≤ 3/20) :
    -(3/40:ℝ)*(a ^ 2 + b ^ 2) ≤ a * b * h := by
  by_cases hab : 0 ≤ a * b
  · have hg := mul_le_mul_of_nonneg_left h0 hab
    nlinarith only [hg,sq_nonneg (a-b)]
  · have hg := mul_le_mul_of_nonpos_left h1 (le_of_not_ge hab)
    nlinarith only [hg,sq_nonneg (a + b)]

private theorem short_gram_lower (v : Fin 4 → Pt) (hv : ∀ i, ‖v i‖ = 1)
    (hlo : ∀ i j, i ≠ j → (1 / 5 : ℝ) ≤ ⟪v i, v j⟫)
    (hhi : ∀ i j, i ≠ j → ⟪v i, v j⟫ ≤ (1 / 2 : ℝ))
    (a : Fin 4 → ℝ) :
    (1 / 5 : ℝ) * ∑ i, a i ^ 2 ≤ ‖barycenter a v‖ ^ 2 := by
  let b : Fin 4 → Fin 4 → ℝ := fun i j =>
    if i = j then (13 / 20 : ℝ) * a i ^ 2 else -(3/40:ℝ)*(a i ^ 2 + a j ^ 2)
  have hterm : ∀ i j, a i * a j * (7 / 20 : ℝ) + b i j ≤ a i * a j * ⟪v i, v j⟫ := by
    intro i j
    by_cases h : i = j
    · subst j
      rw [real_inner_self_eq_norm_sq, hv i]
      simp only [b, if_true]
      nlinarith
    · have hd := short_gram_offdiag (a i) (a j) (⟪v i, v j⟫ - 7 / 20)
        (by linarith only [hlo i j h]) (by linarith only [hhi i j h])
      simp only [b, if_neg h]
      linarith
  have hs := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin 4))) =>
    Finset.sum_le_sum fun j (_ : j ∈ (Finset.univ : Finset (Fin 4))) => hterm i j
  have ht : (∑ i, ∑ j, a i * a j * (7 / 20 : ℝ)) = (7/20)*(∑ i, a i) ^ 2 := by
    calc
      _ = ∑ i, a i * ((∑ j, a j) * (7/20 : ℝ)) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_mul,Finset.mul_sum]
        exact Finset.sum_congr rfl (fun j _ => mul_assoc (a i) (a j) _)
      _ = _ := by rw [← Finset.sum_mul]; ring
  have hdiag : (∑ i, ∑ j, b i j) = (1 / 5 : ℝ) * ∑ i, a i ^ 2 := by
    simp only [Fin.sum_univ_four]
    norm_num [b, Fin.ext_iff] <;> ring
  have hnorm : (∑ i, ∑ j, a i * a j * ⟪v i, v j⟫) = ‖barycenter a v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp_rw [barycenter, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, mul_assoc]
  simp_rw [Finset.sum_add_distrib] at hs
  rw [ht, hdiag, hnorm] at hs
  nlinarith [sq_nonneg (∑ i, a i)]

theorem no_four_clique_above_one_fifth (v : Fin 4 → Pt) (hv : ∀ i, ‖v i‖ = 1)
    (hlo : ∀ i j, i ≠ j → (1 / 5 : ℝ) ≤ ⟪v i, v j⟫)
    (hhi : ∀ i j, i ≠ j → ⟪v i, v j⟫ ≤ (1 / 2 : ℝ)) : False := by
  have hi : LinearIndependent ℝ v := by
    apply Fintype.linearIndependent_iff.mpr
    intro a ha i
    have hh := short_gram_lower v hv hlo hhi a
    change barycenter a v = 0 at ha
    rw [ha, norm_zero, zero_pow two_ne_zero] at hh
    have hle : a i ^ 2 ≤ ∑ j, a j ^ 2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg (a j)) (Finset.mem_univ i)
    nlinarith [sq_nonneg (a i)]
  have hdim := hi.fintype_card_le_finrank
  norm_num [Pt] at hdim

theorem no_short_four_clique (v : Fin 4 → Pt) (hv : ∀ i, ‖v i‖ = 1)
    (hlo : ∀ i j, i ≠ j → (1 / 3 : ℝ) ≤ ⟪v i, v j⟫)
    (hhi : ∀ i j, i ≠ j → ⟪v i, v j⟫ ≤ (1 / 2 : ℝ)) : False :=
  no_four_clique_above_one_fifth v hv (fun i j h => (by norm_num : (1/5:ℝ) ≤ 1/3).trans (hlo i j h)) hhi

#print axioms no_four_clique_above_one_fifth
#print axioms no_short_four_clique

end
end Erdos1084.PaperBUniform
