import Chain3D.Statement
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! Weighted Euclidean variance bounds used for the exposed-sector proof. -/

namespace Erdos1084.PaperBUniform

open BigOperators Chain3D
open scoped RealInnerProductSpace

noncomputable section

variable {n : ℕ}

def barycenter (w : Fin n → ℝ) (v : Fin n → Pt) : Pt := ∑ i, w i • v i

def normMoment (w : Fin n → ℝ) (v : Fin n → Pt) : ℝ := ∑ i, w i * ‖v i‖ ^ 2

private theorem barycenter_inner (w : Fin n → ℝ) (v : Fin n → Pt) (p : Pt) :
    ⟪p, barycenter w v⟫ = ∑ i, w i * ⟪p, v i⟫ := by
  simp only [barycenter, inner_sum, real_inner_smul_right]

theorem barycenter_variance (w : Fin n → ℝ) (v : Fin n → Pt)
    (hweight : ∑ i, w i = 1) (p : Pt) :
    (∑ i, w i * ‖p - v i‖ ^ 2) =
      ‖p‖ ^ 2 - 2 * ⟪p, barycenter w v⟫ + normMoment w v := by
  calc
    _ = ∑ i, (w i * ‖p‖ ^ 2 - 2 * (w i * ⟪p, v i⟫) + w i * ‖v i‖ ^ 2) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [norm_sub_sq_real]
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, hweight, one_mul,
        ← Finset.mul_sum, ← barycenter_inner]
      rfl

theorem barycenter_centered_variance (w : Fin n → ℝ) (v : Fin n → Pt)
    (hweight : ∑ i, w i = 1) :
    (∑ i, w i * ‖barycenter w v - v i‖ ^ 2) = normMoment w v - ‖barycenter w v‖ ^ 2 := by
  rw [barycenter_variance w v hweight, real_inner_self_eq_norm_sq]
  ring

theorem barycenter_pair_variance (w : Fin n → ℝ) (v : Fin n → Pt)
    (hweight : ∑ i, w i = 1) :
    (∑ i, ∑ j, w i * (w j * ‖v i - v j‖ ^ 2)) =
      2 * (normMoment w v - ‖barycenter w v‖ ^ 2) := by
  simp_rw [← Finset.mul_sum, barycenter_variance w v hweight]
  have hinner : (∑ i, w i * ⟪v i, barycenter w v⟫) = ‖barycenter w v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, barycenter_inner w v (barycenter w v)]
    exact Finset.sum_congr rfl (fun i _ => congrArg (fun t : ℝ => w i * t) (real_inner_comm _ _))
  calc
    _ = ∑ i, (w i * ‖v i‖ ^ 2 - 2 * (w i * ⟪v i, barycenter w v⟫) +
      w i * normMoment w v) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hinner,
        ← Finset.sum_mul, hweight, one_mul]
      unfold normMoment
      ring

/-- In an n-point simplex whose edges have squared length at most L, the
weighted variance is at most (1 - 1/n)L/2. -/
theorem barycenter_variance_le (w : Fin n → ℝ) (v : Fin n → Pt)
    (hn : 0 < n) (hweight : ∑ i, w i = 1) (hw : ∀ i, 0 ≤ w i)
    (L : ℝ) (hL : 0 ≤ L) (hedge : ∀ i j, ‖v i - v j‖ ^ 2 ≤ L) :
    normMoment w v - ‖barycenter w v‖ ^ 2 ≤ (1 - 1 / (n : ℝ)) * L / 2 := by
  have hdiag : (1 : ℝ) / n ≤ ∑ i, w i ^ 2 := by
    apply (div_le_iff₀ (by exact_mod_cast hn : (0 : ℝ) < n)).2
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ w (fun _ => (1 : ℝ))
    simpa [hweight] using h
  have hsum : (∑ i, ∑ j, w i * (w j * ‖v i - v j‖ ^ 2)) ≤
      ∑ i, w i * (1 - w i) * L := by
    apply Finset.sum_le_sum
    intro i _
    calc
      _ ≤ ∑ j, (w i * (w j * L) - if j = i then w i ^ 2 * L else 0) := by
        apply Finset.sum_le_sum
        intro j _
        by_cases h : j = i
        · subst j
          simp [pow_two, mul_assoc]
        · rw [if_neg h, sub_zero]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hedge i j) (hw j)) (hw i)
      _ = _ := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hweight]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, one_mul]
        ring
  have htot : (∑ i, w i * (1 - w i) * L) = (1 - ∑ i, w i ^ 2) * L := by
    simp_rw [← Finset.sum_mul, mul_sub, mul_one, ← pow_two, Finset.sum_sub_distrib, hweight]
  rw [barycenter_pair_variance w v hweight, htot] at hsum
  have hmono := mul_le_mul_of_nonneg_right (sub_le_sub_left hdiag (1 : ℝ)) hL
  linarith

#print axioms barycenter_variance_le

end
end Erdos1084.PaperBUniform
