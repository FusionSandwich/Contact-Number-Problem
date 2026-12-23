import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Actual normalized pairs enter the strict cap

All vectors below belong to actual Euclidean three-space. The strict norm
inequality is derived from the squared-norm identity and distinct unit vectors.
No strict-cap membership, favourable normalization, or geometric endpoint
condition is supplied as an assumption. No global Paper B theorem is claimed.
-/

namespace Erdos1084.PaperBCompletion

open scoped RealInnerProductSpace

/-- The exact squared-norm convexity identity on actual Euclidean vectors. -/
theorem pair_norm_sq_identity (a b : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    ‖t • a + (1-t) • b‖^2 =
      t*‖a‖^2 + (1-t)*‖b‖^2 - t*(1-t)*‖a-b‖^2 := by
  simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right,
    inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_comm b a]
  ring

/-- Distinct actual unit vectors give strict norm decrease at every interior
point of their Euclidean chord. -/
theorem norm_pair_lt_one (a b : EuclideanSpace ℝ (Fin 3)) (t : ℝ)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : a ≠ b)
    (ht0 : 0 < t) (ht1 : t < 1) :
    ‖t • a + (1-t) • b‖ < 1 := by
  have hd : 0 < ‖a-b‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hab)
  have hp : 0 < t*(1-t)*‖a-b‖^2 :=
    mul_pos (mul_pos ht0 (sub_pos.mpr ht1)) (sq_pos_of_pos hd)
  have hi := pair_norm_sq_identity a b t
  rw [ha, hb] at hi
  nlinarith [norm_nonneg (t • a + (1-t) • b)]

/-- A nontrivial normalized chord between two distinct actual unit rays in
the closed one-third cap belongs to its strict interior. The cap axis c
need not itself be a unit vector. -/
theorem normalized_pair_strict_cap (a b c : EuclideanSpace ℝ (Fin 3)) (t : ℝ)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : a ≠ b)
    (ht0 : 0 < t) (ht1 : t < 1)
    (hca : (1/3 : ℝ) ≤ ⟪c,a⟫) (hcb : (1/3 : ℝ) ≤ ⟪c,b⟫) :
    (1/3 : ℝ) < ⟪c, (‖t • a + (1-t) • b‖)⁻¹ • (t • a + (1-t) • b)⟫ := by
  let v := t • a + (1-t) • b
  have hvinner : (1/3 : ℝ) ≤ ⟪c,v⟫ := by
    change (1/3 : ℝ) ≤ ⟪c, t • a + (1-t) • b⟫
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    have hma := mul_le_mul_of_nonneg_left hca (le_of_lt ht0)
    have hmb := mul_le_mul_of_nonneg_left hcb (le_of_lt (sub_pos.mpr ht1))
    nlinarith
  have hvne : v ≠ 0 := by
    intro hz
    rw [hz, inner_zero_right] at hvinner
    norm_num at hvinner
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hvne
  have hvlt : ‖v‖ < 1 := norm_pair_lt_one a b t ha hb hab ht0 ht1
  have hinv : 1 < ‖v‖⁻¹ := (one_lt_inv₀ hvpos).2 hvlt
  change (1/3 : ℝ) < ⟪c, ‖v‖⁻¹ • v⟫
  rw [real_inner_smul_right]
  calc
    (1/3 : ℝ) < ‖v‖⁻¹ * (1/3 : ℝ) := by nlinarith
    _ ≤ ‖v‖⁻¹ * ⟪c,v⟫ :=
      mul_le_mul_of_nonneg_left hvinner (le_of_lt (inv_pos.mpr hvpos))

/-- In particular, this actual normalized chord cannot also satisfy the
closed opposite-diagonal condition c dot u <= 1/3. -/
theorem normalized_pair_diagonal_contradiction
    (a b c : EuclideanSpace ℝ (Fin 3)) (t : ℝ)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : a ≠ b)
    (ht0 : 0 < t) (ht1 : t < 1)
    (hca : (1/3 : ℝ) ≤ ⟪c,a⟫) (hcb : (1/3 : ℝ) ≤ ⟪c,b⟫)
    (hdiag : ⟪c, (‖t • a + (1-t) • b‖)⁻¹ • (t • a + (1-t) • b)⟫ ≤
      (1/3 : ℝ)) : False := by
  exact (not_lt_of_ge hdiag)
    (normalized_pair_strict_cap a b c t ha hb hab ht0 ht1 hca hcb)

#print axioms pair_norm_sq_identity
#print axioms norm_pair_lt_one
#print axioms normalized_pair_strict_cap
#print axioms normalized_pair_diagonal_contradiction

end Erdos1084.PaperBCompletion
