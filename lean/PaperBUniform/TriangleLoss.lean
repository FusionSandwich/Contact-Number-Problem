import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
Lower bounds on the triangle area derivative used by the six-contact
joint loss and the eleven-contact distorted-rim refinement. Bounding
the expression directly avoids a second monotonicity calculation.
-/

namespace Erdos1084.PaperBUniform

noncomputable section

def triangleGram (x y z : ℝ) : ℝ := 1 + 2 * x * y * z - x ^ 2 - y ^ 2 - z ^ 2

def triangleDistortionDerivative (x y z : ℝ) : ℝ :=
  (1 + x - y - z) / ((1 + x) * Real.sqrt (triangleGram x y z))

private theorem triangle_derivative_from_root_bound
    (x y z k s : ℝ)
    (hx : 0 ≤ x) (hx1 : x ≤ 1 / 2) (hy : 0 ≤ y) (hy1 : y ≤ 1 / 2)
    (hz : 0 ≤ z) (hz1 : z ≤ 1 / 2) (hs : 0 < s)
    (hsq : 1 / 2 + x / 2 - x ^ 2 ≤ s ^ 2) (hk : k * (1 + x) * s < x) :
    k < triangleDistortionDerivative x y z := by
  let a := 1 - y - z
  let D := triangleGram x y z
  let D₀ : ℝ := 1 / 2 + x / 2 - x ^ 2
  have ha : 0 ≤ a := by dsimp [a]; linarith
  have hD : 0 < D := by
    unfold D triangleGram
    have hxx := mul_le_mul_of_nonneg_left hx1 hx
    have hyy := mul_le_mul_of_nonneg_left hy1 hy
    have hzz := mul_le_mul_of_nonneg_left hz1 hz
    nlinarith [mul_nonneg (mul_nonneg hx hy) hz]
  have hupper : D ≤ D₀ + (1 - x) * (a - a ^ 2 / 2) := by
    have hp := mul_nonneg (show 0 ≤ 1 + x by linarith) (sq_nonneg (y - z))
    dsimp [D, triangleGram, D₀, a]
    nlinarith only [hp]
  have hbalance : x ^ 2 * D ≤ (x + a) ^ 2 * D₀ := by
    have h := mul_le_mul_of_nonneg_left hupper (sq_nonneg x)
    apply h.trans
    have he :
        (x + a) ^ 2 * D₀ - x ^ 2 * (D₀ + (1 - x) * (a - a ^ 2 / 2)) =
          (1 - x) * (a * (x ^ 2 + x) + a ^ 2 * (x + 1 / 2 + x ^ 2 / 2)) := by
      unfold D₀
      ring
    apply sub_nonneg.mp
    rw [he]
    exact mul_nonneg (by linarith) (by positivity)
  have hroot : 0 < Real.sqrt D := Real.sqrt_pos.2 hD
  have hratio : x * Real.sqrt D ≤ (x + a) * s := by
    have hu := mul_le_mul_of_nonneg_left hsq (sq_nonneg (x + a))
    have hv := hbalance.trans hu
    rw [← Real.sq_sqrt hD.le, ← mul_pow, ← mul_pow] at hv
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hv
  have ht := mul_lt_mul_of_pos_right hk hroot
  have hprod : k * ((1 + x) * Real.sqrt D) * s < (x + a) * s := by
    calc
      _ = (k * (1 + x) * s) * Real.sqrt D := by ring
      _ < x * Real.sqrt D := ht
      _ ≤ _ := hratio
  have hbound := (mul_lt_mul_iff_of_pos_right hs).mp hprod
  exact (lt_div_iff₀ (show 0 < (1 + x) * Real.sqrt D by positivity)).mpr (by
    dsimp [a] at hbound
    convert hbound using 1 <;> ring)

theorem triangle_distortion_derivative_gt_third (x y z : ℝ)
    (hx : (1 / 3 : ℝ) ≤ x) (hx1 : x ≤ 1 / 2)
    (hy : (1 / 3 : ℝ) ≤ y) (hy1 : y ≤ 1 / 2)
    (hz : (1 / 3 : ℝ) ≤ z) (hz1 : z ≤ 1 / 2) :
    (1 / 3 : ℝ) < triangleDistortionDerivative x y z := by
  apply triangle_derivative_from_root_bound x y z _ 0.746
    (by linarith) hx1 (by linarith) hy1 (by linarith) hz1 (by norm_num)
  · have h := mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ x + 1 / 3 - 1 / 2 by linarith)
    nlinarith
  · -- Use a strict rational upper bound on the square root.
    linarith

theorem triangle_distortion_derivative_gt_point44 (x y z : ℝ)
    (hx : (0.4818 : ℝ) ≤ x) (hx1 : x ≤ 1 / 2)
    (hy : (1 / 3 : ℝ) ≤ y) (hy1 : y ≤ 1 / 2)
    (hz : (1 / 3 : ℝ) ≤ z) (hz1 : z ≤ 1 / 2) :
    (0.44 : ℝ) < triangleDistortionDerivative x y z := by
  apply triangle_derivative_from_root_bound x y z _ 0.714
    (by linarith) hx1 (by linarith) hy1 (by linarith) hz1 (by norm_num)
  · have h := mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ x + 0.4818 - 1 / 2 by linarith)
    nlinarith
  · nlinarith

#print axioms triangle_distortion_derivative_gt_third
#print axioms triangle_distortion_derivative_gt_point44

end
end Erdos1084.PaperBUniform
