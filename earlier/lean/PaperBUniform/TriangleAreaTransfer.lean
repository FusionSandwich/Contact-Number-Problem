import PaperBUniform.TriangleLoss
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-! Derivative and finite loss for the exact solid-angle expression used
in the six-contact and eleven-contact refinements. -/

namespace Erdos1084.PaperBUniform

open Set
noncomputable section

def solidTriangle (x y z : ℝ) : ℝ :=
  2 * Real.arctan (Real.sqrt (triangleGram x y z) / (x + (1 + y + z)))

theorem solidTriangle_hasDerivAt (x y z : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hx1 : x ≤ 1 / 2) (hy1 : y ≤ 1 / 2) (hz1 : z ≤ 1 / 2) :
    HasDerivAt (fun t => solidTriangle t y z) (-triangleDistortionDerivative x y z) x := by
  let D := triangleGram x y z
  let S : ℝ := x + (1 + y + z)
  let R := Real.sqrt D
  have hD : 0 < D := by
    dsimp [D, triangleGram]
    nlinarith [mul_le_mul_of_nonneg_left hx1 hx, mul_le_mul_of_nonneg_left hy1 hy,
      mul_le_mul_of_nonneg_left hz1 hz, mul_nonneg (mul_nonneg hx hy) hz]
  have hS : 0 < S := by dsimp [S]; positivity
  have hR : 0 < R := Real.sqrt_pos.2 hD
  have hR2 : R ^ 2 = D := Real.sq_sqrt hD.le
  have hderiv : HasDerivAt (fun t => triangleGram t y z) (2 * y * z - 2 * x) x := by
    convert ((((hasDerivAt_id x).const_mul (2 * y * z)).sub
      ((hasDerivAt_id x).pow 2)).add_const (1 - y ^ 2 - z ^ 2)) using 1
    · ext t
      simp [triangleGram]
      ring
    · simp
  have hsum : HasDerivAt (fun t : ℝ => t + (1 + y + z)) 1 x :=
    (hasDerivAt_id x).add_const _
  have hratio := (hderiv.sqrt hD.ne').div hsum hS.ne'
  have harctan := hratio.arctan.const_mul 2
  change HasDerivAt (fun t => solidTriangle t y z)
    (2 * (1 / (1 + (R / S) ^ 2) *
      ((((2 * y * z - 2 * x) / (2 * R)) * S - R * 1) / S ^ 2))) x at harctan
  have hfactor : 0 < S ^ 2 + R ^ 2 := by positivity
  have hd1 : S ^ 2 + D = 2 * (1 + x) * (1 + y) * (1 + z) := by
    dsimp [S, D, triangleGram]
    ring
  have hd2 : D - (y * z - x) * S = (1 + x - y - z) * (1 + y) * (1 + z) := by
    dsimp [S, D, triangleGram]
    ring
  have hcalc :
      2 * (1 / (1 + (R / S) ^ 2) *
        ((((2 * y * z - 2 * x) / (2 * R)) * S - R * 1) / S ^ 2)) =
      -triangleDistortionDerivative x y z := by
    calc
      _ = 2 * ((y * z - x) * S - R ^ 2) / (R * (S ^ 2 + R ^ 2)) := by
        have hdiv : 0 < 1 + (R / S) ^ 2 := by positivity
        field_simp [hS.ne', hR.ne', hfactor.ne', hdiv.ne'] <;> ring
      _ = -triangleDistortionDerivative x y z := by
        rw [hR2, hd1, ← neg_sub (D) ((y * z - x) * S), hd2, mul_neg]
        unfold triangleDistortionDerivative
        change -(2 * ((1 + x - y - z) * (1 + y) * (1 + z))) /
          (R * (2 * (1 + x) * (1 + y) * (1 + z))) = -((1 + x - y - z) / ((1 + x) * R))
        have hp (t : ℝ) (ht : 0 ≤ t) : (1 + t) ≠ 0 := by linarith
        field_simp [hR.ne', hp x hx, hp y hy, hp z hz]
        <;> ring
  rwa [hcalc] at harctan

private theorem solidTriangle_loss_of_derivative (a b y z k : ℝ)
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1 / 2)
    (hy : 0 ≤ y) (hy1 : y ≤ 1 / 2) (hz : 0 ≤ z) (hz1 : z ≤ 1 / 2)
    (hderiv : ∀ x ∈ Ioo a b, k ≤ triangleDistortionDerivative x y z) :
    k * (b - a) ≤ solidTriangle a y z - solidTriangle b y z := by
  have hdiff (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivAt (fun x => solidTriangle x y z) (-triangleDistortionDerivative t y z) t :=
    solidTriangle_hasDerivAt t y z (ha.trans ht.1) hy hz (ht.2.trans hb) hy1 hz1
  have hcont : ContinuousOn (fun x => solidTriangle x y z) (Icc a b) :=
    fun x hx => (hdiff x hx).continuousAt.continuousWithinAt
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope (fun x => solidTriangle x y z)
    (fun x => -triangleDistortionDerivative x y z) hab hcont
    (fun x hx => hdiff x ⟨hx.1.le, hx.2.le⟩)
  have heq := (eq_div_iff (sub_ne_zero.mpr hab.ne')).mp he
  nlinarith only [heq, mul_le_mul_of_nonneg_right (hderiv t ht) (sub_nonneg.mpr hab.le)]

theorem solidTriangle_loss_third (x y z : ℝ) (hx : (1 / 3 : ℝ) ≤ x) (hx1 : x ≤ 1 / 2)
    (hy : (1 / 3 : ℝ) ≤ y) (hy1 : y ≤ 1 / 2) (hz : (1 / 3 : ℝ) ≤ z) (hz1 : z ≤ 1 / 2) :
    (1 / 3 : ℝ) * (1 / 2 - x) ≤ solidTriangle x y z - solidTriangle (1 / 2) y z := by
  rcases eq_or_lt_of_le hx1 with h | h
  · simp [h]
  · exact solidTriangle_loss_of_derivative x _ y z _ (by linarith) h le_rfl
      (by linarith) hy1 (by linarith) hz1
      (fun t ht => (triangle_distortion_derivative_gt_third t y z
        (hx.trans ht.1.le) ht.2.le hy hy1 hz hz1).le)

theorem solidTriangle_distorted_rim_loss (x y z : ℝ) (hx : (1 / 3 : ℝ) ≤ x)
    (hx1 : x ≤ 0.4818)
    (hy : (1 / 3 : ℝ) ≤ y) (hy1 : y ≤ 1 / 2) (hz : (1 / 3 : ℝ) ≤ z) (hz1 : z ≤ 1 / 2) :
    (0.008008 : ℝ) ≤ solidTriangle x y z - solidTriangle (1 / 2) y z := by
  have hfirst : solidTriangle (0.4818 : ℝ) y z ≤ solidTriangle x y z := by
    rcases eq_or_lt_of_le hx1 with h | h
    · rw [h]
    · have h := solidTriangle_loss_of_derivative x 0.4818 y z 0 (by linarith) h (by norm_num)
        (by linarith) hy1 (by linarith) hz1 (fun t ht =>
          (by norm_num : (0 : ℝ) ≤ 1 / 3).trans
          (triangle_distortion_derivative_gt_third t y z (hx.trans ht.1.le)
            (ht.2.le.trans (by norm_num)) hy hy1 hz hz1).le)
      linarith
  have hlast := solidTriangle_loss_of_derivative 0.4818 (1 / 2) y z 0.44
    (by norm_num) (by norm_num) le_rfl (by linarith) hy1 (by linarith) hz1
    (fun t ht => (triangle_distortion_derivative_gt_point44 t y z ht.1.le ht.2.le hy hy1 hz hz1).le)
  linarith

#print axioms solidTriangle_hasDerivAt
#print axioms solidTriangle_loss_third
#print axioms solidTriangle_distorted_rim_loss

end
end Erdos1084.PaperBUniform
