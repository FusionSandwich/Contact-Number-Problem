import PaperBCompletion.TriangleExcess

/-!
# Actual canonical joint-corner ingredients

This module derives the single-corner payment and the dual cosine law from
the canonical formulas. The full simultaneous three-corner inequality is
the remaining target; it is not a hypothesis or a claimed conclusion here.
-/

namespace Erdos1084.PaperBCompletion

open Set

theorem triangle_spoke_den_bound (y z : ℝ)
    (hy0 : (1/3 : ℝ) ≤ y) (hy1 : y ≤ 1/2)
    (hz0 : (1/3 : ℝ) ≤ z) (hz1 : z ≤ 1/2) :
    (1+y)*(1+z) ≤ 3*triangleAngleDen y z := by
  have hd := triangle_angle_den_pos y z hy0 hy1 hz0 hz1
  have hd2 := triangle_angle_den_sq y z hy0 hy1 hz0 hz1
  have h1 : 0 ≤ (1/2-y)*(10-8*z) :=
    mul_nonneg (by linarith only [hy1]) (by linarith only [hz1])
  have h2 : 0 ≤ 6*(1/2-z) := mul_nonneg (by norm_num) (by linarith only [hz1])
  have hf : 0 ≤ 8-10*y-10*z+8*y*z := by linear_combination h1+h2
  have hp : 0 ≤ (1+y)*(1+z) := mul_nonneg (by linarith only [hy0]) (by linarith only [hz0])
  have hm := mul_nonneg hp hf
  have hs : ((1+y)*(1+z))^2 ≤ 9*(triangleAngleDen y z)^2 := by
    linear_combination hm-9*hd2
  apply triangle_nonneg_le_of_sq_le hp (mul_nonneg (by norm_num) hd.le)
  nlinarith only [hs]

/-- Reducing both spokes to pi/3 decreases the actual canonical atan formula. -/
theorem triangleArea_ge_isoCorner (x y z : ℝ)
    (hx0 : (1/3 : ℝ) ≤ x) (hx1 : x ≤ 1/2)
    (hy0 : (1/3 : ℝ) ≤ y) (hy1 : y ≤ 1/2)
    (hz0 : (1/3 : ℝ) ≤ z) (hz1 : z ≤ 1/2) :
    isoCornerArea (triangleCornerAngle x y z) ≤ quadTriangleArea x y z := by
  have hd := triangle_angle_den_pos y z hy0 hy1 hz0 hz1
  have hp := (triangle_cube_product_bounds y z hy0 hy1 hz0 hz1).2
  have hnum : 0 ≤ x-y*z := by linarith only [hx0,hp]
  have hbig : 0 < 3*triangleAngleDen y z+(x-y*z) := by nlinarith only [hd,hnum]
  have hQ : 0 < 1+x+y+z := by linarith only [hx0,hy0,hz0]
  have hbound : 1+x+y+z ≤ 3*triangleAngleDen y z+(x-y*z) := by
    have hh := triangle_spoke_den_bound y z hy0 hy1 hz0 hz1
    nlinarith only [hh]
  have hfrac : (Real.sqrt (quadGram x y z)/triangleAngleDen y z)/
      (3+(x-y*z)/triangleAngleDen y z) =
      Real.sqrt (quadGram x y z)/(3*triangleAngleDen y z+(x-y*z)) := by
    field_simp [hd.ne',hbig.ne']
  have hr := div_le_div_of_nonneg_left (Real.sqrt_nonneg (quadGram x y z)) hQ hbound
  unfold isoCornerArea quadTriangleArea
  rw [triangleCornerAngle_sin x y z hx0 hx1 hy0 hy1 hz0 hz1,
    triangleCornerAngle_cos x y z hx0 hx1 hy0 hy1 hz0 hz1]
  unfold triangleAngleCos
  rw [hfrac]
  exact mul_le_mul_of_nonneg_left (Real.arctan_strictMono.monotone hr) (by norm_num)

/-- The actual one-high-angle payment, with no supplied isosceles minimum. -/
theorem triangle_single_corner_payment (x y z : ℝ)
    (hx0 : (1/3 : ℝ) ≤ x) (hx1 : x ≤ 1/2)
    (hy0 : (1/3 : ℝ) ≤ y) (hy1 : y ≤ 1/2)
    (hz0 : (1/3 : ℝ) ≤ z) (hz1 : z ≤ 1/2) :
    triangleBaseArea+cornerPayment (triangleCornerAngle x y z-triangleThreshold) ≤
      quadTriangleArea x y z := by
  have hh := triangleArea_ge_isoCorner x y z hx0 hx1 hy0 hy1 hz0 hz1
  have he : triangleThreshold+(triangleCornerAngle x y z-triangleThreshold) =
      triangleCornerAngle x y z := by ring
  unfold cornerPayment
  rw [he]
  linarith only [hh]

theorem triangle_dual_den_product (x y z : ℝ)
    (hz0 : (1/3 : ℝ) ≤ z) (hz1 : z ≤ 1/2) :
    triangleAngleDen y z*triangleAngleDen x z = (1-z^2)*triangleAngleDen x y := by
  calc
    _ = (Real.sqrt (1-z^2))^2*(Real.sqrt (1-x^2)*Real.sqrt (1-y^2)) := by
      unfold triangleAngleDen
      ring
    _ = _ := by rw [Real.sq_sqrt (triangle_cube_complement_pos z hz0 hz1).le]; rfl

/-- The dual spherical cosine law is derived from actual canonical angles. -/
theorem triangle_dual_cosine_law (x y z : ℝ)
    (hx0 : (1/3 : ℝ) ≤ x) (hx1 : x ≤ 1/2)
    (hy0 : (1/3 : ℝ) ≤ y) (hy1 : y ≤ 1/2)
    (hz0 : (1/3 : ℝ) ≤ z) (hz1 : z ≤ 1/2) :
    Real.cos (triangleCornerAngle z x y)+
        Real.cos (triangleCornerAngle x y z)*Real.cos (triangleCornerAngle y x z) =
      z*Real.sin (triangleCornerAngle x y z)*Real.sin (triangleCornerAngle y x z) := by
  have hdA := triangle_angle_den_pos y z hy0 hy1 hz0 hz1
  have hdB := triangle_angle_den_pos x z hx0 hx1 hz0 hz1
  have hdC := triangle_angle_den_pos x y hx0 hx1 hy0 hy1
  have hG : 0 ≤ quadGram x y z :=
    (by norm_num : (0 : ℝ) ≤ 1/2).trans (triangle_cube_gram_lower x y z hx0 hx1 hy0 hy1 hz0 hz1)
  have hsym : quadGram y x z = quadGram x y z := triangle_gram_swap_first y x z
  have hden := triangle_dual_den_product x y z hz0 hz1
  have hpoly : (z-x*y)*(1-z^2)+(x-y*z)*(y-x*z) = z*quadGram x y z := by
    unfold quadGram
    ring
  have hfrac : (z-x*y)/triangleAngleDen x y+
        ((x-y*z)/triangleAngleDen y z)*((y-x*z)/triangleAngleDen x z) =
      ((z-x*y)*(1-z^2)+(x-y*z)*(y-x*z))/
        (triangleAngleDen y z*triangleAngleDen x z) := by
    have hCfrac : (z-x*y)/triangleAngleDen x y =
        ((z-x*y)*(1-z^2))/(triangleAngleDen y z*triangleAngleDen x z) := by
      rw [hden]
      field_simp [hdC.ne',(triangle_cube_complement_pos z hz0 hz1).ne']
    rw [hCfrac,div_mul_div_comm,← add_div]
  rw [triangleCornerAngle_cos z x y hz0 hz1 hx0 hx1 hy0 hy1,
    triangleCornerAngle_cos x y z hx0 hx1 hy0 hy1 hz0 hz1,
    triangleCornerAngle_cos y x z hy0 hy1 hx0 hx1 hz0 hz1,
    triangleCornerAngle_sin x y z hx0 hx1 hy0 hy1 hz0 hz1,
    triangleCornerAngle_sin y x z hy0 hy1 hx0 hx1 hz0 hz1,hsym]
  unfold triangleAngleCos
  rw [hfrac,hpoly]
  field_simp [hdA.ne',hdB.ne']
  ring_nf
  simp only [Real.sq_sqrt hG]

#print axioms triangle_spoke_den_bound
#print axioms triangleArea_ge_isoCorner
#print axioms triangle_single_corner_payment
#print axioms triangle_dual_cosine_law

end Erdos1084.PaperBCompletion
