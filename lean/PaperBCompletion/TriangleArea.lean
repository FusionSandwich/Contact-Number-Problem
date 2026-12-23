import PaperBCompletion.TriangleCalculus
import PaperBCompletion.QuadrilateralCalculus
import PaperBCompletion.IncidentArcs
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Actual short-triangle algebra

The angle theorem concerns actual tangent angles of three unit vectors. The
canonical atan area formula is the existing quadTriangleArea, with no new
area or derivative admission hypothesis. Its identification with solidAngle
of the actual minor spherical region remains a separate geometric theorem.
-/

namespace Erdos1084.PaperBCompletion

open Set Erdos1084.Chain3D
open scoped RealInnerProductSpace

theorem triangle_nonneg_le_of_sq_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hs : a^2 ≤ b^2) : a ≤ b := by
  have hh := sq_le_sq.mp hs
  simpa only [abs_of_nonneg ha,abs_of_nonneg hb] using hh

theorem triangle_cube_product_bounds (y z : ℝ)
    (hy0 : (1/3 : ℝ) ≤ y) (hy1 : y ≤ 1/2)
    (hz0 : (1/3 : ℝ) ≤ z) (hz1 : z ≤ 1/2) :
    (1/9 : ℝ) ≤ y*z ∧ y*z ≤ 1/4 := by
  constructor
  · have hh := mul_le_mul hy0 hz0 (by norm_num : (0 : ℝ) ≤ 1/3) (by linarith : 0 ≤ y)
    nlinarith only [hh]
  · have hh := mul_le_mul hy1 hz1 (by linarith : 0 ≤ z) (by norm_num : (0 : ℝ) ≤ 1/2)
    nlinarith only [hh]

theorem triangle_gram_first_to_half (x y z : ℝ)
    (hx0 : (1/3 : ℝ) ≤ x) (hx1 : x ≤ 1/2)
    (hy0 : (1/3 : ℝ) ≤ y) (hy1 : y ≤ 1/2)
    (hz0 : (1/3 : ℝ) ≤ z) (hz1 : z ≤ 1/2) :
    quadGram (1/2) y z ≤ quadGram x y z := by
  have hp := (triangle_cube_product_bounds y z hy0 hy1 hz0 hz1).2
  have hh := mul_nonneg (show 0 ≤ 1/2-x by linarith)
    (show 0 ≤ 1/2+x-2*y*z by nlinarith)
  unfold quadGram
  nlinarith only [hh]

theorem triangle_gram_swap_first (x y z : ℝ) : quadGram x y z = quadGram y x z := by
  unfold quadGram
  ring

theorem triangle_gram_swap_ends (x y z : ℝ) : quadGram x y z = quadGram z y x := by
  unfold quadGram
  ring

/-- The entire closed side-cosine cube is nondegenerate, with exact margin. -/
theorem triangle_cube_gram_lower (x y z : ℝ)
    (hx0 : (1/3 : ℝ) ≤ x) (hx1 : x ≤ 1/2)
    (hy0 : (1/3 : ℝ) ≤ y) (hy1 : y ≤ 1/2)
    (hz0 : (1/3 : ℝ) ≤ z) (hz1 : z ≤ 1/2) :
    (1/2 : ℝ) ≤ quadGram x y z := by
  have h1 := triangle_gram_first_to_half x y z hx0 hx1 hy0 hy1 hz0 hz1
  have h2 := triangle_gram_first_to_half y (1/2) z hy0 hy1 (by norm_num) (by norm_num) hz0 hz1
  rw [triangle_gram_swap_first y (1/2) z] at h2
  have h3 := triangle_gram_first_to_half z (1/2) (1/2) hz0 hz1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [triangle_gram_swap_ends z (1/2) (1/2)] at h3
  have hbase : quadGram (1/2) (1/2) (1/2) = (1/2 : ℝ) := by norm_num [quadGram]
  rw [hbase] at h3
  exact h3.trans (h2.trans h1)

noncomputable def triangleAngleDen (y z : ℝ) : ℝ :=
  Real.sqrt (1-y^2) * Real.sqrt (1-z^2)

noncomputable def triangleAngleCos (x y z : ℝ) : ℝ :=
  (x-y*z) / triangleAngleDen y z

theorem triangle_angle_den_pos (y z : ℝ)
    (hy0 : (1/3 : ℝ) ≤ y) (hy1 : y ≤ 1/2)
    (hz0 : (1/3 : ℝ) ≤ z) (hz1 : z ≤ 1/2) :
    0 < triangleAngleDen y z := by
  apply mul_pos <;> apply Real.sqrt_pos.2
  · nlinarith
  · nlinarith

theorem triangle_angle_den_sq (y z : ℝ)
    (hy0 : (1/3 : ℝ) ≤ y) (hy1 : y ≤ 1/2)
    (hz0 : (1/3 : ℝ) ≤ z) (hz1 : z ≤ 1/2) :
    (triangleAngleDen y z)^2 = (1-y^2)*(1-z^2) := by
  unfold triangleAngleDen
  rw [mul_pow, Real.sq_sqrt (by nlinarith), Real.sq_sqrt (by nlinarith)]

/-- Exact continuous angle-cosine window, using the genuine root denominators. -/
theorem triangle_angle_cos_bounds (x y z : ℝ)
    (hx0 : (1/3 : ℝ) ≤ x) (hx1 : x ≤ 1/2)
    (hy0 : (1/3 : ℝ) ≤ y) (hy1 : y ≤ 1/2)
    (hz0 : (1/3 : ℝ) ≤ z) (hz1 : z ≤ 1/2) :
    (1/9 : ℝ) ≤ triangleAngleCos x y z ∧ triangleAngleCos x y z ≤ 7/16 := by
  have hp := triangle_cube_product_bounds y z hy0 hy1 hz0 hz1
  have hd := triangle_angle_den_pos y z hy0 hy1 hz0 hz1
  have hd2 := triangle_angle_den_sq y z hy0 hy1 hz0 hz1
  have hn : 0 ≤ x-y*z := by linarith only [hx0,hp.2]
  have hnl : (1/3-y*z)^2 ≤ (x-y*z)^2 :=
    pow_le_pow_left₀ (by linarith only [hp.2]) (by linarith only [hx0]) 2
  have hnu : (x-y*z)^2 ≤ (1/2-y*z)^2 :=
    pow_le_pow_left₀ hn (by linarith only [hx1]) 2
  have hlowpoly : 0 ≤ (1-4*y*z)*(2-5*y*z) :=
    mul_nonneg (by linarith only [hp.2]) (by linarith only [hp.2])
  have hlowsq : (triangleAngleDen y z)^2 ≤ 81*(x-y*z)^2 := by
    linear_combination 81*hnl + 4*hlowpoly + sq_nonneg (y-z) + hd2
  have hybox : 0 ≤ (y-1/3)*(1/2-y) := mul_nonneg (by linarith) (by linarith)
  have hzbox : 0 ≤ (z-1/3)*(1/2-z) := mul_nonneg (by linarith) (by linarith)
  have hyzbox : 0 ≤ (y-1/3)*(z-1/3) := mul_nonneg (by linarith) (by linarith)
  have hdiff : (y-z)^2 ≤ (y*z-1/9)/2 := by
    linear_combination hybox + hzbox + (5/2 : ℝ)*hyzbox
  have huppoly : 0 ≤ (y*z-1/9)*(221/2-207*y*z) :=
    mul_nonneg (by linarith only [hp.1]) (by linarith only [hp.2])
  have huppsq : 256*(x-y*z)^2 ≤ 49*(triangleAngleDen y z)^2 := by
    linear_combination 256*hnu + 49*hdiff + huppoly - 49*hd2
  unfold triangleAngleCos
  constructor
  · apply (le_div_iff₀ hd).2
    have hh : triangleAngleDen y z ≤ 9*(x-y*z) := by
      apply triangle_nonneg_le_of_sq_le hd.le (mul_nonneg (by norm_num) hn)
      nlinarith only [hlowsq]
    linarith only [hh]
  · apply (div_le_iff₀ hd).2
    have hh : 16*(x-y*z) ≤ 7*triangleAngleDen y z := by
      apply triangle_nonneg_le_of_sq_le (mul_nonneg (by norm_num) hn) (mul_nonneg (by norm_num) hd.le)
      nlinarith only [huppsq]
    linarith only [hh]

noncomputable def actualTriangleAngle (u v w : QuadPt) : ℝ :=
  InnerProductGeometry.angle (shortTangent u v) (shortTangent u w)

theorem shortTangent_norm_root (u v : QuadPt) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ‖shortTangent u v‖ = Real.sqrt (1-⟪u,v⟫^2) := by
  rw [← shortTangent_norm_sq u v hu hv, Real.sqrt_sq (norm_nonneg _)]

theorem actualTriangleAngle_cos (u v w : QuadPt)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    Real.cos (actualTriangleAngle u v w) =
      triangleAngleCos ⟪v,w⟫ ⟪u,v⟫ ⟪u,w⟫ := by
  unfold actualTriangleAngle
  rw [InnerProductGeometry.cos_angle, shortTangent_inner u v w hu,
    shortTangent_norm_root u v hu hv, shortTangent_norm_root u w hu hw]
  rfl

/-- The bounds apply to actual unit-ray tangent angles, not sampled Gram data. -/
theorem actualTriangleAngle_cos_bounds (u v w : QuadPt)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (huv0 : (1/3 : ℝ) ≤ ⟪u,v⟫) (huv1 : ⟪u,v⟫ ≤ 1/2)
    (huw0 : (1/3 : ℝ) ≤ ⟪u,w⟫) (huw1 : ⟪u,w⟫ ≤ 1/2)
    (hvw0 : (1/3 : ℝ) ≤ ⟪v,w⟫) (hvw1 : ⟪v,w⟫ ≤ 1/2) :
    (1/9 : ℝ) ≤ Real.cos (actualTriangleAngle u v w) ∧
      Real.cos (actualTriangleAngle u v w) ≤ 7/16 := by
  rw [actualTriangleAngle_cos u v w hu hv hw]
  exact triangle_angle_cos_bounds _ _ _ hvw0 hvw1 huv0 huv1 huw0 huw1

theorem triangleArea_swap_last (x y z : ℝ) :
    quadTriangleArea x y z = quadTriangleArea x z y := by
  have hG : quadGram x y z = quadGram x z y := by unfold quadGram; ring
  have hD : 1+x+y+z = 1+x+z+y := by ring
  rw [quadTriangleArea, quadTriangleArea, hG, hD]

theorem triangleArea_swap_ends (x y z : ℝ) :
    quadTriangleArea x y z = quadTriangleArea z y x := by
  have hD : 1+x+y+z = 1+z+y+x := by ring
  rw [quadTriangleArea, quadTriangleArea, triangle_gram_swap_ends x y z, hD]

/-- Coordinate monotonicity is derived from the checked actual atan derivative. -/
theorem triangleArea_antitone_third (x y : ℝ)
    (hx0 : (1/3 : ℝ) ≤ x) (hx1 : x ≤ 1/2)
    (hy0 : (1/3 : ℝ) ≤ y) (hy1 : y ≤ 1/2) :
    AntitoneOn (quadTriangleArea x y) (Icc (1/3 : ℝ) (1/2)) := by
  have hG (z : ℝ) (hz : z ∈ Icc (1/3 : ℝ) (1/2)) : 0 < quadGram x y z := by
    have hh := triangle_cube_gram_lower x y z hx0 hx1 hy0 hy1 hz.1 hz.2
    linarith
  apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    (continuousOn_quadTriangleArea _ x y hx0 hy0 (by intro z hz; linarith [hz.1]))
  · intro z hz
    have hh := interior_subset hz
    exact (quadTriangleArea_hasDerivAt x y z hx0 hy0 (by linarith [hh.1])
      (hG z hh)).differentiableAt.differentiableWithinAt
  · intro z hz
    have hh := interior_subset hz
    rw [(quadTriangleArea_hasDerivAt x y z hx0 hy0 (by linarith [hh.1]) (hG z hh)).deriv]
    unfold quadTriangleSlope
    exact div_nonpos_of_nonpos_of_nonneg (by linarith [hh.1])
      (mul_nonneg (by linarith [hh.1]) (Real.sqrt_nonneg _))

theorem triangleArea_equilateral_base :
    quadTriangleArea (1/2) (1/2) (1/2) = triangleBaseArea := by
  have ht := triangleThreshold_bounds
  have hs : 0 ≤ Real.sin triangleThreshold :=
    Real.sin_nonneg_of_nonneg_of_le_pi (Real.arccos_nonneg _) (by linarith [Real.pi_pos])
  have hsin : Real.sin triangleThreshold ^ 2 = (8/9 : ℝ) := by
    have hh := Real.sin_sq_add_cos_sq triangleThreshold
    rw [triangleThreshold_cos] at hh
    nlinarith only [hh]
  have hr : Real.sqrt (1/2 : ℝ) = (3/4 : ℝ)*Real.sin triangleThreshold := by
    have hh := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1/2)
    apply le_antisymm
    · apply triangle_nonneg_le_of_sq_le (Real.sqrt_nonneg _) (mul_nonneg (by norm_num) hs)
      nlinarith only [hh,hsin]
    · apply triangle_nonneg_le_of_sq_le (mul_nonneg (by norm_num) hs) (Real.sqrt_nonneg _)
      nlinarith only [hh,hsin]
  have hratio : Real.sqrt (quadGram (1/2) (1/2) (1/2))/(1+(1/2)+(1/2)+(1/2)) =
      Real.sin triangleThreshold/(3+Real.cos triangleThreshold) := by
    have hGbase : quadGram (1/2) (1/2) (1/2) = (1/2 : ℝ) := by norm_num [quadGram]
    rw [hGbase,hr,triangleThreshold_cos]
    ring
  calc
    quadTriangleArea (1/2) (1/2) (1/2) = isoCornerArea triangleThreshold := by
      unfold quadTriangleArea isoCornerArea
      rw [hratio]
    _ = triangleBaseArea := isoCornerArea_threshold

/-- The exact canonical area minimum E0, with no minimum-area premise. -/
theorem triangleArea_cube_minimum (x y z : ℝ)
    (hx0 : (1/3 : ℝ) ≤ x) (hx1 : x ≤ 1/2)
    (hy0 : (1/3 : ℝ) ≤ y) (hy1 : y ≤ 1/2)
    (hz0 : (1/3 : ℝ) ≤ z) (hz1 : z ≤ 1/2) :
    triangleBaseArea ≤ quadTriangleArea x y z := by
  have h1 := triangleArea_antitone_third x y hx0 hx1 hy0 hy1
    ⟨hz0,hz1⟩ (show (1/2 : ℝ) ∈ Icc (1/3 : ℝ) (1/2) by norm_num) hz1
  have h2 := triangleArea_antitone_third x (1/2) hx0 hx1 (by norm_num) (by norm_num)
    ⟨hy0,hy1⟩ (show (1/2 : ℝ) ∈ Icc (1/3 : ℝ) (1/2) by norm_num) hy1
  rw [triangleArea_swap_last x (1/2) y] at h2
  have h3 := triangleArea_antitone_third (1/2) (1/2) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ⟨hx0,hx1⟩
    (show (1/2 : ℝ) ∈ Icc (1/3 : ℝ) (1/2) by norm_num) hx1
  rw [triangleArea_swap_ends (1/2) (1/2) x] at h3
  rw [← triangleArea_equilateral_base]
  exact h3.trans (h2.trans h1)

#print axioms triangle_cube_gram_lower
#print axioms triangle_angle_cos_bounds
#print axioms actualTriangleAngle_cos_bounds
#print axioms triangleArea_antitone_third
#print axioms triangleArea_equilateral_base
#print axioms triangleArea_cube_minimum

end Erdos1084.PaperBCompletion
