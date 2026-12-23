import PaperBCompletion.TriangleArea

/-!
# Exact canonical spherical excess

No Girard or joint-payment identity is supplied as a premise. The explicit
canonical atan formula is identified with the sum of its three actual
tangent-angle formulas minus pi. This does not yet identify either side
with solidAngle of the minor spherical region.
-/

namespace Erdos1084.PaperBCompletion

open Set Erdos1084.Chain3D
open scoped RealInnerProductSpace

noncomputable def triangleCornerAngle (x y z : ℝ) : ℝ :=
  Real.arccos (triangleAngleCos x y z)

theorem triangle_cube_complement_pos (x : ℝ)
    (hx0 : (1/3 : ℝ) ≤ x) (hx1 : x ≤ 1/2) : 0 < 1-x^2 := by
  have hh := pow_le_pow_left₀ (show 0 ≤ x by linarith only [hx0]) hx1 2
  nlinarith only [hh]

theorem triangleCornerAngle_cos (x y z : ℝ)
    (hx0 : (1/3 : ℝ) ≤ x) (hx1 : x ≤ 1/2)
    (hy0 : (1/3 : ℝ) ≤ y) (hy1 : y ≤ 1/2)
    (hz0 : (1/3 : ℝ) ≤ z) (hz1 : z ≤ 1/2) :
    Real.cos (triangleCornerAngle x y z) = triangleAngleCos x y z := by
  have hb := triangle_angle_cos_bounds x y z hx0 hx1 hy0 hy1 hz0 hz1
  exact Real.cos_arccos (by linarith only [hb.1]) (by linarith only [hb.2])

/-- The actual short-triangle angle window in angle rather than cosine form. -/
theorem triangleCornerAngle_bounds (x y z : ℝ)
    (hx0 : (1/3 : ℝ) ≤ x) (hx1 : x ≤ 1/2)
    (hy0 : (1/3 : ℝ) ≤ y) (hy1 : y ≤ 1/2)
    (hz0 : (1/3 : ℝ) ≤ z) (hz1 : z ≤ 1/2) :
    Real.pi/3 < triangleCornerAngle x y z ∧ triangleCornerAngle x y z < Real.pi/2 := by
  have hb := triangle_angle_cos_bounds x y z hx0 hx1 hy0 hy1 hz0 hz1
  constructor
  · by_contra hn
    have hh := Real.cos_le_cos_of_nonneg_of_le_pi
      (Real.arccos_nonneg (triangleAngleCos x y z))
      (by linarith [Real.pi_pos] : Real.pi/3 ≤ Real.pi) (le_of_not_gt hn)
    change Real.cos (Real.pi/3) ≤ Real.cos (triangleCornerAngle x y z) at hh
    rw [Real.cos_pi_div_three, triangleCornerAngle_cos x y z hx0 hx1 hy0 hy1 hz0 hz1] at hh
    linarith only [hh,hb.2]
  · exact Real.arccos_lt_pi_div_two.mpr (by linarith only [hb.1])

theorem triangle_gram_corner_identity (x y z : ℝ)
    (hy0 : (1/3 : ℝ) ≤ y) (hy1 : y ≤ 1/2)
    (hz0 : (1/3 : ℝ) ≤ z) (hz1 : z ≤ 1/2) :
    (triangleAngleDen y z)^2-(x-y*z)^2 = quadGram x y z := by
  rw [triangle_angle_den_sq y z hy0 hy1 hz0 hz1]
  unfold quadGram
  ring

theorem triangleCornerAngle_sin (x y z : ℝ)
    (hx0 : (1/3 : ℝ) ≤ x) (hx1 : x ≤ 1/2)
    (hy0 : (1/3 : ℝ) ≤ y) (hy1 : y ≤ 1/2)
    (hz0 : (1/3 : ℝ) ≤ z) (hz1 : z ≤ 1/2) :
    Real.sin (triangleCornerAngle x y z) =
      Real.sqrt (quadGram x y z)/triangleAngleDen y z := by
  have hd := triangle_angle_den_pos y z hy0 hy1 hz0 hz1
  have hG : 0 ≤ quadGram x y z :=
    (by norm_num : (0 : ℝ) ≤ 1/2).trans (triangle_cube_gram_lower x y z hx0 hx1 hy0 hy1 hz0 hz1)
  have hid := triangle_gram_corner_identity x y z hy0 hy1 hz0 hz1
  have harg : 1-(triangleAngleCos x y z)^2 = quadGram x y z/(triangleAngleDen y z)^2 := by
    unfold triangleAngleCos
    calc
      1-((x-y*z)/triangleAngleDen y z)^2 =
          ((triangleAngleDen y z)^2-(x-y*z)^2)/(triangleAngleDen y z)^2 := by
        field_simp [hd.ne']
      _ = _ := by rw [hid]
  unfold triangleCornerAngle
  rw [Real.sin_arccos,harg,Real.sqrt_div hG,Real.sqrt_sq hd.le]

/-- Exact polynomial identity behind the three-angle cosine formula. -/
theorem triangle_excess_cosine_polynomial (x y z : ℝ) :
    -((x-y*z)*(y-x*z)*(z-x*y)-quadGram x y z*((x-y*z)+(y-x*z)+(z-x*y))) *
        ((1+x+y+z)^2+quadGram x y z) =
      ((1+x+y+z)^2-quadGram x y z)*((1-x^2)*(1-y^2)*(1-z^2)) := by
  unfold quadGram
  ring

theorem triangle_corner_den_product (x y z : ℝ)
    (hx0 : (1/3 : ℝ) ≤ x) (hx1 : x ≤ 1/2)
    (hy0 : (1/3 : ℝ) ≤ y) (hy1 : y ≤ 1/2)
    (hz0 : (1/3 : ℝ) ≤ z) (hz1 : z ≤ 1/2) :
    triangleAngleDen y z * triangleAngleDen x z * triangleAngleDen x y =
      (1-x^2)*(1-y^2)*(1-z^2) := by
  calc
    _ = (Real.sqrt (1-x^2))^2*(Real.sqrt (1-y^2))^2*(Real.sqrt (1-z^2))^2 := by
      unfold triangleAngleDen
      ring
    _ = _ := by rw [Real.sq_sqrt (triangle_cube_complement_pos x hx0 hx1).le,
      Real.sq_sqrt (triangle_cube_complement_pos y hy0 hy1).le,
      Real.sq_sqrt (triangle_cube_complement_pos z hz0 hz1).le]

theorem triangle_excess_cos (x y z : ℝ)
    (hx0 : (1/3 : ℝ) ≤ x) (hx1 : x ≤ 1/2)
    (hy0 : (1/3 : ℝ) ≤ y) (hy1 : y ≤ 1/2)
    (hz0 : (1/3 : ℝ) ≤ z) (hz1 : z ≤ 1/2) :
    Real.cos (triangleCornerAngle x y z+triangleCornerAngle y x z+
      triangleCornerAngle z x y-Real.pi) =
      ((1+x+y+z)^2-quadGram x y z)/((1+x+y+z)^2+quadGram x y z) := by
  have hdA := triangle_angle_den_pos y z hy0 hy1 hz0 hz1
  have hdB := triangle_angle_den_pos x z hx0 hx1 hz0 hz1
  have hdC := triangle_angle_den_pos x y hx0 hx1 hy0 hy1
  have hG : 0 < quadGram x y z := by
    have hh := triangle_cube_gram_lower x y z hx0 hx1 hy0 hy1 hz0 hz1
    linarith only [hh]
  have hQ : 0 < (1+x+y+z)^2+quadGram x y z := add_pos_of_nonneg_of_pos (sq_nonneg _) hG
  have hP : 0 < (1-x^2)*(1-y^2)*(1-z^2) :=
    mul_pos (mul_pos (triangle_cube_complement_pos x hx0 hx1)
      (triangle_cube_complement_pos y hy0 hy1)) (triangle_cube_complement_pos z hz0 hz1)
  have hsymB : quadGram y x z = quadGram x y z := triangle_gram_swap_first y x z
  have hsymC : quadGram z x y = quadGram x y z := by unfold quadGram; ring
  have htrig : Real.cos (triangleCornerAngle x y z+triangleCornerAngle y x z+
      triangleCornerAngle z x y-Real.pi) =
      -((x-y*z)*(y-x*z)*(z-x*y)-quadGram x y z*((x-y*z)+(y-x*z)+(z-x*y)))/
        (triangleAngleDen y z * triangleAngleDen x z * triangleAngleDen x y) := by
    rw [Real.cos_sub,Real.cos_pi,Real.sin_pi,Real.cos_add,Real.cos_add,Real.sin_add,
      triangleCornerAngle_cos x y z hx0 hx1 hy0 hy1 hz0 hz1,
      triangleCornerAngle_cos y x z hy0 hy1 hx0 hx1 hz0 hz1,
      triangleCornerAngle_cos z x y hz0 hz1 hx0 hx1 hy0 hy1,
      triangleCornerAngle_sin x y z hx0 hx1 hy0 hy1 hz0 hz1,
      triangleCornerAngle_sin y x z hy0 hy1 hx0 hx1 hz0 hz1,
      triangleCornerAngle_sin z x y hz0 hz1 hx0 hx1 hy0 hy1,
      hsymB,hsymC]
    unfold triangleAngleCos
    field_simp [hdA.ne',hdB.ne',hdC.ne']
    ring_nf
    simp only [Real.sq_sqrt hG.le]
  rw [htrig,triangle_corner_den_product x y z hx0 hx1 hy0 hy1 hz0 hz1]
  apply (div_eq_div_iff hP.ne' hQ.ne').2
  exact triangle_excess_cosine_polynomial x y z

theorem triangleArea_cos (x y z : ℝ)
    (hx0 : (1/3 : ℝ) ≤ x) (hx1 : x ≤ 1/2)
    (hy0 : (1/3 : ℝ) ≤ y) (hy1 : y ≤ 1/2)
    (hz0 : (1/3 : ℝ) ≤ z) (hz1 : z ≤ 1/2) :
    Real.cos (quadTriangleArea x y z) =
      ((1+x+y+z)^2-quadGram x y z)/((1+x+y+z)^2+quadGram x y z) := by
  have hG : 0 < quadGram x y z := by
    have hh := triangle_cube_gram_lower x y z hx0 hx1 hy0 hy1 hz0 hz1
    linarith only [hh]
  have hQ : 0 < 1+x+y+z := by linarith only [hx0,hy0,hz0]
  have hbig : 0 < (1+x+y+z)^2+quadGram x y z :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) hG
  unfold quadTriangleArea
  rw [Real.cos_two_mul,Real.cos_sq_arctan,div_pow,Real.sq_sqrt hG.le]
  have hden : 1+quadGram x y z/(1+x+y+z)^2 =
      ((1+x+y+z)^2+quadGram x y z)/(1+x+y+z)^2 := by
    field_simp [hQ.ne']
  rw [hden]
  field_simp [hQ.ne',hbig.ne']
  ring

/-- Exact canonical excess, derived from the formulas rather than supplied Girard. -/
theorem triangleArea_excess (x y z : ℝ)
    (hx0 : (1/3 : ℝ) ≤ x) (hx1 : x ≤ 1/2)
    (hy0 : (1/3 : ℝ) ≤ y) (hy1 : y ≤ 1/2)
    (hz0 : (1/3 : ℝ) ≤ z) (hz1 : z ≤ 1/2) :
    quadTriangleArea x y z = triangleCornerAngle x y z+
      triangleCornerAngle y x z+triangleCornerAngle z x y-Real.pi := by
  have hbA := triangleCornerAngle_bounds x y z hx0 hx1 hy0 hy1 hz0 hz1
  have hbB := triangleCornerAngle_bounds y x z hy0 hy1 hx0 hx1 hz0 hz1
  have hbC := triangleCornerAngle_bounds z x y hz0 hz1 hx0 hx1 hy0 hy1
  have hG : 0 ≤ quadGram x y z :=
    (by norm_num : (0 : ℝ) ≤ 1/2).trans (triangle_cube_gram_lower x y z hx0 hx1 hy0 hy1 hz0 hz1)
  have hQ : 0 < 1+x+y+z := by linarith only [hx0,hy0,hz0]
  have hr : 0 ≤ Real.sqrt (quadGram x y z)/(1+x+y+z) := div_nonneg (Real.sqrt_nonneg _) hQ.le
  have hat : 0 ≤ Real.arctan (Real.sqrt (quadGram x y z)/(1+x+y+z)) := by
    have hh := Real.arctan_strictMono.monotone hr
    simpa using hh
  have hat1 := Real.arctan_lt_pi_div_two (Real.sqrt (quadGram x y z)/(1+x+y+z))
  apply Real.injOn_cos
    (show quadTriangleArea x y z ∈ Icc 0 Real.pi from
      ⟨by unfold quadTriangleArea; linarith only [hat],
       by unfold quadTriangleArea; linarith only [hat1]⟩)
    (show triangleCornerAngle x y z+triangleCornerAngle y x z+
        triangleCornerAngle z x y-Real.pi ∈ Icc 0 Real.pi from
      ⟨by linarith only [hbA.1,hbB.1,hbC.1],
       by linarith only [hbA.2,hbB.2,hbC.2,Real.pi_pos]⟩)
  exact (triangleArea_cos x y z hx0 hx1 hy0 hy1 hz0 hz1).trans
    (triangle_excess_cos x y z hx0 hx1 hy0 hy1 hz0 hz1).symm

theorem actualTriangleAngle_eq_corner (u v w : QuadPt)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    actualTriangleAngle u v w = triangleCornerAngle ⟪v,w⟫ ⟪u,v⟫ ⟪u,w⟫ := by
  unfold actualTriangleAngle InnerProductGeometry.angle triangleCornerAngle
  rw [shortTangent_inner u v w hu,shortTangent_norm_root u v hu hv,
    shortTangent_norm_root u w hu hw]
  rfl

#print axioms triangleCornerAngle_bounds
#print axioms triangleCornerAngle_sin
#print axioms triangle_excess_cos
#print axioms triangleArea_cos
#print axioms triangleArea_excess
#print axioms actualTriangleAngle_eq_corner

end Erdos1084.PaperBCompletion
