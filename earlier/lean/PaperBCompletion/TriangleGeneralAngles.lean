import PaperBCompletion.TriangleExcess

/-! Nondegenerate Gram-domain angle formulas, including long diagonals.
No spherical area, excess or favorable branch premise is assumed. -/
namespace Erdos1084.PaperBCompletion
open Set

theorem triangle_general_den_pos (y z : ℝ) (hy : 0 < 1-y^2) (hz : 0 < 1-z^2) :
    0 < triangleAngleDen y z := mul_pos (Real.sqrt_pos.2 hy) (Real.sqrt_pos.2 hz)

theorem triangle_general_den_sq (y z : ℝ) (hy : 0 < 1-y^2) (hz : 0 < 1-z^2) :
    (triangleAngleDen y z)^2 = (1-y^2)*(1-z^2) := by
  unfold triangleAngleDen
  rw [mul_pow,Real.sq_sqrt hy.le,Real.sq_sqrt hz.le]

theorem triangle_general_gram_identity (x y z : ℝ)
    (hy : 0 < 1-y^2) (hz : 0 < 1-z^2) :
    (triangleAngleDen y z)^2-(x-y*z)^2 = quadGram x y z := by
  rw [triangle_general_den_sq y z hy hz]
  unfold quadGram
  ring

theorem triangle_general_cos_bounds (x y z : ℝ)
    (hy : 0 < 1-y^2) (hz : 0 < 1-z^2) (hG : 0 < quadGram x y z) :
    -1 < triangleAngleCos x y z ∧ triangleAngleCos x y z < 1 := by
  have hd := triangle_general_den_pos y z hy hz
  have hi := triangle_general_gram_identity x y z hy hz
  have h0 : 0 < (triangleAngleDen y z)^2-(x-y*z)^2 := by linarith only [hi,hG]
  have hlo : -triangleAngleDen y z < x-y*z := by nlinarith only [h0,hd]
  have hhi : x-y*z < triangleAngleDen y z := by nlinarith only [h0,hd]
  unfold triangleAngleCos
  constructor
  · exact (lt_div_iff₀ hd).2 (by linarith only [hlo])
  · exact (div_lt_iff₀ hd).2 (by linarith only [hhi])

theorem triangle_general_angle_cos (x y z : ℝ)
    (hy : 0 < 1-y^2) (hz : 0 < 1-z^2) (hG : 0 < quadGram x y z) :
    Real.cos (triangleCornerAngle x y z) = triangleAngleCos x y z := by
  have H := triangle_general_cos_bounds x y z hy hz hG
  exact Real.cos_arccos H.1.le H.2.le

theorem triangle_general_angle_bounds (x y z : ℝ)
    (hy : 0 < 1-y^2) (hz : 0 < 1-z^2) (hG : 0 < quadGram x y z) :
    0 < triangleCornerAngle x y z ∧ triangleCornerAngle x y z < Real.pi := by
  have H := triangle_general_cos_bounds x y z hy hz hG
  have Hneg := Real.arccos_pos.mpr (show -triangleAngleCos x y z < 1 by linarith only [H.1])
  rw [Real.arccos_neg] at Hneg
  exact ⟨Real.arccos_pos.mpr H.2,by change Real.arccos (triangleAngleCos x y z) < Real.pi; linarith only [Hneg]⟩

theorem triangle_general_angle_sin (x y z : ℝ)
    (hy : 0 < 1-y^2) (hz : 0 < 1-z^2) (hG : 0 < quadGram x y z) :
    Real.sin (triangleCornerAngle x y z) = Real.sqrt (quadGram x y z)/triangleAngleDen y z := by
  have hd := triangle_general_den_pos y z hy hz
  have hid := triangle_general_gram_identity x y z hy hz
  have harg : 1-(triangleAngleCos x y z)^2 = quadGram x y z/(triangleAngleDen y z)^2 := by
    unfold triangleAngleCos
    calc
      _ = ((triangleAngleDen y z)^2-(x-y*z)^2)/(triangleAngleDen y z)^2 := by
        field_simp [hd.ne']
      _ = _ := by rw [hid]
  unfold triangleCornerAngle
  rw [Real.sin_arccos,harg,Real.sqrt_div hG.le,Real.sqrt_sq hd.le]

theorem triangle_general_den_product (x y z : ℝ)
    (hx : 0 < 1-x^2) (hy : 0 < 1-y^2) (hz : 0 < 1-z^2) :
    triangleAngleDen y z*triangleAngleDen x z*triangleAngleDen x y =
      (1-x^2)*(1-y^2)*(1-z^2) := by
  calc
    _ = (Real.sqrt (1-x^2))^2*(Real.sqrt (1-y^2))^2*(Real.sqrt (1-z^2))^2 := by
      unfold triangleAngleDen
      ring
    _ = _ := by rw [Real.sq_sqrt hx.le,Real.sq_sqrt hy.le,Real.sq_sqrt hz.le]

theorem triangle_general_excess_cos (x y z : ℝ)
    (hx : 0 < 1-x^2) (hy : 0 < 1-y^2) (hz : 0 < 1-z^2)
    (hG : 0 < quadGram x y z) :
    Real.cos (triangleCornerAngle x y z+triangleCornerAngle y x z+
      triangleCornerAngle z x y-Real.pi) =
      ((1+x+y+z)^2-quadGram x y z)/((1+x+y+z)^2+quadGram x y z) := by
  have hdA := triangle_general_den_pos y z hy hz
  have hdB := triangle_general_den_pos x z hx hz
  have hdC := triangle_general_den_pos x y hx hy
  have hQ : 0 < (1+x+y+z)^2+quadGram x y z := add_pos_of_nonneg_of_pos (sq_nonneg _) hG
  have hP : 0 < (1-x^2)*(1-y^2)*(1-z^2) := mul_pos (mul_pos hx hy) hz
  have hsymB : quadGram y x z = quadGram x y z := triangle_gram_swap_first y x z
  have hsymC : quadGram z x y = quadGram x y z := by unfold quadGram; ring
  have hGB : 0 < quadGram y x z := by rw [hsymB]; exact hG
  have hGC : 0 < quadGram z x y := by rw [hsymC]; exact hG
  have htrig : Real.cos (triangleCornerAngle x y z+triangleCornerAngle y x z+
      triangleCornerAngle z x y-Real.pi) =
      -((x-y*z)*(y-x*z)*(z-x*y)-quadGram x y z*((x-y*z)+(y-x*z)+(z-x*y)))/
        (triangleAngleDen y z*triangleAngleDen x z*triangleAngleDen x y) := by
    rw [Real.cos_sub,Real.cos_pi,Real.sin_pi,Real.cos_add,Real.cos_add,Real.sin_add,
      triangle_general_angle_cos x y z hy hz hG,
      triangle_general_angle_cos y x z hx hz hGB,
      triangle_general_angle_cos z x y hx hy hGC,
      triangle_general_angle_sin x y z hy hz hG,
      triangle_general_angle_sin y x z hx hz hGB,
      triangle_general_angle_sin z x y hx hy hGC,hsymB,hsymC]
    unfold triangleAngleCos
    field_simp [hdA.ne',hdB.ne',hdC.ne']
    ring_nf
    simp only [Real.sq_sqrt hG.le]
  rw [htrig,triangle_general_den_product x y z hx hy hz]
  apply (div_eq_div_iff hP.ne' hQ.ne').2
  exact triangle_excess_cosine_polynomial x y z

theorem triangle_general_area_cos (x y z : ℝ)
    (hG : 0 < quadGram x y z) (hQ : 0 < 1+x+y+z) :
    Real.cos (quadTriangleArea x y z) =
      ((1+x+y+z)^2-quadGram x y z)/((1+x+y+z)^2+quadGram x y z) := by
  have hbig : 0 < (1+x+y+z)^2+quadGram x y z := add_pos_of_nonneg_of_pos (sq_nonneg _) hG
  unfold quadTriangleArea
  rw [Real.cos_two_mul,Real.cos_sq_arctan,div_pow,Real.sq_sqrt hG.le]
  have hden : 1+quadGram x y z/(1+x+y+z)^2 =
      ((1+x+y+z)^2+quadGram x y z)/(1+x+y+z)^2 := by field_simp [hQ.ne']
  rw [hden]
  field_simp [hQ.ne',hbig.ne']
  ring

#print axioms triangle_general_cos_bounds
#print axioms triangle_general_excess_cos
end Erdos1084.PaperBCompletion
