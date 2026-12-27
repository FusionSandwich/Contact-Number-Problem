import PaperBCompletion.TriangleExcess

/-! Exact matching of the canonical isosceles floor with its analytical constant. -/

namespace Erdos1084.PaperBCompletion

theorem triangle_iso_angle_cos :
    triangleAngleCos (1/2) (1/2) (1/3) = 1/Real.sqrt 6 := by
  have hd := triangle_angle_den_pos (1/2) (1/3) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have hd2 := triangle_angle_den_sq (1/2) (1/3) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have hs : 0 < Real.sqrt (6 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  have hs2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)
  have hden : triangleAngleDen (1/2) (1/3) = Real.sqrt 6 / 3 := by
    apply le_antisymm
    · apply triangle_nonneg_le_of_sq_le hd.le (div_nonneg hs.le (by norm_num))
      nlinarith only [hd2,hs2]
    · apply triangle_nonneg_le_of_sq_le (div_nonneg hs.le (by norm_num)) hd.le
      nlinarith only [hd2,hs2]
  unfold triangleAngleCos
  rw [hden]
  field_simp [hs.ne']
  <;> ring

theorem triangle_iso_apex_cos : triangleAngleCos (1/3) (1/2) (1/2) = (1/9 : ℝ) := by
  have hd := triangle_angle_den_pos (1/2) (1/2) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have hd2 := triangle_angle_den_sq (1/2) (1/2) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have hden : triangleAngleDen (1/2) (1/2) = (3/4 : ℝ) := by
    apply le_antisymm
    · apply triangle_nonneg_le_of_sq_le hd.le (by norm_num)
      nlinarith only [hd2]
    · apply triangle_nonneg_le_of_sq_le (by norm_num) hd.le
      nlinarith only [hd2]
  norm_num [triangleAngleCos,hden]

/-- The exact historical quadrilateral-floor constant, derived from the formula. -/
theorem triangleArea_isosceles_exact :
    quadTriangleArea (1/2) (1/2) (1/3) =
      Real.arccos (1/9 : ℝ)+2*Real.arccos (1/Real.sqrt 6)-Real.pi := by
  have hh := triangleArea_excess (1/2) (1/2) (1/3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  unfold triangleCornerAngle at hh
  rw [triangle_iso_angle_cos,triangle_iso_apex_cos] at hh
  linarith only [hh]

#print axioms triangle_iso_angle_cos
#print axioms triangle_iso_apex_cos
#print axioms triangleArea_isosceles_exact

end Erdos1084.PaperBCompletion
