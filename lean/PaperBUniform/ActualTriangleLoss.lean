import PaperBCompletion.SphericalTriangleMeasureFinal
import PaperBUniform.TriangleAreaTransfer

/-! Transfer the exact solid-angle losses to actual short triangles. -/

namespace Erdos1084.PaperBUniform

open MeasureTheory Chain3D.PaperB PaperBCompletion
open scoped RealInnerProductSpace

noncomputable section

theorem solidTriangle_eq_old_area (x y z : ℝ) :
    solidTriangle x y z = quadTriangleArea x y z := by
  have hG : triangleGram x y z = quadGram x y z := rfl
  have hsum : x + (1 + y + z) = 1 + x + y + z := by ring
  rw [solidTriangle, quadTriangleArea, hG, hsum]

private theorem solidTriangle_swap_x_y (x y z : ℝ) :
    solidTriangle x y z = solidTriangle y x z := by
  have hG : triangleGram x y z = triangleGram y x z := by unfold triangleGram; ring
  have hsum : x + (1 + y + z) = y + (1 + x + z) := by ring
  rw [solidTriangle, solidTriangle, hG, hsum]

private theorem solidTriangle_swap_x_z (x y z : ℝ) :
    solidTriangle x y z = solidTriangle z y x := by
  have hG : triangleGram x y z = triangleGram z y x := by unfold triangleGram; ring
  have hsum : x + (1 + y + z) = z + (1 + y + x) := by ring
  rw [solidTriangle, solidTriangle, hG, hsum]

theorem short_triangle_joint_distortion_loss (a b c : QuadPt)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    (hab0 : (1 / 3 : ℝ) ≤ ⟪a, b⟫) (hab1 : ⟪a, b⟫ ≤ 1 / 2)
    (hac0 : (1 / 3 : ℝ) ≤ ⟪a, c⟫) (hac1 : ⟪a, c⟫ ≤ 1 / 2)
    (hbc0 : (1 / 3 : ℝ) ≤ ⟪b, c⟫) (hbc1 : ⟪b, c⟫ ≤ 1 / 2) :
    ((1 / 2 - ⟪a, b⟫) + (1 / 2 - ⟪a, c⟫) + (1 / 2 - ⟪b, c⟫)) / 3 ≤
      (solidAngle (sphericalMinorTriangle a b c)).toReal -
        quadTriangleArea (1 / 2) (1 / 2) (1 / 2) := by
  let x := ⟪a, c⟫
  let y := ⟪b, c⟫
  let z := ⟪a, b⟫
  have harea := actualSphericalTriangle_real_area a b c ha hb hc hab0 hab1 hac0 hac1 hbc0 hbc1
  rw [harea, ← solidTriangle_eq_old_area, ← solidTriangle_eq_old_area]
  have hx := solidTriangle_loss_third x y z hac0 hac1 hbc0 hbc1 hab0 hab1
  have hy := solidTriangle_loss_third y (1 / 2) z hbc0 hbc1 (by norm_num) le_rfl hab0 hab1
  rw [← solidTriangle_swap_x_y (1 / 2) y z] at hy
  have hz := solidTriangle_loss_third z (1 / 2) (1 / 2) hab0 hab1
    (by norm_num) le_rfl (by norm_num) le_rfl
  rw [← solidTriangle_swap_x_z (1 / 2) (1 / 2) z] at hz
  change ((1 / 2 - z) + (1 / 2 - x) + (1 / 2 - y)) / 3 ≤
    solidTriangle x y z - solidTriangle (1 / 2) (1 / 2) (1 / 2)
  linarith only [hx, hy, hz]

#print axioms short_triangle_joint_distortion_loss

end
end Erdos1084.PaperBUniform
