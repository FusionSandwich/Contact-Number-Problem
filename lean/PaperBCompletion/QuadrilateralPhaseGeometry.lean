import PaperBCompletion.QuadrilateralAreaAdditivity

/-!
# Actual determinant/Gram identities for both diagonal triangulations
-/

namespace Erdos1084.PaperBCompletion

open scoped RealInnerProductSpace

theorem quadGram_swap_last (x y z : ℝ) : quadGram x y z=quadGram x z y := by
  unfold quadGram
  ring

theorem quadGram_cycle (x y z : ℝ) : quadGram x y z=quadGram y z x := by
  unfold quadGram
  ring

set_option maxHeartbeats 1000000 in
/-- The actual determinant-square identity with one canonical base axis. -/
theorem canonical_base_triangle_phase_gram (x C S u D T : ℝ)
    (hc : ‖quadCoord x C S‖=1) (hd : ‖quadCoord u D (-T)‖=1) :
    (actualTrianglePhaseImag (quadCoord 1 0 0) (quadCoord u D (-T)) (quadCoord x C S))^2 =
      quadGram x u ⟪quadCoord x C S,quadCoord u D (-T)⟫ := by
  have hc2 := quadCoord_norm_sq x C S
  rw [hc] at hc2
  have hS : S^2=1-x^2-C^2 := by nlinarith
  have hd2 := quadCoord_norm_sq u D (-T)
  rw [hd] at hd2
  have hT : T^2=1-u^2-D^2 := by nlinarith
  rw [actualTrianglePhaseImag_coord,quadCoord_inner]
  unfold quadGram
  ring_nf
  simp only [hS,hT]
  ring

set_option maxHeartbeats 1500000 in
/-- The other alternate triangle uses the actual non-axis diagonal
endpoint. Its determinant square is derived from all three actual unit
norms; no Gram-realization or area identity is assumed. -/
theorem canonical_alternate_triangle_phase_gram (z w x C S u D T : ℝ)
    (hb : ‖quadCoord z w 0‖=1) (hc : ‖quadCoord x C S‖=1)
    (hd : ‖quadCoord u D (-T)‖=1) :
    (actualTrianglePhaseImag (quadCoord u D (-T)) (quadCoord z w 0) (quadCoord x C S))^2 =
      quadGram ⟪quadCoord z w 0,quadCoord x C S⟫
        ⟪quadCoord z w 0,quadCoord u D (-T)⟫ ⟪quadCoord x C S,quadCoord u D (-T)⟫ := by
  have hb2 := quadCoord_norm_sq z w 0
  rw [hb] at hb2
  have hw : w^2=1-z^2 := by nlinarith
  have hc2 := quadCoord_norm_sq x C S
  rw [hc] at hc2
  have hS : S^2=1-x^2-C^2 := by nlinarith
  have hd2 := quadCoord_norm_sq u D (-T)
  rw [hd] at hd2
  have hT : T^2=1-u^2-D^2 := by nlinarith
  rw [actualTrianglePhaseImag_coord]
  simp only [quadCoord_inner]
  unfold quadGram
  ring_nf
  simp only [hw,hS,hT]
  ring

#print axioms canonical_base_triangle_phase_gram
#print axioms canonical_alternate_triangle_phase_gram

end Erdos1084.PaperBCompletion
