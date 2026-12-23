import PaperBCompletion.PairAxisIsometry
import PaperBCompletion.QuadrilateralFamily
import Mathlib.Tactic.FinCases

/-!
# Actual quadrilateral registration through the reused pair isometry

The common diagonal is registered by the recovered two-Householder theorem,
which is valid on the full interval [-1,1]. No short-diagonal assumption is
substituted. The remaining actual unit vertices are then classified into
the two explicit signed tips by their norm and the two edge inner products.
Opposite-side selection from convex spherical embedding remains separate.
-/

namespace Erdos1084.PaperBCompletion

open scoped RealInnerProductSpace

theorem quadCoord_eq_vector (x y z : ℝ) :
    quadCoord x y z = Equiv.symm (WithLp.equiv 2 (Fin 3 → ℝ)) ![x,y,z] := by
  apply (WithLp.equiv 2 (Fin 3 → ℝ)).injective
  ext i
  fin_cases i <;> simp [quadCoord, PiLp.single_apply]

theorem quadCoord_reconstruct (w : QuadPt) : quadCoord (w 0) (w 1) (w 2) = w := by
  rw [quadCoord_eq_vector]
  apply (WithLp.equiv 2 (Fin 3 → ℝ)).injective
  ext i
  fin_cases i <;> rfl

theorem quadCoord_inner_point (x y z : ℝ) (w : QuadPt) :
    ⟪quadCoord x y z,w⟫ = x*w 0+y*w 1+z*w 2 := by
  conv_lhs => rw [← quadCoord_reconstruct w]
  rw [quadCoord_inner]

/-- Reuse of the full-range two-Householder pair registration. -/
theorem exists_quad_pair_isometry (a b : QuadPt) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (z : ℝ) (hz0 : -1 ≤ z) (hz1 : z ≤ 1) (hi : ⟪a,b⟫ = z) :
    ∃ e : QuadPt ≃ₗᵢ[ℝ] QuadPt,
      e (quadCoord 1 0 0) = a ∧ e (quadDiagonal z) = b := by
  obtain ⟨e,he0,he1⟩ := Erdos1084.Chain3D.PaperB.exists_pair_axis_isometry
    a b ha hb z hz0 hz1 hi
  refine ⟨e,?_,?_⟩
  · simpa [quadCoord] using he0
  · unfold quadDiagonal quadDen
    rw [quadCoord_eq_vector]
    exact he1

/-- An arbitrary actual unit point with the two specified edge products
is one of the two actual signed canonical tips. Gram nonnegativity is
derived from its actual third coordinate, not supplied as a premise. -/
theorem unit_point_eq_signed_quadTip (w : QuadPt) (x y z : ℝ)
    (hw : ‖w‖ = 1) (hz0 : -1 < z) (hz1 : z < 1)
    (hx : ⟪quadCoord 1 0 0,w⟫ = x) (hy : ⟪quadDiagonal z,w⟫ = y) :
    0 ≤ quadGram x y z ∧ (w = quadTip x y 1 z ∨ w = quadTip x y (-1) z) := by
  have hdpos := quadDen_pos z hz0 hz1
  have hdne : quadDen z ≠ 0 := ne_of_gt hdpos
  have hd := quadDen_sq z hz0 hz1
  have hw0 : w 0 = x := by
    rw [quadCoord_inner_point] at hx
    nlinarith
  have hyrep : y = x*z+quadDen z*w 1 := by
    unfold quadDiagonal at hy
    rw [quadCoord_inner_point] at hy
    rw [hw0] at hy
    nlinarith
  have hnorm := EuclideanSpace.real_norm_sq_eq w
  rw [hw] at hnorm
  simp [Fin.sum_univ_succ] at hnorm
  rw [hw0] at hnorm
  have hnorm' : 1-x^2-(w 1)^2 = (w 2)^2 := by nlinarith
  have hGid : quadGram x y z = (quadDen z)^2*(w 2)^2 := by
    calc
      quadGram x y z = (1-z^2)*(1-x^2-(w 1)^2) +
          (w 1)^2*(1-z^2-(quadDen z)^2) := by
        rw [hyrep]
        unfold quadGram
        ring
      _ = (quadDen z)^2*(w 2)^2 := by rw [← hd,hnorm']; ring
  have hG : 0 ≤ quadGram x y z := by
    rw [hGid]
    exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hroot : Real.sqrt (quadGram x y z) = quadDen z*|w 2| := by
    rw [hGid,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs,
      Real.sqrt_sq_eq_abs,abs_of_pos hdpos]
  have hw1 : w 1 = (y-x*z)/quadDen z := by
    apply (eq_div_iff hdne).2
    nlinarith [hyrep]
  have hwr : w = quadCoord x ((y-x*z)/quadDen z) (w 2) := by
    conv_lhs => rw [← quadCoord_reconstruct w]
    rw [hw0,hw1]
  refine ⟨hG,?_⟩
  rcases le_total 0 (w 2) with hp | hn
  · left
    rw [hwr]
    unfold quadTip
    rw [hroot,abs_of_nonneg hp]
    field_simp [hdne]
  · right
    rw [hwr]
    unfold quadTip
    rw [hroot,abs_of_nonpos hn]
    field_simp [hdne]

/-- Every actual unit quadrilateral registers against the SAME reused
diagonal isometry, with actual signed tip alternatives for both remaining
vertices. No Gram realization or favourable coordinate registration is
assumed. Opposite signs require the additional convex-embedding bridge. -/
theorem exists_actual_quad_registration (a b c d : QuadPt)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) (hd : ‖d‖ = 1)
    (x y u v z : ℝ) (hz0 : -1 < z) (hz1 : z < 1)
    (hab : ⟪a,b⟫ = z) (hac : ⟪a,c⟫ = x) (hbc : ⟪b,c⟫ = y)
    (had : ⟪a,d⟫ = u) (hbd : ⟪b,d⟫ = v) :
    ∃ e : QuadPt ≃ₗᵢ[ℝ] QuadPt,
      e (quadCoord 1 0 0) = a ∧ e (quadDiagonal z) = b ∧
      0 ≤ quadGram x y z ∧ 0 ≤ quadGram u v z ∧
      (e (quadTip x y 1 z) = c ∨ e (quadTip x y (-1) z) = c) ∧
      (e (quadTip u v 1 z) = d ∨ e (quadTip u v (-1) z) = d) := by
  obtain ⟨e,he0,he1⟩ := exists_quad_pair_isometry a b ha hb z
    (le_of_lt hz0) (le_of_lt hz1) hab
  have hc0 : ⟪quadCoord 1 0 0,e.symm c⟫ = x := by
    calc
      _ = ⟪e (quadCoord 1 0 0),e (e.symm c)⟫ := (e.inner_map_map _ _).symm
      _ = x := by rw [he0,e.apply_symm_apply,hac]
  have hc1 : ⟪quadDiagonal z,e.symm c⟫ = y := by
    calc
      _ = ⟪e (quadDiagonal z),e (e.symm c)⟫ := (e.inner_map_map _ _).symm
      _ = y := by rw [he1,e.apply_symm_apply,hbc]
  have hd0 : ⟪quadCoord 1 0 0,e.symm d⟫ = u := by
    calc
      _ = ⟪e (quadCoord 1 0 0),e (e.symm d)⟫ := (e.inner_map_map _ _).symm
      _ = u := by rw [he0,e.apply_symm_apply,had]
  have hd1 : ⟪quadDiagonal z,e.symm d⟫ = v := by
    calc
      _ = ⟪e (quadDiagonal z),e (e.symm d)⟫ := (e.inner_map_map _ _).symm
      _ = v := by rw [he1,e.apply_symm_apply,hbd]
  obtain ⟨hG,hC⟩ := unit_point_eq_signed_quadTip (e.symm c) x y z
    (by rw [e.symm.norm_map,hc]) hz0 hz1 hc0 hc1
  obtain ⟨hH,hD⟩ := unit_point_eq_signed_quadTip (e.symm d) u v z
    (by rw [e.symm.norm_map,hd]) hz0 hz1 hd0 hd1
  refine ⟨e,he0,he1,hG,hH,?_,?_⟩
  · rcases hC with h | h
    · left; rw [← h,e.apply_symm_apply]
    · right; rw [← h,e.apply_symm_apply]
  · rcases hD with h | h
    · left; rw [← h,e.apply_symm_apply]
    · right; rw [← h,e.apply_symm_apply]

#print axioms unit_point_eq_signed_quadTip
#print axioms exists_quad_pair_isometry
#print axioms exists_actual_quad_registration

end Erdos1084.PaperBCompletion
