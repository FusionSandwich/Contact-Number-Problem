import PaperBCompletion.CircleDegreeCertificate
import PaperBCompletion.ActualOrientedAngles

/-!
# At most five actual short edges at every contact ray

The unit-circle coordinates are those of the actual normalized tangents in
the determinant +1 frame. Their product bound is derived from unit separation
and the two short-spoke bounds; no third short edge or ordered fan is assumed.
The recovered harmonic-kernel method then bounds the actual neighbour count.
-/
namespace Erdos1084.PaperBCompletion

open Erdos1084.Chain3D Classical
open scoped RealInnerProductSpace

theorem normalized_shortTangent_inner (u v w : Pt)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    ⟪Erdos1084.Chain3D.PaperB.rayPoint (shortTangent u v),
      Erdos1084.Chain3D.PaperB.rayPoint (shortTangent u w)⟫ =
        triangleAngleCos ⟪v,w⟫ ⟪u,v⟫ ⟪u,w⟫ := by
  simp only [Erdos1084.Chain3D.PaperB.rayPoint,real_inner_smul_left,real_inner_smul_right,
    shortTangent_inner u v w hu,shortTangent_norm_root u v hu hv,
    shortTangent_norm_root u w hu hw,triangleAngleCos,triangleAngleDen,
    div_eq_mul_inv,mul_inv_rev]
  ring

theorem normalized_shortTangent_inner_le {u v w : Pt}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (ha0 : (1/3 : ℝ) ≤ ⟪u,v⟫) (ha1 : ⟪u,v⟫ ≤ 1/2)
    (hb0 : (1/3 : ℝ) ≤ ⟪u,w⟫) (hb1 : ⟪u,w⟫ ≤ 1/2)
    (hc : ⟪v,w⟫ ≤ (1/2 : ℝ)) :
    ⟪Erdos1084.Chain3D.PaperB.rayPoint (shortTangent u v),
      Erdos1084.Chain3D.PaperB.rayPoint (shortTangent u w)⟫ ≤ (7/16 : ℝ) := by
  rw [normalized_shortTangent_inner u v w hu hv hw]
  have hd := triangle_angle_den_pos _ _ ha0 ha1 hb0 hb1
  have hm : triangleAngleCos ⟪v,w⟫ ⟪u,v⟫ ⟪u,w⟫ ≤
      triangleAngleCos (1/2) ⟪u,v⟫ ⟪u,w⟫ := by
    unfold triangleAngleCos
    exact div_le_div_of_nonneg_right (sub_le_sub_right hc _) hd.le
  exact hm.trans (triangle_angle_cos_bounds _ _ _ (by norm_num) le_rfl ha0 ha1 hb0 hb1).2

theorem orientedTangentComplex_inner (u q r : Pt) (hu : ‖u‖ = 1)
    (hq : ⟪u,q⟫ = 0) (hr : ⟪u,r⟫ = 0) :
    (orientedTangentComplex u q).re*(orientedTangentComplex u r).re+
      (orientedTangentComplex u q).im*(orientedTangentComplex u r).im = ⟪q,r⟫ := by
  have hz := orientedFrame_first_coordinate u q hu hq
  have hz' := orientedFrame_first_coordinate u r hu hr
  have H := (orientedTangentFrame u).symm.inner_map_map q r
  rw [PiLp.inner_apply] at H
  simpa [orientedTangentComplex,Fin.sum_univ_succ,hz,hz',mul_comm] using H

noncomputable def actualShortTangentComplex {X : Finset Pt} {o : Pt}
    (u : ContactStarVertex X o) (v : ActualShortNeighbor u) : ℂ :=
  orientedTangentComplex (contactStarRay u)
    (Erdos1084.Chain3D.PaperB.rayPoint (shortTangent (contactStarRay u) (contactStarRay v.1)))

theorem actualShortTangentComplex_unit {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (u : ContactStarVertex X o) (v : ActualShortNeighbor u) :
    (actualShortTangentComplex u v).re^2+(actualShortTangentComplex u v).im^2 = 1 := by
  have hn := shortTangent_norm_lower _ _ (contactStarRay_norm u) (contactStarRay_norm v.1)
    v.2.2.le (contactStarRay_inner_le_half hX u v.1 v.2.1)
  have hn0 : 0 < ‖shortTangent (contactStarRay u) (contactStarRay v.1)‖ := by linarith
  have H := orientedTangentComplex_abs_one _ _ (contactStarRay_norm u)
    (shortTangent_ray_orthogonal _ _ (contactStarRay_norm u)) (rayPoint_norm_one _ hn0)
  change norm (actualShortTangentComplex u v) = 1 at H
  have hs := (Complex.normSq_eq_norm_sq (actualShortTangentComplex u v)).symm
  rw [H,Complex.normSq_apply] at hs
  nlinarith

theorem actualShortTangentComplex_separation {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (u : ContactStarVertex X o)
    (v w : ActualShortNeighbor u) (hne : v ≠ w) :
    (actualShortTangentComplex u v).re*(actualShortTangentComplex u w).re+
      (actualShortTangentComplex u v).im*(actualShortTangentComplex u w).im ≤ (7/16 : ℝ) := by
  unfold actualShortTangentComplex
  rw [orientedTangentComplex_inner _ _ _ (contactStarRay_norm u)
    (shortTangent_ray_orthogonal _ _ (contactStarRay_norm u))
    (shortTangent_ray_orthogonal _ _ (contactStarRay_norm u))]
  have hvw : v.1 ≠ w.1 := fun H => hne (Subtype.ext H)
  exact normalized_shortTangent_inner_le
    (contactStarRay_norm u) (contactStarRay_norm v.1) (contactStarRay_norm w.1)
    v.2.2.le (contactStarRay_inner_le_half hX u v.1 v.2.1)
    w.2.2.le (contactStarRay_inner_le_half hX u w.1 w.2.1)
    (contactStarRay_inner_le_half hX v.1 w.1 hvw)

/-- Every actual vertex of the original short graph has at most five neighbours. -/
theorem actual_short_valence_le_five {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (u : ContactStarVertex X o) :
    Fintype.card (ActualShortNeighbor u) ≤ 5 := by
  classical
  have H := unit_circle_card_le_five_tangent_bound
    (Finset.univ : Finset (ActualShortNeighbor u))
    (fun v => (actualShortTangentComplex u v).re)
    (fun v => (actualShortTangentComplex u v).im)
    (fun v _hv => actualShortTangentComplex_unit hX u v)
    (fun v _hv w _hw hne => actualShortTangentComplex_separation hX u v w hne)
  simpa using H

#print axioms normalized_shortTangent_inner_le
#print axioms actual_short_valence_le_five

end Erdos1084.PaperBCompletion
