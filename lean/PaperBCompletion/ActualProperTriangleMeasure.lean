import PaperBCompletion.ActualProperTriangleMeasureGeometry

/-! General measured Girard for the actual proper refinement triangles.
The actual Gram and legal cosine ranges are derived from their constructed
unit/independence data. The previously qualified general lune proof is reused. -/
namespace Erdos1084.PaperBCompletion
open Erdos1084.Chain3D Erdos1084.Chain3D.PaperB Set MeasureTheory
open scoped RealInnerProductSpace
noncomputable section

private theorem proper_canonical_closed {a b c : Pt} (h : ActualProperConeTriangle a b c) :
    IsClosed (canonicalSphericalTriangle ⟪a,c⟫ ⟪b,c⟫ ⟪a,b⟫) := by
  have hab := (actual_proper_triangle_cosine_bounds h).1
  rw [canonicalSphericalTriangle_general_eq _ _ _ (by linarith only [hab.1]) hab.2
    (actual_proper_triangle_gram_pos h)]
  exact ((triangleHemisphere_isClosed _).inter (triangleHemisphere_isClosed _)).inter
    (triangleHemisphere_isClosed _)

theorem actual_proper_triangle_measure_transport {a b c : Pt} (h : ActualProperConeTriangle a b c) :
    solidAngle (sphericalMinorTriangle a b c)=
      solidAngle (canonicalSphericalTriangle ⟪a,c⟫ ⟪b,c⟫ ⟪a,b⟫) := by
  have hab := (actual_proper_triangle_cosine_bounds h).1
  obtain ⟨e,he0,he1,he2⟩ := exists_actual_triangle_registration a b c h.norm_a h.norm_b h.norm_c
    ⟪a,c⟫ ⟪b,c⟫ ⟪a,b⟫ (by linarith only [hab.1]) hab.2 rfl rfl rfl
  have H := solidAngle_sphericalMinorTriangle_map e (quadCoord 1 0 0)
    (quadDiagonal ⟪a,b⟫) (quadTip ⟪a,c⟫ ⟪b,c⟫ 1 ⟪a,b⟫)
    (proper_canonical_closed h).measurableSet
  rwa [he0,he1,he2] at H

theorem actual_proper_triangle_isClosed {a b c : Pt} (h : ActualProperConeTriangle a b c) :
    IsClosed (sphericalMinorTriangle a b c) := by
  have hab := (actual_proper_triangle_cosine_bounds h).1
  obtain ⟨e,he0,he1,he2⟩ := exists_actual_triangle_registration a b c h.norm_a h.norm_b h.norm_c
    ⟪a,c⟫ ⟪b,c⟫ ⟪a,b⟫ (by linarith only [hab.1]) hab.2 rfl rfl rfl
  have H := sphericalMinorTriangle_isometry_preimage e.symm a b c
  have ha0 : e.symm a=quadCoord 1 0 0 := by rw [←he0,e.symm_apply_apply]
  have hb0 : e.symm b=quadDiagonal ⟪a,b⟫ := by
    have K := congrArg (fun p : Pt=>e.symm p) he1
    simpa only [e.symm_apply_apply] using K.symm
  have hc0 : e.symm c=quadTip ⟪a,c⟫ ⟪b,c⟫ 1 ⟪a,b⟫ := by
    have K := congrArg (fun p : Pt=>e.symm p) he2
    simpa only [e.symm_apply_apply] using K.symm
  rw [ha0,hb0,hc0] at H
  rw [←H]
  exact (proper_canonical_closed h).preimage (triangleSphereMap_continuous e.symm)

/-- True measured area, with no supplied Gram positivity or area formula.
The three corner functions use the actual original inner products. -/
theorem actual_proper_triangle_girard {a b c : Pt} (h : ActualProperConeTriangle a b c) :
    solidAngle.real (sphericalMinorTriangle a b c)=
      triangleCornerAngle ⟪a,c⟫ ⟪b,c⟫ ⟪a,b⟫+
      triangleCornerAngle ⟪b,c⟫ ⟪a,c⟫ ⟪a,b⟫+
      triangleCornerAngle ⟪a,b⟫ ⟪a,c⟫ ⟪b,c⟫-Real.pi := by
  obtain ⟨hab,hac,hbc⟩ := actual_proper_triangle_cosine_bounds h
  change (solidAngle (sphericalMinorTriangle a b c)).toReal=_
  rw [actual_proper_triangle_measure_transport h]
  exact canonicalSphericalTriangle_general_girard _ _ _
    (by nlinarith only [hac.1,hac.2]) (by nlinarith only [hbc.1,hbc.2])
    (by linarith only [hab.1]) hab.2 (actual_proper_triangle_gram_pos h)

#print axioms actual_proper_triangle_measure_transport
#print axioms actual_proper_triangle_isClosed
#print axioms actual_proper_triangle_girard
end
end Erdos1084.PaperBCompletion
