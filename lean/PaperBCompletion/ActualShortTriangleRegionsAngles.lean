import PaperBCompletion.ActualShortTriangleRegionsEndpoints

/-! Exact acute interior widths in the ORIGINAL sorted rotations at all
three corners. No supplied facial incidence or angle registration. -/
namespace Erdos1084.PaperBCompletion
open Set Erdos1084.Chain3D Erdos1084.Chain3D.PaperB
open scoped RealInnerProductSpace BigOperators
noncomputable section

theorem shortTriangle_angular_inner (u : Pt) (a b : ℝ) :
    ⟪dartAngularTangent u a,dartAngularTangent u b⟫=Real.cos (b-a) := by
  simp only [dartAngularTangent,LinearIsometryEquiv.inner_map_map,quadCoord_inner]
  rw [Real.cos_sub]
  ring

theorem shortTriangle_angular_angle (u : Pt) (a b : ℝ)
    (h0 : 0≤b-a) (hpi : b-a≤Real.pi) :
    InnerProductGeometry.angle (dartAngularTangent u a) (dartAngularTangent u b)=b-a := by
  rw [InnerProductGeometry.angle,shortTriangle_angular_inner,dartAngularTangent_norm,
    dartAngularTangent_norm,mul_one,div_one,Real.arccos_cos h0 hpi]

theorem actualShortTriangle_cyclic_gap_angle {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (t : ActualShortTriangle X o) (i : DartAngleIndex t.a)
    (hi : actualCyclicSectorRegion hX t.a i=actualShortTriangleFace hX t) :
    dartCyclicSectorEnd t.a i-dartAngleIndexValue t.a i=
      actualTriangleAngle (contactStarRay t.a) (contactStarRay t.b) (contactStarRay t.c) := by
  let z0 := shortTriangleIndexNeighbor hX t i
  let z1 := shortTriangleIndexNeighbor hX t (dartNextAngleIndex i)
  have h0 : 0<‖shortTangent (contactStarRay t.a) (contactStarRay z0.val)‖ := by
    have H := shortTangent_norm_lower _ _ (contactStarRay_norm t.a) (contactStarRay_norm z0.val)
      z0.property.2.le (contactStarRay_inner_le_half hX t.a z0.val z0.property.1)
    linarith only [H]
  have h1 : 0<‖shortTangent (contactStarRay t.a) (contactStarRay z1.val)‖ := by
    have H := shortTangent_norm_lower _ _ (contactStarRay_norm t.a) (contactStarRay_norm z1.val)
      z1.property.2.le (contactStarRay_inner_le_half hX t.a z1.val z1.property.1)
    linarith only [H]
  have ht0 := shortTriangle_index_tangent_polar hX t i
  have ht1 := shortTriangle_index_tangent_polar hX t (dartNextAngleIndex i)
  rw [←shortTriangle_cyclic_end_tangent] at ht1
  have H : InnerProductGeometry.angle
      (shortTangent (contactStarRay t.a) (contactStarRay z0.val))
      (shortTangent (contactStarRay t.a) (contactStarRay z1.val))=
      dartCyclicSectorEnd t.a i-dartAngleIndexValue t.a i := by
    rw [ht0,ht1,InnerProductGeometry.angle_smul_left_of_pos _ _ h0,
      InnerProductGeometry.angle_smul_right_of_pos _ _ h1]
    exact shortTriangle_angular_angle _ _ _ (sub_nonneg.mpr (dartCyclicSectorEnd_gt t.a i).le)
      (actualShortTriangle_cyclic_gap_le_pi hX t i hi)
  obtain h|h := actualShortTriangle_gap_endpoint_pair hX t i hi
  · change z0.val=t.b ∧ z1.val=t.c at h
    rw [h.1,h.2] at H
    exact H.symm
  · change z0.val=t.c ∧ z1.val=t.b at h
    rw [h.1,h.2,InnerProductGeometry.angle_comm] at H
    exact H.symm

theorem actualShortTriangle_cyclic_gap_acute {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (t : ActualShortTriangle X o) (i : DartAngleIndex t.a)
    (hi : actualCyclicSectorRegion hX t.a i=actualShortTriangleFace hX t) :
    Real.pi/3<dartCyclicSectorEnd t.a i-dartAngleIndexValue t.a i ∧
      dartCyclicSectorEnd t.a i-dartAngleIndexValue t.a i<Real.pi/2 := by
  rw [actualShortTriangle_cyclic_gap_angle hX t i hi,
    actualTriangleAngle_eq_corner _ _ _ (contactStarRay_norm t.a) (contactStarRay_norm t.b) (contactStarRay_norm t.c)]
  exact triangleCornerAngle_bounds _ _ _ t.bc.2.le
    (contactStarRay_inner_le_half hX t.b t.c t.bc.1) t.ab.2.le
    (contactStarRay_inner_le_half hX t.a t.b t.ab.1) t.ac.2.le
    (contactStarRay_inner_le_half hX t.a t.c t.ac.1)

theorem actualShortTriangleFace_rotate {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (t : ActualShortTriangle X o) :
    actualShortTriangleFace hX t.rotate=actualShortTriangleFace hX t := by
  apply Subtype.ext
  rw [actualShortTriangleFace_val,actualShortTriangleFace_val,actualShortTriangleInterior_rotate]

/-- All three ACTUAL original corner rotations contain the genuine triangle
region with the exact acute interior width. -/
theorem actualShortTriangle_three_corner_gaps {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (t : ActualShortTriangle X o) :
    ∃ia : DartAngleIndex t.a,∃ib : DartAngleIndex t.b,∃ic : DartAngleIndex t.c,
      actualCyclicSectorRegion hX t.a ia=actualShortTriangleFace hX t ∧
      actualCyclicSectorRegion hX t.b ib=actualShortTriangleFace hX t ∧
      actualCyclicSectorRegion hX t.c ic=actualShortTriangleFace hX t ∧
      dartCyclicSectorEnd t.a ia-dartAngleIndexValue t.a ia=
        actualTriangleAngle (contactStarRay t.a) (contactStarRay t.b) (contactStarRay t.c) ∧
      dartCyclicSectorEnd t.b ib-dartAngleIndexValue t.b ib=
        actualTriangleAngle (contactStarRay t.b) (contactStarRay t.c) (contactStarRay t.a) ∧
      dartCyclicSectorEnd t.c ic-dartAngleIndexValue t.c ic=
        actualTriangleAngle (contactStarRay t.c) (contactStarRay t.a) (contactStarRay t.b) := by
  obtain ⟨ia,ha⟩ := actualShortTriangle_corner_cyclic_sector_exists hX t
  obtain ⟨ib,hb⟩ := actualShortTriangle_corner_cyclic_sector_exists hX t.rotate
  obtain ⟨ic,hc⟩ := actualShortTriangle_corner_cyclic_sector_exists hX t.rotate.rotate
  refine ⟨ia,ib,ic,ha,?_,?_,actualShortTriangle_cyclic_gap_angle hX t ia ha,
    actualShortTriangle_cyclic_gap_angle hX t.rotate ib hb,
    actualShortTriangle_cyclic_gap_angle hX t.rotate.rotate ic hc⟩
  · rwa [actualShortTriangleFace_rotate] at hb
  · rwa [actualShortTriangleFace_rotate,actualShortTriangleFace_rotate] at hc

#print axioms actualShortTriangle_cyclic_gap_angle
#print axioms actualShortTriangle_cyclic_gap_acute
#print axioms actualShortTriangle_three_corner_gaps
end
end Erdos1084.PaperBCompletion
