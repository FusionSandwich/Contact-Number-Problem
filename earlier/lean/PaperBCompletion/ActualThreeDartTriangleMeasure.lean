import PaperBCompletion.ActualShortTriangleRegions
import PaperBCompletion.SphericalTriangleMeasureFinal

/-! True measured area of the genuine OPEN triangle region. Its three
original boundary arcs are proved angular-null, not silently included. -/
namespace Erdos1084.PaperBCompletion
open Set MeasureTheory Erdos1084.Chain3D Erdos1084.Chain3D.PaperB
open scoped RealInnerProductSpace
noncomputable section

theorem threeDart_triangle_face_measure_eq_closed {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (t : ActualShortTriangle X o) :
    solidAngle (actualShortTriangleFace hX t).val=
      solidAngle (sphericalMinorTriangle (contactStarRay t.a) (contactStarRay t.b) (contactStarRay t.c)) := by
  have hsub : actualShortTriangleInterior hX t⊆actualShortTriangleClosed hX t := fun p hp i=>(hp i).le
  have hn : solidAngle (actualShortTriangleClosed hX t \ actualShortTriangleInterior hX t)=0 :=
    measure_mono_null (shortTriangleClosed_boundary_subset_trace hX t) (actualSphericalTrace_solidAngle_zero hX)
  have he : actualShortTriangleClosed hX t \ (actualShortTriangleClosed hX t \ actualShortTriangleInterior hX t)=
      actualShortTriangleInterior hX t := by
    ext p
    constructor
    · rintro ⟨hp,hn⟩
      by_contra hh
      exact hn ⟨hp,hh⟩
    · intro hp
      exact ⟨hsub hp,fun hh=>hh.2 hp⟩
  have H : solidAngle (actualShortTriangleClosed hX t \ (actualShortTriangleClosed hX t \ actualShortTriangleInterior hX t))=
      solidAngle (actualShortTriangleClosed hX t) := measure_diff_null hn
  rw [he,actualShortTriangleClosed_eq] at H
  rwa [actualShortTriangleFace_val]

theorem threeDart_triangle_face_girard {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (t : ActualShortTriangle X o) :
    solidAngle.real (actualShortTriangleFace hX t).val=
      actualTriangleAngle (contactStarRay t.a) (contactStarRay t.b) (contactStarRay t.c)+
      actualTriangleAngle (contactStarRay t.b) (contactStarRay t.a) (contactStarRay t.c)+
      actualTriangleAngle (contactStarRay t.c) (contactStarRay t.a) (contactStarRay t.b)-Real.pi := by
  change (solidAngle (actualShortTriangleFace hX t).val).toReal=_
  rw [threeDart_triangle_face_measure_eq_closed]
  exact actualSphericalTriangle_girard _ _ _ (contactStarRay_norm t.a) (contactStarRay_norm t.b)
    (contactStarRay_norm t.c) t.ab.2.le (contactStarRay_inner_le_half hX t.a t.b t.ab.1)
    t.ac.2.le (contactStarRay_inner_le_half hX t.a t.c t.ac.1)
    t.bc.2.le (contactStarRay_inner_le_half hX t.b t.c t.bc.1)

theorem threeDart_triangle_face_joint_corner {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (t : ActualShortTriangle X o) :
    triangleBaseArea+
      cornerPayment (max (actualTriangleAngle (contactStarRay t.a) (contactStarRay t.b) (contactStarRay t.c)-triangleThreshold) 0)+
      cornerPayment (max (actualTriangleAngle (contactStarRay t.b) (contactStarRay t.a) (contactStarRay t.c)-triangleThreshold) 0)+
      cornerPayment (max (actualTriangleAngle (contactStarRay t.c) (contactStarRay t.a) (contactStarRay t.b)-triangleThreshold) 0)≤
      solidAngle.real (actualShortTriangleFace hX t).val := by
  change _≤(solidAngle (actualShortTriangleFace hX t).val).toReal
  rw [threeDart_triangle_face_measure_eq_closed]
  exact actualSphericalTriangle_joint_corner _ _ _ (contactStarRay_norm t.a) (contactStarRay_norm t.b)
    (contactStarRay_norm t.c) t.ab.2.le (contactStarRay_inner_le_half hX t.a t.b t.ab.1)
    t.ac.2.le (contactStarRay_inner_le_half hX t.a t.c t.ac.1)
    t.bc.2.le (contactStarRay_inner_le_half hX t.b t.c t.bc.1)

#print axioms threeDart_triangle_face_measure_eq_closed
#print axioms threeDart_triangle_face_girard
#print axioms threeDart_triangle_face_joint_corner
end
end Erdos1084.PaperBCompletion
