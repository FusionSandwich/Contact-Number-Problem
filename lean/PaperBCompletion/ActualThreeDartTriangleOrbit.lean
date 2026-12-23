import PaperBCompletion.ActualThreeDartTriangle
import PaperBCompletion.ActualThreeDartTrianglePeriod
import PaperBCompletion.ActualThreeDartTriangleMeasure
import PaperBCompletion.ActualTriangularHubGeometry

/-! Every ACTUAL length-three boundary orbit is a true measured minor
triangle in a connected original graph with at least four vertices. -/
namespace Erdos1084.PaperBCompletion
open Set MeasureTheory Erdos1084.Chain3D Erdos1084.Chain3D.PaperB Classical
open scoped RealInnerProductSpace BigOperators
noncomputable section

theorem actual_three_dart_nodes_distinct {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (d : ActualStarDart X o)
    (hc : ((actualFaceSuccessor hX)^3) d=d) :
    d.fst≠d.snd ∧ d.fst≠(actualFaceSuccessor hX d).snd ∧
      d.snd≠(actualFaceSuccessor hX d).snd := by
  let t := actualThreeDartTriangle hX d hc
  exact ⟨t.ab.1,t.ac.1,t.bc.1⟩

theorem actual_length_three_orbit_is_short_triangle {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (hconn : (contactShortGraph X o).Connected)
    (hfour : 4≤Fintype.card (ContactStarVertex X o))
    (f : ActualDartOrbit (o:=o) hX) (hlen : actualDartOrbitLength hX f=3) :
    ∃t : ActualShortTriangle X o,actualDartOrbitRegion hX f=actualShortTriangleFace hX t := by
  revert hlen
  refine Quotient.inductionOn f ?_
  intro d hlen
  let a : ActualOrbitDart hX (actualDartOrbitClass hX d) := ⟨d,rfl⟩
  have hc : ((actualFaceSuccessor hX)^3) d=d := actual_orbit_length_three_cube hX _ hlen a
  refine ⟨actualThreeDartTriangle hX d hc,?_⟩
  change actualDartRightRegion hX d=_
  exact actual_three_dart_right_region_eq hX hconn hfour d hc

theorem actual_length_three_orbit_measured_girard {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (hconn : (contactShortGraph X o).Connected)
    (hfour : 4≤Fintype.card (ContactStarVertex X o))
    (f : ActualDartOrbit (o:=o) hX) (hlen : actualDartOrbitLength hX f=3) :
    ∃t : ActualShortTriangle X o,actualDartOrbitRegion hX f=actualShortTriangleFace hX t ∧
      solidAngle.real (actualDartOrbitRegion hX f).val=
      actualTriangleAngle (contactStarRay t.a) (contactStarRay t.b) (contactStarRay t.c)+
      actualTriangleAngle (contactStarRay t.b) (contactStarRay t.a) (contactStarRay t.c)+
      actualTriangleAngle (contactStarRay t.c) (contactStarRay t.a) (contactStarRay t.b)-Real.pi := by
  obtain ⟨t,ht⟩ := actual_length_three_orbit_is_short_triangle hX hconn hfour f hlen
  refine ⟨t,ht,?_⟩
  rw [ht]
  exact threeDart_triangle_face_girard hX t

theorem actual_length_three_orbit_joint_corner {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (hconn : (contactShortGraph X o).Connected)
    (hfour : 4≤Fintype.card (ContactStarVertex X o))
    (f : ActualDartOrbit (o:=o) hX) (hlen : actualDartOrbitLength hX f=3) :
    ∃t : ActualShortTriangle X o,actualDartOrbitRegion hX f=actualShortTriangleFace hX t ∧
      triangleBaseArea+
      cornerPayment (max (actualTriangleAngle (contactStarRay t.a) (contactStarRay t.b) (contactStarRay t.c)-triangleThreshold) 0)+
      cornerPayment (max (actualTriangleAngle (contactStarRay t.b) (contactStarRay t.a) (contactStarRay t.c)-triangleThreshold) 0)+
      cornerPayment (max (actualTriangleAngle (contactStarRay t.c) (contactStarRay t.a) (contactStarRay t.b)-triangleThreshold) 0)≤
        solidAngle.real (actualDartOrbitRegion hX f).val := by
  obtain ⟨t,ht⟩ := actual_length_three_orbit_is_short_triangle hX hconn hfour f hlen
  refine ⟨t,ht,?_⟩
  rw [ht]
  exact threeDart_triangle_face_joint_corner hX t

/-- EVERY original dart occurrence of an actual triangular orbit has its
actual incoming cyclic sector acute; no corner assignment is supplied. -/
theorem actual_length_three_orbit_occurrence_acute {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (hconn : (contactShortGraph X o).Connected)
    (hfour : 4≤Fintype.card (ContactStarVertex X o))
    (f : ActualDartOrbit (o:=o) hX) (hlen : actualDartOrbitLength hX f=3)
    (e : ActualOrbitDart hX f) :
    let u := e.val.snd
    let i := actualNeighborIndexEquiv hX u ⟨e.val.fst,e.val.adj.symm⟩
    Real.pi/3<dartCyclicSectorEnd u i-dartAngleIndexValue u i ∧
      dartCyclicSectorEnd u i-dartAngleIndexValue u i<Real.pi/2 := by
  obtain ⟨t,ht⟩ := actual_length_three_orbit_is_short_triangle hX hconn hfour f hlen
  have H := congrArg (actualDartOrbitRegion hX) e.property
  rw [actualDartOrbitRegion_class] at H
  exact actual_triangular_sector_acute hX e.val.snd _ ⟨t,H.trans ht⟩

#print axioms actual_three_dart_nodes_distinct
#print axioms actual_length_three_orbit_is_short_triangle
#print axioms actual_length_three_orbit_measured_girard
#print axioms actual_length_three_orbit_joint_corner
#print axioms actual_length_three_orbit_occurrence_acute
end
end Erdos1084.PaperBCompletion
