import PaperBCompletion.ActualFourDartDiagonal
import PaperBCompletion.SphericalQuadrilateralMeasureActual

/-! Both ORIGINAL diagonal exclusions feed the qualified actual four-ray
registration and measured floor. Opposite-tip signs and strict Gram
positivity are DERIVED by that theorem, never supplied by this caller.
Genuine-region versus minor-quadrilateral comparison is separate. -/
namespace Erdos1084.PaperBCompletion
open Set MeasureTheory Erdos1084.Chain3D Erdos1084.Chain3D.PaperB Classical
open scoped RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

theorem actual_four_dart_diagonal_cosines_le_third {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (hconn : (contactShortGraph X o).Connected)
    (hfive : 5≤Fintype.card (ContactStarVertex X o)) (e : ActualStarDart X o)
    (hp : ((actualFaceSuccessor hX)^4) e=e) :
    ⟪contactStarRay (actualFourDartVertices hX e 0),contactStarRay (actualFourDartVertices hX e 2)⟫≤(1/3:ℝ) ∧
    ⟪contactStarRay (actualFourDartVertices hX e 1),contactStarRay (actualFourDartVertices hX e 3)⟫≤(1/3:ℝ) := by
  have Hnot := actual_four_dart_diagonals_not_short hX hconn hfive e hp
  have Hinj := actual_four_dart_vertices_distinct_of_period hX hconn (by omega) e hp
  have h02 : actualFourDartVertices hX e 0≠actualFourDartVertices hX e 2 := by
    intro he
    have H : (0:Fin 4)=2 := Hinj he
    exact (by decide : (0:Fin 4)≠2) H
  have h13 : actualFourDartVertices hX e 1≠actualFourDartVertices hX e 3 := by
    intro he
    have H : (1:Fin 4)=3 := Hinj he
    exact (by decide : (1:Fin 4)≠3) H
  constructor
  · apply le_of_not_gt
    intro h
    exact Hnot.1 ⟨h02,h⟩
  · apply le_of_not_gt
    intro h
    exact Hnot.2 ⟨h13,h⟩

theorem actual_four_dart_minor_quad_floor {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (hconn : (contactShortGraph X o).Connected)
    (hfive : 5≤Fintype.card (ContactStarVertex X o)) (e : ActualStarDart X o)
    (hp : ((actualFaceSuccessor hX)^4) e=e) :
    2*(Real.arccos (1/9)+2*Real.arccos (1/Real.sqrt 6)-Real.pi)≤
      solidAngle.real (sphericalMinorQuadrilateral
        (contactStarRay (actualFourDartVertices hX e 0)) (contactStarRay (actualFourDartVertices hX e 2))
        (contactStarRay (actualFourDartVertices hX e 1)) (contactStarRay (actualFourDartVertices hX e 3))) := by
  let p := actualFourDartVertices hX e
  let a := contactStarRay (p 0)
  let b := contactStarRay (p 2)
  let c := contactStarRay (p 1)
  let d := contactStarRay (p 3)
  have HR := actual_four_dart_rim_adjacencies hX e hp
  have Hdiag := actual_four_dart_diagonal_cosines_le_third hX hconn hfive e hp
  have hx0 : (1/3:ℝ)≤⟪a,c⟫ := HR.1.2.le
  have hx1 : ⟪a,c⟫≤(1/2:ℝ) := contactStarRay_inner_le_half hX (p 0) (p 1) HR.1.1
  have hy0 : (1/3:ℝ)≤⟪b,c⟫ := HR.2.1.symm.2.le
  have hy1 : ⟪b,c⟫≤(1/2:ℝ) := contactStarRay_inner_le_half hX (p 2) (p 1) HR.2.1.1.symm
  have hu0 : (1/3:ℝ)≤⟪a,d⟫ := HR.2.2.2.symm.2.le
  have hu1 : ⟪a,d⟫≤(1/2:ℝ) := contactStarRay_inner_le_half hX (p 0) (p 3) HR.2.2.2.1.symm
  have hv0 : (1/3:ℝ)≤⟪b,d⟫ := HR.2.2.1.2.le
  have hv1 : ⟪b,d⟫≤(1/2:ℝ) := contactStarRay_inner_le_half hX (p 2) (p 3) HR.2.2.1.1
  exact actual_four_ray_quad_measured_floor a b c d
    (contactStarRay_norm (p 0)) (contactStarRay_norm (p 2))
    (contactStarRay_norm (p 1)) (contactStarRay_norm (p 3))
    ⟪a,c⟫ ⟪b,c⟫ ⟪a,d⟫ ⟪b,d⟫ ⟪a,b⟫
    hx0 hx1 hy0 hy1 hu0 hu1 hv0 hv1 Hdiag.1 rfl rfl rfl rfl rfl Hdiag.2

theorem actual_orbit_length_four_minor_quad_floor {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (hconn : (contactShortGraph X o).Connected)
    (hfive : 5≤Fintype.card (ContactStarVertex X o))
    (f : ActualDartOrbit (o:=o) hX) (hlen : actualDartOrbitLength hX f=4) (e : ActualOrbitDart hX f) :
    2*(Real.arccos (1/9)+2*Real.arccos (1/Real.sqrt 6)-Real.pi)≤
      solidAngle.real (sphericalMinorQuadrilateral
        (contactStarRay (actualFourDartVertices hX e.val 0)) (contactStarRay (actualFourDartVertices hX e.val 2))
        (contactStarRay (actualFourDartVertices hX e.val 1)) (contactStarRay (actualFourDartVertices hX e.val 3))) :=
  actual_four_dart_minor_quad_floor hX hconn hfive e.val (actual_orbit_length_four_fourth hX f hlen e)

#print axioms actual_four_dart_diagonal_cosines_le_third
#print axioms actual_four_dart_minor_quad_floor
#print axioms actual_orbit_length_four_minor_quad_floor
end
end Erdos1084.PaperBCompletion
