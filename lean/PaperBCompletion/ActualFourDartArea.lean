import PaperBCompletion.ActualFourDartMinorArea
import PaperBCompletion.ActualFourDartQuadGirard
import PaperBCompletion.ActualFourDartOrbitEnumeration

/-! Actual genuine FOUR-DART region lower area. The minor quad is NOT
assumed to be the region: exact ORIGINAL whole-walk Girard and all actual
gap inequalities compare their measured areas, including a major region. -/
namespace Erdos1084.PaperBCompletion
open Set MeasureTheory Erdos1084.Chain3D Erdos1084.Chain3D.PaperB Classical
open scoped BigOperators RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
variable {X : Finset Pt} {o : Pt}

def fourDartIntrinsicCorner (hX : UnitSeparated X) (e : ActualStarDart X o) : ℝ :=
  actualTriangleAngle (contactStarRay e.snd) (contactStarRay e.fst)
    (contactStarRay (actualFaceSuccessor hX e).snd)

theorem fourDart_angle_spokes_comm (a b c : QuadPt) :
    actualTriangleAngle a b c=actualTriangleAngle a c b := InnerProductGeometry.angle_comm _ _

theorem fourDart_intrinsic_four_sum (hX : UnitSeparated X)
    (f : ActualDartOrbit (o:=o) hX) (hlen : actualDartOrbitLength hX f=4) (e : ActualOrbitDart hX f) :
    (∑i : Fin 4,fourDartIntrinsicCorner hX (fourDartOrbitMap hX f e i).val)=
      actualTriangleAngle (contactStarRay (actualFourDartVertices hX e.val 0))
        (contactStarRay (actualFourDartVertices hX e.val 1)) (contactStarRay (actualFourDartVertices hX e.val 3))+
      actualTriangleAngle (contactStarRay (actualFourDartVertices hX e.val 2))
        (contactStarRay (actualFourDartVertices hX e.val 1)) (contactStarRay (actualFourDartVertices hX e.val 3))+
      actualTriangleAngle (contactStarRay (actualFourDartVertices hX e.val 1))
        (contactStarRay (actualFourDartVertices hX e.val 0)) (contactStarRay (actualFourDartVertices hX e.val 2))+
      actualTriangleAngle (contactStarRay (actualFourDartVertices hX e.val 3))
        (contactStarRay (actualFourDartVertices hX e.val 0)) (contactStarRay (actualFourDartVertices hX e.val 2)) := by
  let v := actualFourDartVertices hX e.val
  have hp := actual_orbit_length_four_fourth hX f hlen e
  have Hexp := fourDart_fourth_expanded hX e.val hp
  have Hend : (actualFaceSuccessor hX (actualFaceSuccessor hX (actualFaceSuccessor hX e.val))).snd=e.val.fst := by
    have H := congrArg (fun q : ActualStarDart X o=>q.fst) Hexp
    simpa only [actualFaceSuccessor_adjacent] using H
  have H0 : fourDartIntrinsicCorner hX (fourDartOrbitMap hX f e 0).val=
      actualTriangleAngle (contactStarRay (v 1)) (contactStarRay (v 0)) (contactStarRay (v 2)) := rfl
  have H1 : fourDartIntrinsicCorner hX (fourDartOrbitMap hX f e 1).val=
      actualTriangleAngle (contactStarRay (v 2)) (contactStarRay (v 1)) (contactStarRay (v 3)) := rfl
  have H2 : fourDartIntrinsicCorner hX (fourDartOrbitMap hX f e 2).val=
      actualTriangleAngle (contactStarRay (v 3)) (contactStarRay (v 0)) (contactStarRay (v 2)) := by
    change actualTriangleAngle (contactStarRay (v 3)) (contactStarRay (v 2))
      (contactStarRay (actualFaceSuccessor hX (actualFaceSuccessor hX (actualFaceSuccessor hX e.val))).snd)=_
    rw [Hend]
    exact fourDart_angle_spokes_comm _ _ _
  have H3 : fourDartIntrinsicCorner hX (fourDartOrbitMap hX f e 3).val=
      actualTriangleAngle (contactStarRay (v 0)) (contactStarRay (v 1)) (contactStarRay (v 3)) := by
    change actualTriangleAngle
      (contactStarRay (actualFaceSuccessor hX (actualFaceSuccessor hX (actualFaceSuccessor hX e.val))).snd)
      (contactStarRay (v 3))
      (contactStarRay (actualFaceSuccessor hX (actualFaceSuccessor hX
        (actualFaceSuccessor hX (actualFaceSuccessor hX e.val)))).snd)=_
    rw [Hend,Hexp]
    exact fourDart_angle_spokes_comm _ _ _
  rw [Fin.sum_univ_four,H0,H1,H2,H3]
  ring

theorem actual_four_dart_minor_quad_intrinsic_girard (hX : UnitSeparated X)
    (hconn : (contactShortGraph X o).Connected) (hfive : 5≤Fintype.card (ContactStarVertex X o))
    (f : ActualDartOrbit (o:=o) hX) (hlen : actualDartOrbitLength hX f=4) (e : ActualOrbitDart hX f) :
    solidAngle.real (sphericalMinorQuadrilateral
        (contactStarRay (actualFourDartVertices hX e.val 0)) (contactStarRay (actualFourDartVertices hX e.val 2))
        (contactStarRay (actualFourDartVertices hX e.val 1)) (contactStarRay (actualFourDartVertices hX e.val 3)))=
      (∑i : Fin 4,fourDartIntrinsicCorner hX (fourDartOrbitMap hX f e i).val)-2*Real.pi := by
  let p := actualFourDartVertices hX e.val
  let a := contactStarRay (p 0)
  let b := contactStarRay (p 2)
  let c := contactStarRay (p 1)
  let d := contactStarRay (p 3)
  have hp := actual_orbit_length_four_fourth hX f hlen e
  have HR := actual_four_dart_rim_adjacencies hX e.val hp
  have Hdiag := actual_four_dart_diagonal_cosines_le_third hX hconn hfive e.val hp
  have hx0 : (1/3:ℝ)≤⟪a,c⟫ := HR.1.2.le
  have hx1 : ⟪a,c⟫≤(1/2:ℝ) := contactStarRay_inner_le_half hX (p 0) (p 1) HR.1.1
  have hy0 : (1/3:ℝ)≤⟪b,c⟫ := HR.2.1.symm.2.le
  have hy1 : ⟪b,c⟫≤(1/2:ℝ) := contactStarRay_inner_le_half hX (p 2) (p 1) HR.2.1.1.symm
  have hu0 : (1/3:ℝ)≤⟪a,d⟫ := HR.2.2.2.symm.2.le
  have hu1 : ⟪a,d⟫≤(1/2:ℝ) := contactStarRay_inner_le_half hX (p 0) (p 3) HR.2.2.2.1.symm
  have hv0 : (1/3:ℝ)≤⟪b,d⟫ := HR.2.2.1.2.le
  have hv1 : ⟪b,d⟫≤(1/2:ℝ) := contactStarRay_inner_le_half hX (p 2) (p 3) HR.2.2.1.1
  have H := actual_quad_intrinsic_girard a b c d
    (contactStarRay_norm (p 0)) (contactStarRay_norm (p 2))
    (contactStarRay_norm (p 1)) (contactStarRay_norm (p 3))
    ⟪a,c⟫ ⟪b,c⟫ ⟪a,d⟫ ⟪b,d⟫ ⟪a,b⟫
    hx0 hx1 hy0 hy1 hu0 hu1 hv0 hv1 Hdiag.1 rfl rfl rfl rfl rfl Hdiag.2
  rw [fourDart_intrinsic_four_sum hX f hlen e]
  exact H

theorem actual_length_four_region_area_floor (hX : UnitSeparated X)
    (hconn : (contactShortGraph X o).Connected) (hfive : 5≤Fintype.card (ContactStarVertex X o))
    (f : ActualDartOrbit (o:=o) hX) (hlen : actualDartOrbitLength hX f=4) :
    2*(Real.arccos (1/9)+2*Real.arccos (1/Real.sqrt 6)-Real.pi)≤
      solidAngle.real (actualDartOrbitRegion hX f).val := by
  classical
  letI : Nontrivial (ContactStarVertex X o) := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨e⟩ : Nonempty (ActualOrbitDart hX f) := Fintype.card_pos_iff.mp (by
    change 0<actualDartOrbitLength hX f
    rw [hlen]
    norm_num)
  have Hfloor := actual_orbit_length_four_minor_quad_floor hX hconn hfive f hlen e
  have Hminor := actual_four_dart_minor_quad_intrinsic_girard hX hconn hfive f hlen e
  have Hregion := actual_four_dart_area_eq_gap_sum hX hconn (by omega) f hlen e
  have Hle : (∑i : Fin 4,fourDartIntrinsicCorner hX (fourDartOrbitMap hX f e i).val)≤
      ∑i : Fin 4,fourDartIncomingGap hX (fourDartOrbitMap hX f e i).val :=
    Finset.sum_le_sum (fun i _=>fourDart_incoming_gap_ge_angle hX (fourDartOrbitMap hX f e i).val)
  exact Hfloor.trans (by linarith only [Hminor,Hregion,Hle])

#print axioms fourDart_intrinsic_four_sum
#print axioms actual_four_dart_minor_quad_intrinsic_girard
#print axioms actual_length_four_region_area_floor
end
end Erdos1084.PaperBCompletion
