import PaperBCompletion.ActualFourDartCornerBank
import PaperBCompletion.ActualFourDartCycle
import PaperBCompletion.ActualWholeWalkGaussBonnet

/-! The actual Fin4 successor enumeration is bijective onto the ENTIRE
actual orbit fibre. Original corner bank and whole-walk area are exact
four-gap sums; no occurrence is discarded or geometrically reassigned. -/
namespace Erdos1084.PaperBCompletion
open Set MeasureTheory Erdos1084.Chain3D Erdos1084.Chain3D.PaperB Classical
open scoped BigOperators RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
variable {X : Finset Pt} {o : Pt}

def fourDartOrbitMap (hX : UnitSeparated X) (f : ActualDartOrbit (o:=o) hX)
    (d : ActualOrbitDart hX f) (i : Fin 4) : ActualOrbitDart hX f :=
  ((actualOrbitDartSuccessor hX f)^i.val) d

theorem fourDartOrbitMap_vertex (hX : UnitSeparated X) (f : ActualDartOrbit (o:=o) hX)
    (d : ActualOrbitDart hX f) (i : Fin 4) :
    (fourDartOrbitMap hX f d i).val.fst=actualFourDartVertices hX d.val i := by
  fin_cases i <;> simp [fourDartOrbitMap,actualFourDartVertices,pow_succ,
    Equiv.Perm.mul_apply,actualOrbitDartSuccessor,actualFaceSuccessor_adjacent]

theorem fourDartOrbitMap_injective (hX : UnitSeparated X) (hconn : (contactShortGraph X o).Connected)
    (hfour : 4≤Fintype.card (ContactStarVertex X o))
    (f : ActualDartOrbit (o:=o) hX) (hlen : actualDartOrbitLength hX f=4) (d : ActualOrbitDart hX f) :
    Function.Injective (fourDartOrbitMap hX f d) := by
  intro i j hij
  have H := congrArg (fun e : ActualOrbitDart hX f=>e.val.fst) hij
  change (fourDartOrbitMap hX f d i).val.fst=(fourDartOrbitMap hX f d j).val.fst at H
  rw [fourDartOrbitMap_vertex,fourDartOrbitMap_vertex] at H
  exact actual_four_dart_vertices_distinct hX hconn hfour f hlen d H

def fourDartOrbitEnumeration (hX : UnitSeparated X) (hconn : (contactShortGraph X o).Connected)
    (hfour : 4≤Fintype.card (ContactStarVertex X o))
    (f : ActualDartOrbit (o:=o) hX) (hlen : actualDartOrbitLength hX f=4) (d : ActualOrbitDart hX f) :
    Fin 4≃ActualOrbitDart hX f :=
  Equiv.ofBijective (fourDartOrbitMap hX f d) ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨fourDartOrbitMap_injective hX hconn hfour f hlen d,by rw [Fintype.card_fin]; exact hlen.symm⟩)

theorem actual_four_dart_original_corner_bank (hX : UnitSeparated X)
    [Nontrivial (ContactStarVertex X o)] (hconn : (contactShortGraph X o).Connected)
    (hfour : 4≤Fintype.card (ContactStarVertex X o))
    (f : ActualDartOrbit (o:=o) hX) (hlen : actualDartOrbitLength hX f=4) (d : ActualOrbitDart hX f) :
    actualRegionCornerAngleSum hX (actualDartOrbitRegion hX f)=
      ∑i : Fin 4,fourDartIncomingGap hX (fourDartOrbitMap hX f d i).val := by
  rw [actual_orbit_corner_bank hX hconn f]
  exact ((fourDartOrbitEnumeration hX hconn hfour f hlen d).sum_comp
    (fun e=>fourDartIncomingGap hX e.val)).symm

theorem fourDart_incoming_gap_ge_angle (hX : UnitSeparated X) (d : ActualStarDart X o) :
    actualTriangleAngle (contactStarRay d.snd) (contactStarRay d.fst)
      (contactStarRay (actualFaceSuccessor hX d).snd)≤fourDartIncomingGap hX d :=
  fourDart_actual_gap_ge_intrinsic hX d.snd ⟨d.fst,d.adj.symm⟩
    ⟨(actualFaceSuccessor hX d).snd,actualFaceSuccessor_short hX d⟩
    (threeDart_actual_transition hX d)

theorem actual_four_dart_area_eq_gap_sum (hX : UnitSeparated X)
    [Nontrivial (ContactStarVertex X o)] (hconn : (contactShortGraph X o).Connected)
    (hfour : 4≤Fintype.card (ContactStarVertex X o))
    (f : ActualDartOrbit (o:=o) hX) (hlen : actualDartOrbitLength hX f=4) (d : ActualOrbitDart hX f) :
    solidAngle.real (actualDartOrbitRegion hX f).val=
      (∑i : Fin 4,fourDartIncomingGap hX (fourDartOrbitMap hX f d i).val)-2*Real.pi := by
  let E := actualDartOrbitRegionEquiv hX hconn
  have H := actualWholeWalk_gaussBonnet_orbit hX hconn (E f)
  change solidAngle.real (E f).val=actualRegionCornerAngleSum hX (E f)-
    ((actualDartOrbitLength hX (E.symm (E f)):ℝ)-2)*Real.pi at H
  rw [Equiv.symm_apply_apply,hlen] at H
  change solidAngle.real (actualDartOrbitRegion hX f).val=actualRegionCornerAngleSum hX (actualDartOrbitRegion hX f)-
    ((4:ℝ)-2)*Real.pi at H
  rw [actual_four_dart_original_corner_bank hX hconn hfour f hlen d] at H
  norm_num at H
  exact H

#print axioms fourDartOrbitMap_injective
#print axioms fourDartOrbitEnumeration
#print axioms actual_four_dart_original_corner_bank
#print axioms actual_four_dart_area_eq_gap_sum
end
end Erdos1084.PaperBCompletion
