import PaperBCompletion.ActualDenseFacePricesRows
import PaperBCompletion.ActualDenseSharedRationalBudget
import PaperBCompletion.ActualSortedNontriangularFaces
import PaperBCompletion.ActualRationalFaceAreaFloors
import PaperBCompletion.ActualRationalFaceEnvelopes

/-! OFFLINE UNQUALIFIED. Every scalar input is the actual measure of the
genuine region indexed by the LABELLED sorted original orbit equivalence.
Equal lengths retain their separate Fin indices and original region labels. -/
namespace Erdos1084.PaperBCompletion
open Set MeasureTheory Erdos1084.Chain3D Erdos1084.Chain3D.PaperB Classical
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 600000
variable {X : Finset Pt} {o : Pt}

def actualDenseFacePricesRow (hX : UnitSeparated X) : ℕ×List ℕ :=
  (Fintype.card (ContactStarVertex X o),actualNontriangularLengths (o:=o) hX)

def actualDenseFacePricesFace (hX : UnitSeparated X)
    (i : Fin (actualNontriangularLengths (o:=o) hX).length) : ActualComplementaryFace X o :=
  actualDartOrbitRegion hX (actualSortedNontriangularFacesEquiv hX i).val

def actualDenseFacePricesA (hX : UnitSeparated X)
    (i : Fin (actualNontriangularLengths (o:=o) hX).length) : ℝ :=
  solidAngle.real (actualDenseFacePricesFace (o:=o) hX i).val

def actualDenseFacePricesZ (hX : UnitSeparated X)
    (i : Fin (actualNontriangularLengths (o:=o) hX).length) : ℝ :=
  solidAngle.real ((actualDenseFacePricesFace (o:=o) hX i).val∩actualRFree X o)

theorem actualDenseFacePrices_index_length (hX : UnitSeparated X)
    [Nontrivial (ContactStarVertex X o)] (hconn : (contactShortGraph X o).Connected)
    (i : Fin (actualNontriangularLengths (o:=o) hX).length) :
    actualWholeWalkLength hX (actualDenseFacePricesFace (o:=o) hX i)=
      (actualNontriangularLengths (o:=o) hX).get i := by
  let f := (actualSortedNontriangularFacesEquiv (o:=o) hX i).val
  let E := actualDartOrbitRegionEquiv hX hconn
  have H := actualWholeWalkLength_eq_orbitLength hX hconn (E f)
  change actualWholeWalkLength hX (E f)=actualDartOrbitLength hX (E.symm (E f)) at H
  rw [Equiv.symm_apply_apply] at H
  change actualWholeWalkLength hX (E f)=_
  exact H.trans (actualSortedNontriangularFaces_length (o:=o) hX i)

/-- Exact full labelled sum. No duplicate length is removed. -/
theorem actualDenseFacePrices_sum (hX : UnitSeparated X)
    (g : ActualComplementaryFace X o→ℝ) :
    (∑i : Fin (actualNontriangularLengths (o:=o) hX).length,
      g (actualDenseFacePricesFace (o:=o) hX i))=
      ∑f∈actualNontriangularOrbits (o:=o) hX,g (actualDartOrbitRegion hX f) := by
  exact actualSortedNontriangularFaces_sum (o:=o) hX
    (fun f=>g (actualDartOrbitRegion hX f))

/-- Every premise of the reused scalar row is derived from the original
point set and the GENERAL outer isoperimetric proposition. -/
theorem actualDenseFacePrices_actual_bounds (hOuter : GeneralSphericalOuterIsoperimetry)
    (hX : UnitSeparated X) (hconn : (contactShortGraph X o).Connected)
    (hN7 : 7≤Fintype.card (ContactStarVertex X o))
    (hN11 : Fintype.card (ContactStarVertex X o)≤11)
    (hdense : 3*Fintype.card (ContactStarVertex X o)≤(contactShortGraph X o).edgeFinset.card+
      (if Fintype.card (ContactStarVertex X o)=11 then 10 else 9)) :
    (∑i,actualDenseFacePricesA (o:=o) hX i)≤actualDenseRationalBudget (actualDenseFacePricesRow (o:=o) hX) ∧
    (∀i,actualFaceAreaFloor ((actualNontriangularLengths (o:=o) hX).get i)≤
      actualDenseFacePricesA (o:=o) hX i) ∧
    (∀i,0≤actualDenseFacePricesZ (o:=o) hX i) ∧
    (∀i,actualDenseFacePricesZ (o:=o) hX i≤min
      (rationalFaceEnvelope (12757759077/15625000000)
        (actualFaceAffineIntercept ((actualNontriangularLengths (o:=o) hX).get i))
        0 (actualDenseFacePricesA (o:=o) hX i))
      (rationalFaceEnvelope (12757759077/15625000000)
        (actualFaceCurvedIntercept ((actualNontriangularLengths (o:=o) hX).get i))
        (229228166653/1000000000000) (actualDenseFacePricesA (o:=o) hX i))) := by
  letI : Nontrivial (ContactStarVertex X o) := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have HR := actual_dense_graph_row_admission hX hconn hN7 hN11 hdense
  have Hrange := actualDenseFacePrices_row_lengths _ HR
  refine ⟨?_,?_,?_,?_⟩
  · have HS := actualDenseFacePrices_sum (o:=o) hX (fun F=>solidAngle.real F.val)
    change (∑i,actualDenseFacePricesA (o:=o) hX i)=_ at HS
    rw [HS]
    exact actualDenseTriangle_shared_rational_budget hX hconn hN7 hN11 hdense
  · intro i
    have HL := actualDenseFacePrices_index_length (o:=o) hX hconn i
    have H := actualWholeWalk_area_rational_floor hX hconn (by omega)
      (actualDenseFacePricesFace (o:=o) hX i)
      (by rw [HL];exact (Hrange i).1) (by rw [HL];exact (Hrange i).2)
    rw [HL] at H
    exact H
  · intro i
    exact ENNReal.toReal_nonneg
  · intro i
    have HL := actualDenseFacePrices_index_length (o:=o) hX hconn i
    have H := actualWholeWalk_Rfree_rational_envelopes hOuter hX hconn
      (actualDenseFacePricesFace (o:=o) hX i)
      (by rw [HL];exact (Hrange i).1) (by rw [HL];exact (Hrange i).2)
    rw [HL] at H
    exact H

#print axioms actualDenseFacePrices_index_length
#print axioms actualDenseFacePrices_sum
#print axioms actualDenseFacePrices_actual_bounds
end
end Erdos1084.PaperBCompletion
