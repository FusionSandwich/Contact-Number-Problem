import PaperBCompletion.ActualDenseFacePricesData
import PaperBCompletion.ActualNontriangularHoleBank

/-! OFFLINE UNQUALIFIED. Actual connected dense physical local prices,
with the sole marked seven-vertex hexagon exception kept explicit. No
actual areas, scalar budget, face list, row or price is supplied. -/
namespace Erdos1084.PaperBCompletion
open Set MeasureTheory Erdos1084.Chain3D Erdos1084.Chain3D.PaperB Classical
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 600000
variable {X : Finset Pt} {o : Pt}

theorem actual_dense_face_physical_price
    (hInner : GeneralSphericalInnerIsoperimetry) (hOuter : GeneralSphericalOuterIsoperimetry)
    (hX : UnitSeparated X) (hconn : (contactShortGraph X o).Connected)
    (hN7 : 7≤Fintype.card (ContactStarVertex X o))
    (hN11 : Fintype.card (ContactStarVertex X o)≤11)
    (hdense : 3*Fintype.card (ContactStarVertex X o)≤(contactShortGraph X o).edgeFinset.card+
      (if Fintype.card (ContactStarVertex X o)=11 then 10 else 9)) :
    actualContactArea X o≤actualDenseFacePricesTarget (actualDenseFacePricesRow (o:=o) hX) := by
  have HR := actual_dense_graph_row_admission hX hconn hN7 hN11 hdense
  obtain ⟨HB,HA,HZ,HE⟩ := actualDenseFacePrices_actual_bounds (o:=o) hOuter hX hconn hN7 hN11 hdense
  have HP := actualDenseFacePrices_apply_row (actualDenseFacePricesRow (o:=o) hX) HR
    (actualDenseFacePricesA (o:=o) hX) (actualDenseFacePricesZ (o:=o) hX) HB HA HZ HE
  have HS := actualDenseFacePrices_sum (o:=o) hX
    (fun F=>holePhi paperBFaceEpsilon (solidAngle.real (F.val∩actualRFree X o)))
  change (∑i,holePhi paperBFaceEpsilon (actualDenseFacePricesZ (o:=o) hX i))=_ at HS
  have Hbank := actual_contact_area_le_nontriangular_hole_bank hInner hX hconn (by omega)
  rw [←HS] at Hbank
  exact Hbank.trans HP

/-- The exceptional marked configuration is EXPOSED, rather than silently
charged the candidate B. Its refinement needs the separate marked-wheel step. -/
theorem actual_dense_face_physical_price_or_marked
    (hInner : GeneralSphericalInnerIsoperimetry) (hOuter : GeneralSphericalOuterIsoperimetry)
    (hX : UnitSeparated X) (hconn : (contactShortGraph X o).Connected)
    (hN7 : 7≤Fintype.card (ContactStarVertex X o))
    (hN11 : Fintype.card (ContactStarVertex X o)≤11)
    (hdense : 3*Fintype.card (ContactStarVertex X o)≤(contactShortGraph X o).edgeFinset.card+
      (if Fintype.card (ContactStarVertex X o)=11 then 10 else 9)) :
    actualDenseFacePricesRow (o:=o) hX=(7,[6]) ∨
      actualContactArea X o≤(9515939/5000000:ℝ)*(12-(Fintype.card (ContactStarVertex X o):ℝ)) := by
  by_cases hm : actualDenseFacePricesRow (o:=o) hX=(7,[6])
  · exact Or.inl hm
  · right
    have H := actual_dense_face_physical_price (o:=o) hInner hOuter hX hconn hN7 hN11 hdense
    rw [actualDenseFacePricesTarget,if_neg hm] at H
    simpa only [actualDenseFacePricesRow] using H

#print axioms actual_dense_face_physical_price
#print axioms actual_dense_face_physical_price_or_marked
end
end Erdos1084.PaperBCompletion
