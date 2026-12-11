import PaperBCompletion.ActualDenseRowAdmission
import PaperBCompletion.ActualDenseTriangleBudget

/-! Natural actual graph inputs discharge the SHARED budget of the
recovered PR facial rows. No triangle count, good-vertex count, facial
shape or area budget is supplied as an admission premise. -/
namespace Erdos1084.PaperBCompletion
open Set MeasureTheory Erdos1084.Chain3D Erdos1084.Chain3D.PaperB Classical
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 4000000
variable {X : Finset Pt} {o : Pt}

private theorem dense_budget_count_subtract (t d n : ℕ)
    (h : t+d+4=2*n) : t=2*n-4-d := by omega

private theorem dense_budget_transport (n t : ℕ) (ls : List ℕ) (A : ℝ)
    (hrow : (n,ls)∈actualDenseNumericRows)
    (hcount : t=2*n-4-(ls.map (fun m=>m-2)).sum)
    (hbound : A≤4*Real.pi-(t:ℝ)*triangleBaseArea-
      ((n-ls.sum:ℕ):ℝ)*cornerPayment wheelLossEta) :
    A≤actualDenseRationalBudget (n,ls) := by
  rw [hcount] at hbound
  exact hbound.trans (actualDenseRationalBudget_encloses (n,ls) hrow)

theorem actualDenseTriangle_shared_rational_budget (hX : UnitSeparated X)
    (hconn : (contactShortGraph X o).Connected)
    (hN7 : 7≤Fintype.card (ContactStarVertex X o))
    (hN11 : Fintype.card (ContactStarVertex X o)≤11)
    (hdense : 3*Fintype.card (ContactStarVertex X o)≤(contactShortGraph X o).edgeFinset.card+
      (if Fintype.card (ContactStarVertex X o)=11 then 10 else 9)) :
    (∑f∈actualNontriangularOrbits (o:=o) hX,solidAngle.real (actualDartOrbitRegion hX f).val)≤
      actualDenseRationalBudget
        (Fintype.card (ContactStarVertex X o),actualNontriangularLengths (o:=o) hX) := by
  have hfour : 4≤Fintype.card (ContactStarVertex X o) :=
    Nat.le_trans (by decide : 4≤7) hN7
  have HR := actual_dense_graph_row_admission hX hconn hN7 hN11 hdense
  have HB := actualDenseTriangle_shared_budget_list_lower_good hX hconn hfour
  have HT := actualDenseTriangle_count_identity_list hX hconn hfour
  have HTeq : (actualDenseTriangleOrbits (o:=o) hX).card=
      2*Fintype.card (ContactStarVertex X o)-4-
        ((actualNontriangularLengths (o:=o) hX).map (fun m=>m-2)).sum :=
    dense_budget_count_subtract _ _ _ HT
  apply dense_budget_transport (Fintype.card (ContactStarVertex X o))
    (actualDenseTriangleOrbits (o:=o) hX).card
    (actualNontriangularLengths (o:=o) hX)
    (∑f∈actualNontriangularOrbits (o:=o) hX,solidAngle.real (actualDartOrbitRegion hX f).val)
  · exact HR
  · exact HTeq
  · simpa only [max_eq_right (Nat.zero_le _)] using HB

#print axioms actualDenseTriangle_shared_rational_budget
end
end Erdos1084.PaperBCompletion
