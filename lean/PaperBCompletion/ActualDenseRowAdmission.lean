import PaperBCompletion.ActualDenseOrbitShapes
import PaperBCompletion.ActualConnectedEdgeDeficit
import PaperBCompletion.ActualDenseBudgetNumerics

/-! Actual dense original graphs select one of the SAME35 recovered PR
degree/shape rows. The actual sorted list and its defect are derived;
the empty all-triangle case is excluded by the proved deficit-seven bound. -/
namespace Erdos1084.PaperBCompletion
open Set Erdos1084.Chain3D Erdos1084.Chain3D.PaperB Classical
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 600000
variable {X : Finset Pt} {o : Pt}

private theorem actualDense_rows_three (n : ℕ) (ms : List ℕ)
    (hn7 : 7≤n) (hn10 : n≤10)
    (hs : ms∈([[],[4],[4,4],[5],[4,4,4],[4,5],[6]]:List (List ℕ)))
    (hne : ms≠[]) : (n,ms)∈actualDenseNumericRows := by
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hs
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (hne rfl).elim
  all_goals interval_cases n <;> norm_num [actualDenseNumericRows]

private theorem actualDense_rows_four (ms : List ℕ)
    (hs : ms∈([[],[4],[4,4],[5],[4,4,4],[4,5],[6],[4,4,4,4],[4,4,5],[4,6],[5,5],[7]]:
      List (List ℕ))) (hne : ms≠[]) : (11,ms)∈actualDenseNumericRows := by
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hs
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (hne rfl).elim
  all_goals norm_num [actualDenseNumericRows]

theorem actual_dense_nontriangular_list_nonempty (hX : UnitSeparated X)
    (hconn : (contactShortGraph X o).Connected)
    (hfour : 4≤Fintype.card (ContactStarVertex X o))
    (hN11 : Fintype.card (ContactStarVertex X o)≤11) :
    actualNontriangularLengths (o:=o) hX≠[] := by
  letI : Nontrivial (ContactStarVertex X o) := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  intro hnil
  have HD := actual_orbit_defect_balance hX hconn hfour
  have HS := actualNontriangularLengths_defect_sum (o:=o) hX
  rw [hnil,List.map_nil,List.sum_nil] at HS
  have HE := actual_connected_edge_deficit_seven hX hconn hfour hN11
  omega

theorem actual_dense_graph_row_admission (hX : UnitSeparated X)
    (hconn : (contactShortGraph X o).Connected)
    (hN7 : 7≤Fintype.card (ContactStarVertex X o))
    (hN11 : Fintype.card (ContactStarVertex X o)≤11)
    (hdense : 3*Fintype.card (ContactStarVertex X o)≤(contactShortGraph X o).edgeFinset.card+
      (if Fintype.card (ContactStarVertex X o)=11 then 10 else 9)) :
    (Fintype.card (ContactStarVertex X o),actualNontriangularLengths (o:=o) hX)∈actualDenseNumericRows := by
  letI : Nontrivial (ContactStarVertex X o) := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have Hne := actual_dense_nontriangular_list_nonempty hX hconn (by omega) hN11
  by_cases h11 : Fintype.card (ContactStarVertex X o)=11
  · have HD : 3*Fintype.card (ContactStarVertex X o)≤(contactShortGraph X o).edgeFinset.card+10 := by
      simpa only [if_pos h11] using hdense
    have HS := actual_dense_orbit_lengths_admitted_four hX hconn (by omega) HD
    have H := actualDense_rows_four _ HS Hne
    simpa only [h11] using H
  · have HD : 3*Fintype.card (ContactStarVertex X o)≤(contactShortGraph X o).edgeFinset.card+9 := by
      simpa only [if_neg h11] using hdense
    exact actualDense_rows_three _ _ hN7 (by omega)
      (actual_dense_orbit_lengths_admitted_three hX hconn (by omega) HD) Hne

#print axioms actual_dense_nontriangular_list_nonempty
#print axioms actual_dense_graph_row_admission
end
end Erdos1084.PaperBCompletion
