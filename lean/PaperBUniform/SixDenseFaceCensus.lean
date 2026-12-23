import PaperBCompletion.ActualDenseRowAdmission
import PaperBCompletion.ActualDisconnectedShortGraphBounds

/-! The older orbit-defect argument applies to all ordinary six-contact
stars once they have nine short edges. Its actual, unrelabelled face list
provides the entry point for the final degree-six geometric exclusions. -/
namespace Erdos1084.PaperBUniform

open Classical Chain3D Chain3D.PaperB PaperBCompletion
noncomputable section

theorem actual_six_dense_face_census (X : Finset Pt) (hX : UnitSeparated X) (o : Pt)
    (hd : contactDeg X o = 6) (he : 9 ≤ (contactShortGraph X o).edgeFinset.card) :
    let e := (contactShortGraph X o).edgeFinset.card
    let f := actualNontriangularLengths (o:=o) hX
    (e = 11 ∧ f = [4]) ∨
      (e = 10 ∧ (f = [4,4] ∨ f = [5])) ∨
      (e = 9 ∧ (f = [4,4,4] ∨ f = [4,5] ∨ f = [6])) := by
  let e := (contactShortGraph X o).edgeFinset.card
  let f := actualNontriangularLengths (o:=o) hX
  change (e = 11 ∧ f = [4]) ∨
    (e = 10 ∧ (f = [4,4] ∨ f = [5])) ∨
    (e = 9 ∧ (f = [4,4,4] ∨ f = [4,5] ∨ f = [6]))
  have hcard : Fintype.card (ContactStarVertex X o) = 6 := (contactStarVertex_card X o).trans hd
  letI : Nontrivial (ContactStarVertex X o) := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hconn := actual_dense_short_graph_connected hX (o:=o) (by omega) (by omega) (by omega)
  have h4 : 4 ≤ Fintype.card (ContactStarVertex X o) := by omega
  have hs := actual_dense_orbit_lengths_admitted_three hX hconn h4 (by omega)
  have hne := actual_dense_nontriangular_list_nonempty hX hconn h4 (by omega)
  have hbudget := actual_orbit_defect_balance hX hconn h4
  rw [← actualNontriangularLengths_defect_sum, hcard] at hbudget
  change (f.map (fun m => m-3)).sum + e + 6 = 18 at hbudget
  change f ≠ [] at hne
  change f ∈ ([[],[4],[4,4],[5],[4,4,4],[4,5],[6]] : List (List ℕ)) at hs
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with h | h | h | h | h | h | h
  · exact (hne h).elim
  · left
    rw [h] at hbudget
    change 1 + e + 6 = 18 at hbudget
    exact ⟨by omega, h⟩
  · right; left
    rw [h] at hbudget
    change 2 + e + 6 = 18 at hbudget
    exact ⟨by omega, Or.inl h⟩
  · right; left
    rw [h] at hbudget
    change 2 + e + 6 = 18 at hbudget
    exact ⟨by omega, Or.inr h⟩
  · right; right
    rw [h] at hbudget
    change 3 + e + 6 = 18 at hbudget
    exact ⟨by omega, Or.inl h⟩
  · right; right
    rw [h] at hbudget
    change 3 + e + 6 = 18 at hbudget
    exact ⟨by omega, Or.inr (Or.inl h)⟩
  · right; right
    rw [h] at hbudget
    change 3 + e + 6 = 18 at hbudget
    exact ⟨by omega, Or.inr (Or.inr h)⟩

#print axioms actual_six_dense_face_census
end
end Erdos1084.PaperBUniform
