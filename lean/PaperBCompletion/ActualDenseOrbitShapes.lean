import PaperBCompletion.ActualDartRegionInjectiveAssembly
import PaperBCompletion.ActualOrbitLengthLowerBound
import Chain3D.PaperBFaceShapeAdmission
import Mathlib.Data.Multiset.Sort

/-! Actual dense-graph defect budgets feed the RECOVERED exhaustive facial
length classification. The list is constructed from ALL nontriangular
original dart orbits and sorted; no supplied facial list/admission premise. -/
namespace Erdos1084.PaperBCompletion
open Erdos1084.Chain3D Erdos1084.Chain3D.PaperB Set Classical
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 600000
variable {X : Finset Pt} {o : Pt}

def actualNontriangularOrbits (hX : UnitSeparated X) : Finset (ActualDartOrbit (o:=o) hX) :=
  Finset.univ.filter (fun f=>actualDartOrbitLength hX f≠3)

def actualNontriangularLengths (hX : UnitSeparated X) : List ℕ :=
  ((actualNontriangularOrbits (o:=o) hX).val.map (actualDartOrbitLength hX)).sort (·≤·)

theorem actualNontriangularLengths_sorted (hX : UnitSeparated X) :
    (actualNontriangularLengths (o:=o) hX).Pairwise (·≤·) :=
  Multiset.pairwise_sort _ _

theorem actualNontriangularLengths_ge_four (hX : UnitSeparated X)
    (hconn : (contactShortGraph X o).Connected) (hfour : 4≤Fintype.card (ContactStarVertex X o)) :
    ∀m∈actualNontriangularLengths (o:=o) hX,4≤m := by
  intro m hm
  have hm' : m∈(actualNontriangularOrbits (o:=o) hX).val.map (actualDartOrbitLength hX) :=
    (Multiset.mem_sort (·≤·)).mp hm
  obtain ⟨f,hf,rfl⟩ := Multiset.mem_map.mp hm'
  have hmin := actualDartOrbitLength_ge_three hX hconn hfour f
  have hne := (Finset.mem_filter.mp hf).2
  omega

theorem actualNontriangularLengths_defect_sum (hX : UnitSeparated X) :
    ((actualNontriangularLengths (o:=o) hX).map (fun m=>m-3)).sum=
      ∑f : ActualDartOrbit (o:=o) hX,(actualDartOrbitLength hX f-3) := by
  have Hsort : ((actualNontriangularLengths (o:=o) hX).map (fun m=>m-3)).sum=
      ∑f∈actualNontriangularOrbits (o:=o) hX,(actualDartOrbitLength hX f-3) := by
    change ((((actualNontriangularLengths (o:=o) hX):Multiset ℕ).map (fun m=>m-3)).sum)=_
    unfold actualNontriangularLengths
    rw [Multiset.sort_eq,Multiset.map_map]
    rfl
  rw [Hsort,actualNontriangularOrbits,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro f _
  by_cases h : actualDartOrbitLength hX f=3 <;> simp [h]

/-- Subtraction-free actual Euler defect account, retaining every original
dart orbit and every edge-side occurrence. -/
theorem actual_orbit_defect_balance (hX : UnitSeparated X)
    [Nontrivial (ContactStarVertex X o)] (hconn : (contactShortGraph X o).Connected)
    (hfour : 4≤Fintype.card (ContactStarVertex X o)) :
    (∑f : ActualDartOrbit (o:=o) hX,(actualDartOrbitLength hX f-3))+
      (contactShortGraph X o).edgeFinset.card+6=3*Fintype.card (ContactStarVertex X o) := by
  let N := Fintype.card (ContactStarVertex X o)
  let E := (contactShortGraph X o).edgeFinset.card
  let B := Fintype.card (ActualDartOrbit (o:=o) hX)
  have HC := actual_connected_euler_cardinalities hX hconn
  have HB : Nat.card (ActualDartOrbit (o:=o) hX)=B := Nat.card_eq_fintype_card
  have HEuler : N+B=E+2 := by dsimp only [N,E,B] at *;omega
  have Hsum : (∑f : ActualDartOrbit (o:=o) hX,actualDartOrbitLength hX f)=2*E :=
    (actualDartOrbitLength_sum hX).trans (contactShortGraph X o).dart_card_eq_twice_card_edges
  have Hp (f : ActualDartOrbit (o:=o) hX) :
      (actualDartOrbitLength hX f-3)+3=actualDartOrbitLength hX f :=
    Nat.sub_add_cancel (actualDartOrbitLength_ge_three hX hconn hfour f)
  have Hcount : (∑f : ActualDartOrbit (o:=o) hX,(actualDartOrbitLength hX f-3))+3*B=2*E := by
    calc
      _=∑f : ActualDartOrbit (o:=o) hX,((actualDartOrbitLength hX f-3)+3) := by
        rw [Finset.sum_add_distrib]
        simp [B,Nat.mul_comm]
      _=∑f : ActualDartOrbit (o:=o) hX,actualDartOrbitLength hX f :=
        Finset.sum_congr rfl (fun f _=>Hp f)
      _=2*E := Hsum
  change (∑f : ActualDartOrbit (o:=o) hX,(actualDartOrbitLength hX f-3))+E+6=3*N
  omega

theorem actual_dense_orbit_lengths_admitted_three (hX : UnitSeparated X)
    [Nontrivial (ContactStarVertex X o)] (hconn : (contactShortGraph X o).Connected)
    (hfour : 4≤Fintype.card (ContactStarVertex X o))
    (hdense : 3*Fintype.card (ContactStarVertex X o)≤(contactShortGraph X o).edgeFinset.card+9) :
    actualNontriangularLengths (o:=o) hX∈
      ([[],[4],[4,4],[5],[4,4,4],[4,5],[6]]:List (List ℕ)) := by
  apply facial_lengths_admitted_3 _ (actualNontriangularLengths_sorted hX)
    (actualNontriangularLengths_ge_four hX hconn hfour)
  rw [actualNontriangularLengths_defect_sum]
  have H := actual_orbit_defect_balance hX hconn hfour
  omega

theorem actual_dense_orbit_lengths_admitted_four (hX : UnitSeparated X)
    [Nontrivial (ContactStarVertex X o)] (hconn : (contactShortGraph X o).Connected)
    (hfour : 4≤Fintype.card (ContactStarVertex X o))
    (hdense : 3*Fintype.card (ContactStarVertex X o)≤(contactShortGraph X o).edgeFinset.card+10) :
    actualNontriangularLengths (o:=o) hX∈
      ([[],[4],[4,4],[5],[4,4,4],[4,5],[6],[4,4,4,4],[4,4,5],[4,6],[5,5],[7]]:List (List ℕ)) := by
  apply facial_lengths_admitted_4 _ (actualNontriangularLengths_sorted hX)
    (actualNontriangularLengths_ge_four hX hconn hfour)
  rw [actualNontriangularLengths_defect_sum]
  have H := actual_orbit_defect_balance hX hconn hfour
  omega

#print axioms actualNontriangularLengths_defect_sum
#print axioms actual_orbit_defect_balance
#print axioms actual_dense_orbit_lengths_admitted_three
#print axioms actual_dense_orbit_lengths_admitted_four
end
end Erdos1084.PaperBCompletion
