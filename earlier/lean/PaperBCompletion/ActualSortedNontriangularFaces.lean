import PaperBCompletion.ActualDenseOrbitShapes
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.List.NodupEquivFin

/-! A literal LABELLED enumeration matching the existing sorted actual
nontriangular lengths. Labels are never deduplicated by their length.
The sort comparator uses only actual length, with arbitrary tie order.
There is no favourable region assignment, area, or price input. -/
namespace Erdos1084.PaperBCompletion
open Set Erdos1084.Chain3D Erdos1084.Chain3D.PaperB Classical
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
variable {X : Finset Pt} {o : Pt}

def actualSortedNontriangularLabels (hX : UnitSeparated X) : List (ActualDartOrbit (o:=o) hX) :=
  (actualNontriangularOrbits (o:=o) hX).toList.mergeSort
    (fun f g=>decide (actualDartOrbitLength hX f≤actualDartOrbitLength hX g))

theorem actualSortedNontriangularLabels_mem (hX : UnitSeparated X) (f : ActualDartOrbit (o:=o) hX) :
    f∈actualSortedNontriangularLabels hX ↔ f∈actualNontriangularOrbits hX := by
  simp only [actualSortedNontriangularLabels,List.mem_mergeSort,Finset.mem_toList]

theorem actualSortedNontriangularLabels_nodup (hX : UnitSeparated X) :
    (actualSortedNontriangularLabels (o:=o) hX).Nodup := by
  exact (List.mergeSort_perm _ _).nodup_iff.mpr (Finset.nodup_toList _)

theorem actualSortedNontriangularLabels_map_length (hX : UnitSeparated X) :
    (actualSortedNontriangularLabels (o:=o) hX).map (actualDartOrbitLength hX)=
      actualNontriangularLengths (o:=o) hX := by
  let S := actualNontriangularOrbits (o:=o) hX
  let L := actualDartOrbitLength (o:=o) hX
  have HM : ((S.toList.map L):Multiset ℕ)=S.val.map L := by
    rw [←Multiset.map_coe,Finset.coe_toList]
  change (S.toList.mergeSort (fun f g=>decide (L f≤L g))).map L=_
  calc
    _=(S.toList.map L).mergeSort (fun m n=>decide (m≤n)) :=
      List.map_mergeSort (fun _ _ _ _=>rfl)
    _=actualNontriangularLengths (o:=o) hX := by
      change (((S.toList.map L):Multiset ℕ).sort (·≤·))=(S.val.map L).sort (·≤·)
      exact congrArg (fun s : Multiset ℕ=>s.sort (·≤·)) HM

theorem actualSortedNontriangularLabels_length (hX : UnitSeparated X) :
    (actualSortedNontriangularLabels (o:=o) hX).length=(actualNontriangularLengths (o:=o) hX).length := by
  have H := congrArg List.length (actualSortedNontriangularLabels_map_length (o:=o) hX)
  simpa only [List.length_map] using H

def actualSortedNontriangularIndexEquiv (hX : UnitSeparated X) :
    Fin (actualNontriangularLengths (o:=o) hX).length ≃
      Fin (actualSortedNontriangularLabels (o:=o) hX).length where
  toFun i := ⟨i.val,by rw [actualSortedNontriangularLabels_length (o:=o) hX];exact i.isLt⟩
  invFun i := ⟨i.val,by rw [←actualSortedNontriangularLabels_length (o:=o) hX];exact i.isLt⟩
  left_inv i := Fin.ext rfl
  right_inv i := Fin.ext rfl

def actualSortedNontriangularLabelEquiv (hX : UnitSeparated X) :
    Fin (actualSortedNontriangularLabels (o:=o) hX).length ≃
      ↥(actualNontriangularOrbits (o:=o) hX) :=
  (List.Nodup.getEquiv (actualSortedNontriangularLabels hX)
    (actualSortedNontriangularLabels_nodup (o:=o) hX)).trans {
      toFun := fun f=>⟨f.val,(actualSortedNontriangularLabels_mem hX f.val).mp f.property⟩
      invFun := fun f=>⟨f.val,(actualSortedNontriangularLabels_mem hX f.val).mpr f.property⟩
      left_inv := fun f=>Subtype.ext rfl
      right_inv := fun f=>Subtype.ext rfl }

def actualSortedNontriangularFacesEquiv (hX : UnitSeparated X) :
    Fin (actualNontriangularLengths (o:=o) hX).length ≃
      ↥(actualNontriangularOrbits (o:=o) hX) :=
  (actualSortedNontriangularIndexEquiv (o:=o) hX).trans
    (actualSortedNontriangularLabelEquiv (o:=o) hX)

theorem actualSortedNontriangularFaces_length (hX : UnitSeparated X)
    (i : Fin (actualNontriangularLengths (o:=o) hX).length) :
    actualDartOrbitLength hX ((actualSortedNontriangularFacesEquiv hX i).val)=
      (actualNontriangularLengths (o:=o) hX).get i := by
  let j := actualSortedNontriangularIndexEquiv (o:=o) hX i
  have H := congrArg (fun l : List ℕ=>l[i.val]?)
    (actualSortedNontriangularLabels_map_length (o:=o) hX)
  have Hj : i.val < (actualSortedNontriangularLabels (o:=o) hX).length := j.isLt
  rw [List.getElem?_map,
    List.getElem?_eq_getElem (l:=actualSortedNontriangularLabels (o:=o) hX) Hj,
    List.getElem?_eq_getElem (l:=actualNontriangularLengths (o:=o) hX) i.isLt] at H
  have Hvalue : actualDartOrbitLength hX ((actualSortedNontriangularLabels (o:=o) hX).get j)=
      (actualNontriangularLengths (o:=o) hX).get i := by
    exact Option.some.inj (by simp only [Option.map_some] at H; exact H)
  exact Hvalue

theorem actualSortedNontriangularFaces_sum (hX : UnitSeparated X)
    (f : ActualDartOrbit (o:=o) hX→ℝ) :
    (∑i : Fin (actualNontriangularLengths (o:=o) hX).length,
      f (actualSortedNontriangularFacesEquiv hX i).val)=
      ∑g∈actualNontriangularOrbits (o:=o) hX,f g := by
  have H := (actualSortedNontriangularFacesEquiv (o:=o) hX).sum_comp
    (fun g : ↥(actualNontriangularOrbits (o:=o) hX)=>f g.val)
  rw [Finset.sum_coe_sort] at H
  exact H

#print axioms actualSortedNontriangularLabels_map_length
#print axioms actualSortedNontriangularFacesEquiv
#print axioms actualSortedNontriangularFaces_length
#print axioms actualSortedNontriangularFaces_sum
end
end Erdos1084.PaperBCompletion
