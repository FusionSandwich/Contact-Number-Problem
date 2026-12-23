import PaperBCompletion.ActualDenseOrbitShapes

/-! Actual triangular/nontriangular occurrence counts. The bad-vertex set
is an IMAGE of the full original nontriangular dart set, so repeated visits
only strengthen its cardinal upper bound. No supplied facial list or vertex
incidence count is used. -/
namespace Erdos1084.PaperBCompletion
open Set Erdos1084.Chain3D Erdos1084.Chain3D.PaperB Classical
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
variable {X : Finset Pt} {o : Pt}

def actualDenseTriangleOrbits (hX : UnitSeparated X) : Finset (ActualDartOrbit (o:=o) hX) :=
  Finset.univ.filter (fun f=>actualDartOrbitLength hX f=3)

def actualDenseTriangleNontriangularDarts (hX : UnitSeparated X) : Finset (ActualStarDart X o) :=
  Finset.univ.filter (fun d=>actualDartOrbitLength hX (actualDartOrbitClass hX d)≠3)

def actualDenseTriangleBadVertices (hX : UnitSeparated X) : Finset (ContactStarVertex X o) :=
  (actualDenseTriangleNontriangularDarts (o:=o) hX).image (fun d=>d.snd)

def actualDenseTriangleGoodVertices (hX : UnitSeparated X) : Finset (ContactStarVertex X o) :=
  Finset.univ\actualDenseTriangleBadVertices (o:=o) hX

theorem actualDenseTriangle_good_iff (hX : UnitSeparated X) (u : ContactStarVertex X o) :
    u∈actualDenseTriangleGoodVertices hX ↔ ∀d : ActualStarDart X o,d.snd=u →
      actualDartOrbitLength hX (actualDartOrbitClass hX d)=3 := by
  simp only [actualDenseTriangleGoodVertices,Finset.mem_sdiff,Finset.mem_univ,true_and,
    actualDenseTriangleBadVertices,Finset.mem_image,actualDenseTriangleNontriangularDarts,
    Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · intro H d hd
    by_contra hn
    exact H ⟨d,hn,hd⟩
  · intro H ⟨d,hn,hd⟩
    exact hn (H d hd)

def actualDenseTriangleNontriangularDartSigmaEquiv (hX : UnitSeparated X) :
    (Σf : ↥(actualNontriangularOrbits (o:=o) hX),ActualOrbitDart hX f.val) ≃
      ↥(actualDenseTriangleNontriangularDarts (o:=o) hX) where
  toFun z := ⟨z.2.val,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
    have H := (Finset.mem_filter.mp z.1.property).2
    rw [z.2.property]
    exact H⟩⟩
  invFun d := ⟨⟨actualDartOrbitClass hX d.val,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp d.property).2⟩⟩,⟨d.val,rfl⟩⟩
  left_inv z := by
    rcases z with ⟨⟨f,hf⟩,⟨d,hd⟩⟩
    cases hd
    rfl
  right_inv d := Subtype.ext rfl

theorem actualDenseTriangle_nontriangular_darts_card (hX : UnitSeparated X) :
    (actualDenseTriangleNontriangularDarts (o:=o) hX).card=
      ∑f∈actualNontriangularOrbits (o:=o) hX,actualDartOrbitLength hX f := by
  have H := Fintype.card_congr (actualDenseTriangleNontriangularDartSigmaEquiv (o:=o) hX)
  rw [Fintype.card_sigma,Fintype.card_coe] at H
  change (∑f : ↥(actualNontriangularOrbits (o:=o) hX),actualDartOrbitLength hX f.val)=
    (actualDenseTriangleNontriangularDarts (o:=o) hX).card at H
  rw [Finset.sum_coe_sort] at H
  exact H.symm

theorem actualDenseTriangle_bad_card_le_occurrences (hX : UnitSeparated X) :
    (actualDenseTriangleBadVertices (o:=o) hX).card≤
      ∑f∈actualNontriangularOrbits (o:=o) hX,actualDartOrbitLength hX f := by
  have H : (actualDenseTriangleBadVertices (o:=o) hX).card≤
      (actualDenseTriangleNontriangularDarts (o:=o) hX).card := Finset.card_image_le
  rw [actualDenseTriangle_nontriangular_darts_card hX] at H
  exact H

theorem actualDenseTriangle_good_bad_card (hX : UnitSeparated X) :
    (actualDenseTriangleGoodVertices (o:=o) hX).card+(actualDenseTriangleBadVertices (o:=o) hX).card=
      Fintype.card (ContactStarVertex X o) := by
  simpa only [actualDenseTriangleGoodVertices,Finset.card_univ] using
    Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (actualDenseTriangleBadVertices (o:=o) hX))

theorem actualDenseTriangle_good_card_lower (hX : UnitSeparated X) :
    max 0 (Fintype.card (ContactStarVertex X o)-
      ∑f∈actualNontriangularOrbits (o:=o) hX,actualDartOrbitLength hX f)≤
      (actualDenseTriangleGoodVertices (o:=o) hX).card := by
  have HV := actualDenseTriangle_good_bad_card (o:=o) hX
  have HB := actualDenseTriangle_bad_card_le_occurrences (o:=o) hX
  rw [max_eq_right (Nat.zero_le _)]
  omega

theorem actualDenseTriangle_good_card_lower_real (hX : UnitSeparated X) :
    max 0 ((Fintype.card (ContactStarVertex X o):ℝ)-
      ((∑f∈actualNontriangularOrbits (o:=o) hX,actualDartOrbitLength hX f):ℝ))≤
      ((actualDenseTriangleGoodVertices (o:=o) hX).card:ℝ) := by
  have HV := actualDenseTriangle_good_bad_card (o:=o) hX
  have HB := actualDenseTriangle_bad_card_le_occurrences (o:=o) hX
  have H : (Fintype.card (ContactStarVertex X o):ℝ)≤
      ((actualDenseTriangleGoodVertices (o:=o) hX).card:ℝ)+
      ((∑f∈actualNontriangularOrbits (o:=o) hX,actualDartOrbitLength hX f):ℝ) := by
    exact_mod_cast (show Fintype.card (ContactStarVertex X o)≤
      (actualDenseTriangleGoodVertices (o:=o) hX).card+
        ∑f∈actualNontriangularOrbits (o:=o) hX,actualDartOrbitLength hX f by omega)
  exact max_le (Nat.cast_nonneg _) (by linarith only [H])

theorem actualDenseTriangle_orbit_card_partition (hX : UnitSeparated X) :
    (actualDenseTriangleOrbits (o:=o) hX).card+(actualNontriangularOrbits (o:=o) hX).card=
      Fintype.card (ActualDartOrbit (o:=o) hX) := by
  have HS : actualDenseTriangleOrbits (o:=o) hX=Finset.univ\actualNontriangularOrbits (o:=o) hX := by
    ext f
    simp only [actualDenseTriangleOrbits,actualNontriangularOrbits,Finset.mem_filter,
      Finset.mem_sdiff,Finset.mem_univ,true_and,not_not]
  rw [HS]
  simpa only [Finset.card_univ] using Finset.card_sdiff_add_card_eq_card
    (Finset.subset_univ (actualNontriangularOrbits (o:=o) hX))

theorem actualDenseTriangle_count_identity (hX : UnitSeparated X)
    (hconn : (contactShortGraph X o).Connected) (hfour : 4≤Fintype.card (ContactStarVertex X o)) :
    (actualDenseTriangleOrbits (o:=o) hX).card+
      (∑f∈actualNontriangularOrbits (o:=o) hX,(actualDartOrbitLength hX f-2))+4=
        2*Fintype.card (ContactStarVertex X o) := by
  letI : Nontrivial (ContactStarVertex X o) := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have HE := actual_connected_euler_cardinalities hX hconn
  have Hcard : Nat.card (ActualDartOrbit (o:=o) hX)=Fintype.card (ActualDartOrbit (o:=o) hX) :=
    Nat.card_eq_fintype_card
  have HEuler : Fintype.card (ContactStarVertex X o)+Fintype.card (ActualDartOrbit (o:=o) hX)=
      (contactShortGraph X o).edgeFinset.card+2 := by
    have H := HE.1
    rw [←HE.2.1,Hcard] at H
    exact H
  have Hdef := actual_orbit_defect_balance hX hconn hfour
  have HT := actualDenseTriangle_orbit_card_partition (o:=o) hX
  have Hfilter : (∑f∈actualNontriangularOrbits (o:=o) hX,(actualDartOrbitLength hX f-3))=
      ∑f : ActualDartOrbit (o:=o) hX,(actualDartOrbitLength hX f-3) := by
    rw [actualNontriangularOrbits,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro f _
    by_cases h : actualDartOrbitLength hX f=3 <;> simp [h]
  have Hshift : (∑f∈actualNontriangularOrbits (o:=o) hX,(actualDartOrbitLength hX f-2))=
      (∑f∈actualNontriangularOrbits (o:=o) hX,(actualDartOrbitLength hX f-3))+
        (actualNontriangularOrbits (o:=o) hX).card := by
    calc
      _=∑f∈actualNontriangularOrbits (o:=o) hX,((actualDartOrbitLength hX f-3)+1) :=
        Finset.sum_congr rfl (fun f _=>by have H:=actualDartOrbitLength_ge_three hX hconn hfour f;omega)
      _=_ := by rw [Finset.sum_add_distrib];simp
  rw [Hfilter] at Hshift
  omega

theorem actualDenseTriangle_sorted_list_sum (hX : UnitSeparated X) (g : ℕ→ℕ) :
    ((actualNontriangularLengths (o:=o) hX).map g).sum=
      ∑f∈actualNontriangularOrbits (o:=o) hX,g (actualDartOrbitLength hX f) := by
  change ((((actualNontriangularLengths (o:=o) hX):Multiset ℕ).map g).sum)=_
  unfold actualNontriangularLengths
  rw [Multiset.sort_eq,Multiset.map_map]
  rfl

theorem actualDenseTriangle_count_identity_list (hX : UnitSeparated X)
    (hconn : (contactShortGraph X o).Connected) (hfour : 4≤Fintype.card (ContactStarVertex X o)) :
    (actualDenseTriangleOrbits (o:=o) hX).card+
      ((actualNontriangularLengths (o:=o) hX).map (fun m=>m-2)).sum+4=
        2*Fintype.card (ContactStarVertex X o) := by
  rw [actualDenseTriangle_sorted_list_sum]
  exact actualDenseTriangle_count_identity hX hconn hfour

theorem actualDenseTriangle_good_card_lower_list (hX : UnitSeparated X) :
    max 0 (Fintype.card (ContactStarVertex X o)-(actualNontriangularLengths (o:=o) hX).sum)≤
      (actualDenseTriangleGoodVertices (o:=o) hX).card := by
  have H : (actualNontriangularLengths (o:=o) hX).sum=
      ∑f∈actualNontriangularOrbits (o:=o) hX,actualDartOrbitLength hX f := by
    simpa only [List.map_id'] using actualDenseTriangle_sorted_list_sum (o:=o) hX (fun m=>m)
  rw [H]
  exact actualDenseTriangle_good_card_lower (o:=o) hX

#print axioms actualDenseTriangle_nontriangular_darts_card
#print axioms actualDenseTriangle_bad_card_le_occurrences
#print axioms actualDenseTriangle_good_card_lower
#print axioms actualDenseTriangle_good_card_lower_real
#print axioms actualDenseTriangle_count_identity
#print axioms actualDenseTriangle_sorted_list_sum
#print axioms actualDenseTriangle_count_identity_list
#print axioms actualDenseTriangle_good_card_lower_list
end
end Erdos1084.PaperBCompletion
