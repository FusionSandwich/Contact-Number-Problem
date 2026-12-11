import PaperBUniform.SevenPairCensus

/-! Unordered pairs of one enumerated contact star can be charged through
both orientations. The map is injective on increasing index pairs and
takes disjoint index sets to disjoint original endpoint sets. -/
namespace Erdos1084.PaperBUniform
open Classical Finset BigOperators Chain3D Chain3D.PaperB PaperBCompletion
open scoped RealInnerProductSpace
noncomputable section

abbrev StarIndexPair (X : Finset Pt) (o : Pt) :=
  ActualRCapIndex X o × ActualRCapIndex X o

def starEndpointPair {X : Finset Pt} {o : Pt} (p : StarIndexPair X o) : Pt × Pt :=
  ((actualRCapEnumeration X o p.1).val,(actualRCapEnumeration X o p.2).val)

theorem starEndpointPair_injective (X : Finset Pt) (o : Pt) :
    Function.Injective (starEndpointPair (X:=X) (o:=o)) := by
  intro p q h
  exact Prod.ext ((actualRCapEnumeration X o).injective (Subtype.ext (congrArg Prod.fst h)))
    ((actualRCapEnumeration X o).injective (Subtype.ext (congrArg Prod.snd h)))

def starOrientedEndpoints {X : Finset Pt} {o : Pt} (p : StarIndexPair X o × Bool) : Pt × Pt :=
  if p.2 then starEndpointPair p.1 else (starEndpointPair p.1).swap

def starOrientedSet {X : Finset Pt} {o : Pt} (S : Finset (StarIndexPair X o)) : Finset (Pt × Pt) :=
  (S ×ˢ (Finset.univ : Finset Bool)).image starOrientedEndpoints

private theorem star_upper_swap_ne {X : Finset Pt} {o : Pt} {p q : StarIndexPair X o}
    (hp : p.1<p.2) (hq : q.1<q.2) : starEndpointPair p ≠ (starEndpointPair q).swap := by
  intro h
  have he : p=q.swap := starEndpointPair_injective X o h
  rw [he] at hp
  exact (not_lt_of_ge hq.le) hp

theorem starOrientedEndpoints_injOn {X : Finset Pt} {o : Pt} :
    Set.InjOn (starOrientedEndpoints (X:=X) (o:=o))
      {p | p.1.1 < p.1.2} := by
  rintro ⟨p,b⟩ hp ⟨q,c⟩ hq he
  cases b <;> cases c
  · have h := starEndpointPair_injective X o (congrArg Prod.swap he)
    exact Prod.ext h rfl
  · exact False.elim (star_upper_swap_ne hq hp he.symm)
  · exact False.elim (star_upper_swap_ne hp hq he)
  · exact Prod.ext (starEndpointPair_injective X o he) rfl

theorem starOrientedSet_card {X : Finset Pt} {o : Pt} (S : Finset (StarIndexPair X o))
    (hS : ∀ p ∈ S, p.1<p.2) : (starOrientedSet S).card = S.card*2 := by
  unfold starOrientedSet
  rw [Finset.card_image_of_injOn,Finset.card_product]
  · simp
  · exact starOrientedEndpoints_injOn.mono (fun _ h => hS _ (Finset.mem_product.mp h).1)

theorem starOrientedSet_disjoint {X : Finset Pt} {o : Pt} (S T : Finset (StarIndexPair X o))
    (hS : ∀ p ∈ S,p.1<p.2) (hT : ∀ p ∈ T,p.1<p.2) (hd : Disjoint S T) :
    Disjoint (starOrientedSet S) (starOrientedSet T) := by
  apply Finset.disjoint_left.mpr
  intro p hp hq
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨b,hb,he⟩ := Finset.mem_image.mp hq
  have hab := starOrientedEndpoints_injOn (hT b.1 (Finset.mem_product.mp hb).1)
    (hS a.1 (Finset.mem_product.mp ha).1) he
  subst b
  exact Finset.disjoint_left.mp hd (Finset.mem_product.mp ha).1 (Finset.mem_product.mp hb).1

theorem star_eligible_upper {X : Finset Pt} {o : Pt} {p : StarIndexPair X o}
    (h : p∈starEligibleNonshortPairs X o) : p.1<p.2 :=
  (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1).2

theorem star_eligible_dots {X : Finset Pt} {o : Pt} {p : StarIndexPair X o}
    (h : p∈starEligibleNonshortPairs X o) : 23/72 ≤ starPairDot p ∧ starPairDot p ≤ 1/3 :=
  ⟨(Finset.mem_filter.mp h).2,(Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2⟩

theorem star_eligible_oriented_credit {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (ho : o∈X) (p : Pt × Pt) (hp : p∈starOrientedSet (starEligibleNonshortPairs X o)) :
    p∈eligibleEndpointPairs X ∧
      ((158731 / 100000 : ℝ)^2*(2*Real.pi*(1-physicalDiskCos (7/6))))/4 ≤
        commonContactCredit X o p.1 p.2 := by
  obtain ⟨⟨q,b⟩,hq,rfl⟩ := Finset.mem_image.mp hp
  have H := star_eligible_dots (Finset.mem_product.mp hq).1
  have hcredit (u v : ContactStarVertex X o)
      (hl : (23/72:ℝ) ≤ ⟪contactStarRay u,contactStarRay v⟫)
      (hh : ⟪contactStarRay u,contactStarRay v⟫ ≤ 1/3) :
      (u.val,v.val) ∈ eligibleEndpointPairs X ∧
      ((158731 / 100000 : ℝ)^2*(2*Real.pi*(1-physicalDiskCos (7/6))))/4 ≤
        commonContactCredit X o u.val v.val := by
    obtain ⟨hm,hcredit⟩ := eligible_nonshort_pair_credit X hX o u.val v.val ho (contactStarVertex_mem v)
      (contactStarVertex_dist u) (contactStarVertex_dist v) hl hh
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨contactStarVertex_mem u,contactStarVertex_mem v⟩,hm⟩,hcredit⟩
  cases b
  · exact hcredit (actualRCapEnumeration X o q.2) (actualRCapEnumeration X o q.1)
      (by rw [real_inner_comm]; exact H.1) (by rw [real_inner_comm]; exact H.2)
  · exact hcredit (actualRCapEnumeration X o q.1) (actualRCapEnumeration X o q.2) H.1 H.2

#print axioms starOrientedSet_card
#print axioms starOrientedSet_disjoint
#print axioms star_eligible_oriented_credit
end
end Erdos1084.PaperBUniform
