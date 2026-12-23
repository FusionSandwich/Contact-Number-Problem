import Mathlib.Topology.Connected.Basic
import Mathlib.Logic.Relation

/-! Finite closed-cover nerve connectivity. This general topological lemma
will be instantiated with ACTUAL derived mesh neighbourhood data. -/
namespace Erdos1084.PaperBCompletion
open Set Classical

theorem finiteVertexLink_closed_cover_connected {Y I : Type*}
    [TopologicalSpace Y] [Fintype I] (K : Set Y) (F : I→Set Y) (R : I→I→Prop)
    (hK : IsPreconnected K) (hclosed : ∀i,IsClosed (F i))
    (hcover : K⊆⋃i,F i) (hmeet : ∀i,(K∩F i).Nonempty)
    (hoverlap : ∀i j p,p∈K → p∈F i → p∈F j → R i j) :
    ∀i j,Relation.EqvGen R i j := by
  classical
  intro i0 j0
  by_contra hn
  let A : Finset I := Finset.univ.filter (fun i=>Relation.EqvGen R i0 i)
  let B : Finset I := Finset.univ.filter (fun i=>¬Relation.EqvGen R i0 i)
  let U : Set Y := ⋃i∈A,F i
  let V : Set Y := ⋃i∈B,F i
  have hU : IsClosed U := isClosed_biUnion_finset (fun i _=>hclosed i)
  have hV : IsClosed V := isClosed_biUnion_finset (fun i _=>hclosed i)
  have hcov : K⊆U∪V := by
    intro p hp
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (hcover hp)
    by_cases h : Relation.EqvGen R i0 i
    · exact Or.inl (Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,hi⟩⟩)
    · exact Or.inr (Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,hi⟩⟩)
  have hKU : (K∩U).Nonempty := by
    obtain ⟨p,hpK,hpI⟩ := hmeet i0
    exact ⟨p,hpK,Set.mem_iUnion.mpr ⟨i0,Set.mem_iUnion.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,Relation.EqvGen.refl _⟩,hpI⟩⟩⟩
  have hKV : (K∩V).Nonempty := by
    obtain ⟨p,hpK,hpJ⟩ := hmeet j0
    exact ⟨p,hpK,Set.mem_iUnion.mpr ⟨j0,Set.mem_iUnion.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩,hpJ⟩⟩⟩
  obtain ⟨p,hpK,hpU,hpV⟩ := (isPreconnected_closed_iff.mp hK) U V hU hV hcov hKU hKV
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hpU
  obtain ⟨hiA,hpi⟩ := Set.mem_iUnion.mp hi
  obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hpV
  obtain ⟨hjB,hpj⟩ := Set.mem_iUnion.mp hj
  have hiR : Relation.EqvGen R i0 i := (Finset.mem_filter.mp hiA).2
  have hjR : ¬Relation.EqvGen R i0 j := (Finset.mem_filter.mp hjB).2
  exact hjR (Relation.EqvGen.trans i0 i j hiR (Relation.EqvGen.rel i j (hoverlap i j p hpK hpi hpj)))

#print axioms finiteVertexLink_closed_cover_connected
end Erdos1084.PaperBCompletion
