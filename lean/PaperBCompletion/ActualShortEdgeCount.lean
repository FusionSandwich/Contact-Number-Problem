import PaperBCompletion.ActualRCapAccounting
import PaperBCompletion.ActualRotationSystem
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-! The upper-triangular lens account counts exactly the edges of the
original short graph; each actual graph dart is still counted twice. -/
namespace Erdos1084.PaperBCompletion

open Erdos1084.Chain3D Erdos1084.Chain3D.PaperB Classical
open scoped BigOperators
noncomputable section

theorem actual_R_short_pairs_card (X : Finset Pt) (o : Pt) :
    (actualRShortPairs X o).card = (contactShortGraph X o).edgeFinset.card := by
  let G := contactShortGraph X o
  let e := actualRCapEnumeration X o
  let A : Finset (ActualRCapIndex X o × ActualRCapIndex X o) :=
    Finset.univ.filter (fun p => G.Adj (e p.1) (e p.2))
  let U := actualRShortPairs X o
  have hswap : Function.Injective (@Prod.swap (ActualRCapIndex X o) (ActualRCapIndex X o)) := by
    intro p q h
    exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
  have hU (p : ActualRCapIndex X o × ActualRCapIndex X o) :
      p ∈ U ↔ p.1 < p.2 ∧ G.Adj (e p.1) (e p.2) := by
    simp only [U,actualRShortPairs,Finset.mem_filter,Finset.mem_univ,true_and]
    exact Iff.rfl
  have heq : A = U ∪ U.image Prod.swap := by
    ext p
    simp only [A,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_union]
    constructor
    · intro hp
      have hne : p.1 ≠ p.2 := fun h => hp.1 (congrArg e h)
      rcases lt_or_gt_of_ne hne with h | h
      · exact Or.inl ((hU p).mpr ⟨h,hp⟩)
      · exact Or.inr (Finset.mem_image.mpr
          ⟨p.swap,(hU p.swap).mpr ⟨h,G.adj_symm hp⟩,Prod.swap_swap p⟩)
    · rintro (hp | hp)
      · exact ((hU p).mp hp).2
      · obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
        exact G.adj_symm ((hU q).mp hq).2
  have hdisj : Disjoint U (U.image Prod.swap) := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    obtain ⟨q,hq,he⟩ := Finset.mem_image.mp hq
    have hp' := ((hU p).mp hp).1
    have hq' := ((hU q).mp hq).1
    have hfst := congrArg Prod.fst he
    have hsnd := congrArg Prod.snd he
    dsimp at hfst hsnd
    have hreverse : q.2 < q.1 := by rw [hfst,hsnd]; exact hp'
    exact (not_lt_of_ge hq'.le) hreverse
  have hcard : A.card = 2*U.card := by
    rw [heq,Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ hswap]
    omega
  let f : (ActualRCapIndex X o × ActualRCapIndex X o) →
      (ContactStarVertex X o × ContactStarVertex X o) := fun p => (e p.1,e p.2)
  have hf : Function.Injective f := by
    intro p q h
    exact Prod.ext (e.injective (congrArg Prod.fst h)) (e.injective (congrArg Prod.snd h))
  have himage : A.image f = Finset.univ.filter (fun p => G.Adj p.1 p.2) := by
    ext p
    constructor
    · intro hp
      obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hq).2⟩
    · intro hp
      refine Finset.mem_image.mpr ⟨(e.symm p.1,e.symm p.2),?_,?_⟩
      · apply Finset.mem_filter.mpr
        exact ⟨Finset.mem_univ _,by
          simpa only [e.apply_symm_apply] using (Finset.mem_filter.mp hp).2⟩
      · change (e (e.symm p.1),e (e.symm p.2)) = p
        simp only [e.apply_symm_apply,Prod.mk.eta]
  have H := G.two_mul_card_edgeFinset
  rw [← himage,Finset.card_image_of_injective _ hf] at H
  change U.card = G.edgeFinset.card
  omega

theorem actual_R_short_pairs_twice_darts (X : Finset Pt) (o : Pt) :
    Fintype.card (ActualStarDart X o) = 2*(actualRShortPairs X o).card := by
  rw [actual_R_short_pairs_card]
  exact (contactShortGraph X o).dart_card_eq_twice_card_edges

theorem actual_R_free_graph_edge_upper {X : Finset Pt} {o : Pt} (hX : UnitSeparated X) :
    solidAngle.real (actualRFree X o) ≤ 4*Real.pi-
      (contactDeg X o : ℝ)*(2*Real.pi*(1-Real.sqrt (2/3)))+
      ((contactShortGraph X o).edgeFinset.card : ℝ)*lensClosed (1/2) := by
  rw [← actual_R_short_pairs_card]
  exact actual_R_free_edge_count_upper hX

#print axioms actual_R_short_pairs_card
#print axioms actual_R_short_pairs_twice_darts
#print axioms actual_R_free_graph_edge_upper

end
end Erdos1084.PaperBCompletion
