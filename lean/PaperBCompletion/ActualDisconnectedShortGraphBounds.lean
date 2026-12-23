import PaperBCompletion.ActualShortComponentCounts
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Disconnected bounds for the FULL actual original short graph.
All original components, including isolates, are counted once. The equality
case at loss ten is classified, not excluded by an extra geometric premise. -/
namespace Erdos1084.PaperBCompletion
open Set Erdos1084.Chain3D Erdos1084.Chain3D.PaperB Classical
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
variable {X : Finset Pt} {o : Pt}

local instance actualShortComponentFinite : Finite (ActualShortComponent X o) :=
  Finite.of_surjective (contactShortGraph X o).connectedComponentMk
    (fun D=>Quot.mk_surjective D)

theorem actualShortComponent_edges_choose_bound (D : ActualShortComponent X o) :
    actualShortComponentEdgeCount D≤(actualShortComponentVertexCount D).choose 2 := by
  simpa only [actualShortComponentEdgeCount,actualShortComponentVertexCount,
    Finset.coe_sort_coe,Fintype.card_coe] using
    (actualShortComponentGraph D).card_edgeFinset_le_card_choose_two

theorem actualShortComponent_small_edges_le_vertices (D : ActualShortComponent X o)
    (hsmall : actualShortComponentVertexCount D≤3) :
    actualShortComponentEdgeCount D≤actualShortComponentVertexCount D := by
  have hp := actualShortComponent_vertex_count_pos D
  have H := actualShortComponent_edges_choose_bound D
  have hc : actualShortComponentVertexCount D=1 ∨ actualShortComponentVertexCount D=2 ∨
      actualShortComponentVertexCount D=3 := by omega
  rcases hc with h|h|h <;> rw [h] at H ⊢ <;> norm_num at H ⊢ <;> omega

theorem actualShortComponent_deficit_seven (hX : UnitSeparated X)
    (hN : Fintype.card (ContactStarVertex X o)≤11) (D : ActualShortComponent X o)
    (hfour : 4≤actualShortComponentVertexCount D) :
    actualShortComponentEdgeCount D+7≤3*actualShortComponentVertexCount D := by
  exact actual_short_component_edge_deficit_seven hX D hfour
    ((actualShortComponent_vertex_count_le D).trans hN)

theorem actualShortComponent_deficit_three (hX : UnitSeparated X)
    (hN : Fintype.card (ContactStarVertex X o)≤11) (D : ActualShortComponent X o) :
    actualShortComponentEdgeCount D+3≤3*actualShortComponentVertexCount D := by
  by_cases hfour : 4≤actualShortComponentVertexCount D
  · have H := actualShortComponent_deficit_seven hX hN D hfour
    omega
  · have hp := actualShortComponent_vertex_count_pos D
    have H := actualShortComponent_edges_choose_bound D
    have hc : actualShortComponentVertexCount D=1 ∨ actualShortComponentVertexCount D=2 ∨
        actualShortComponentVertexCount D=3 := by omega
    rcases hc with h|h|h <;> rw [h] at H ⊢ <;> norm_num at H ⊢ <;> omega

theorem actualShortComponent_deficit_five (hX : UnitSeparated X)
    (hN : Fintype.card (ContactStarVertex X o)≤11) (D : ActualShortComponent X o)
    (htwo : 2≤actualShortComponentVertexCount D) :
    actualShortComponentEdgeCount D+5≤3*actualShortComponentVertexCount D := by
  by_cases hfour : 4≤actualShortComponentVertexCount D
  · have H := actualShortComponent_deficit_seven hX hN D hfour
    omega
  · have H := actualShortComponent_edges_choose_bound D
    have hc : actualShortComponentVertexCount D=2 ∨ actualShortComponentVertexCount D=3 := by omega
    rcases hc with h|h <;> rw [h] at H ⊢ <;> norm_num at H ⊢ <;> omega

theorem actualShortComponent_all_small_total [Fintype (ActualShortComponent X o)]
    (hsmall : ∀D : ActualShortComponent X o,actualShortComponentVertexCount D≤3) :
    (contactShortGraph X o).edgeFinset.card≤Fintype.card (ContactStarVertex X o) := by
  have H := Finset.sum_le_sum (fun D (_ : D∈(Finset.univ:Finset (ActualShortComponent X o)))=>
    actualShortComponent_small_edges_le_vertices D (hsmall D))
  rw [actualShortComponent_edges_card_sum,actualShortComponent_vertices_card_sum] at H
  exact H

theorem actualShortComponent_large_total_bound [Fintype (ActualShortComponent X o)]
    (hX : UnitSeparated X) (hN : Fintype.card (ContactStarVertex X o)≤11)
    (D : ActualShortComponent X o) (hfour : 4≤actualShortComponentVertexCount D) :
    (contactShortGraph X o).edgeFinset.card+3*Fintype.card (ActualShortComponent X o)+4≤
      3*Fintype.card (ContactStarVertex X o) := by
  have hpoint (A : ActualShortComponent X o) :
      actualShortComponentEdgeCount A+3+(if A=D then 4 else 0)≤3*actualShortComponentVertexCount A := by
    by_cases hA : A=D
    · subst A
      have H := actualShortComponent_deficit_seven hX hN D hfour
      simpa only [if_pos rfl,if_true,ite_true,Nat.add_assoc] using H
    · simpa only [if_neg hA,add_zero] using actualShortComponent_deficit_three hX hN A
  have Hsum := Finset.sum_le_sum (fun A (_ : A∈(Finset.univ:Finset (ActualShortComponent X o)))=>hpoint A)
  have HL : (∑A : ActualShortComponent X o,
      (actualShortComponentEdgeCount A+3+(if A=D then 4 else 0)))=
      (contactShortGraph X o).edgeFinset.card+3*Fintype.card (ActualShortComponent X o)+4 := by
    simp only [Finset.sum_add_distrib,actualShortComponent_edges_card_sum,Finset.sum_const,
      nsmul_eq_mul,Nat.cast_id,Finset.card_univ,Finset.sum_ite_eq',Finset.mem_univ,if_true]
    omega
  have HR : (∑A : ActualShortComponent X o,3*actualShortComponentVertexCount A)=
      3*Fintype.card (ContactStarVertex X o) := by
    rw [←Finset.mul_sum,actualShortComponent_vertices_card_sum]
  rw [HL,HR] at Hsum
  exact Hsum

theorem actual_disconnected_edge_deficit_ten (hX : UnitSeparated X)
    (hN6 : 6≤Fintype.card (ContactStarVertex X o)) (hN11 : Fintype.card (ContactStarVertex X o)≤11)
    (hd : ¬(contactShortGraph X o).Connected) :
    (contactShortGraph X o).edgeFinset.card+10≤3*Fintype.card (ContactStarVertex X o) := by
  letI : Fintype (ActualShortComponent X o) := Fintype.ofFinite _
  have hC := actualShortComponent_two_le_card_of_disconnected (X:=X) (o:=o) (by omega) hd
  by_cases hlarge : ∃D : ActualShortComponent X o,4≤actualShortComponentVertexCount D
  · obtain ⟨D,hD⟩ := hlarge
    have H := actualShortComponent_large_total_bound hX hN11 D hD
    omega
  · have hsmall (D : ActualShortComponent X o) : actualShortComponentVertexCount D≤3 := by
      by_contra hn
      exact hlarge ⟨D,by omega⟩
    have H := actualShortComponent_all_small_total hsmall
    omega

theorem actual_disconnected_equality_ten_components (hX : UnitSeparated X)
    (hN6 : 6≤Fintype.card (ContactStarVertex X o)) (hN11 : Fintype.card (ContactStarVertex X o)≤11)
    (hd : ¬(contactShortGraph X o).Connected)
    (heq : (contactShortGraph X o).edgeFinset.card+10=3*Fintype.card (ContactStarVertex X o)) :
    ∃D S : ActualShortComponent X o,D≠S ∧ (∀A : ActualShortComponent X o,A=D ∨ A=S) ∧
      4≤actualShortComponentVertexCount D ∧ actualShortComponentVertexCount S=1 ∧
      actualShortComponentVertexCount D+1=Fintype.card (ContactStarVertex X o) ∧
      actualShortComponentEdgeCount S=0 ∧ actualShortComponentEdgeCount D=(contactShortGraph X o).edgeFinset.card ∧
      actualShortComponentEdgeCount D+7=3*actualShortComponentVertexCount D := by
  letI : Fintype (ActualShortComponent X o) := Fintype.ofFinite _
  have hC := actualShortComponent_two_le_card_of_disconnected (X:=X) (o:=o) (by omega) hd
  have hlarge : ∃D : ActualShortComponent X o,4≤actualShortComponentVertexCount D := by
    by_contra hn
    have hsmall (D : ActualShortComponent X o) : actualShortComponentVertexCount D≤3 := by
      by_contra hD
      exact hn ⟨D,by omega⟩
    have H := actualShortComponent_all_small_total hsmall
    omega
  obtain ⟨D,hD⟩ := hlarge
  have Htotal := actualShortComponent_large_total_bound hX hN11 D hD
  have hC2 : Fintype.card (ActualShortComponent X o)=2 := by omega
  letI : Nontrivial (ActualShortComponent X o) := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨S,hSD⟩ := exists_ne D
  have hDS : D≠S := Ne.symm hSD
  have hpair : ({D,S}:Finset (ActualShortComponent X o))=Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simp [hDS,hC2])
  have hcover (A : ActualShortComponent X o) : A=D ∨ A=S := by
    have H : A∈({D,S}:Finset (ActualShortComponent X o)) := by rw [hpair];exact Finset.mem_univ _
    simpa only [Finset.mem_insert,Finset.mem_singleton] using H
  have HV : actualShortComponentVertexCount D+actualShortComponentVertexCount S=
      Fintype.card (ContactStarVertex X o) := by
    have H := actualShortComponent_vertices_card_sum (X:=X) (o:=o)
    rw [←hpair,Finset.sum_pair hDS] at H
    exact H
  have HE : actualShortComponentEdgeCount D+actualShortComponentEdgeCount S=
      (contactShortGraph X o).edgeFinset.card := by
    have H := actualShortComponent_edges_card_sum (X:=X) (o:=o)
    rw [←hpair,Finset.sum_pair hDS] at H
    exact H
  have HSpos := actualShortComponent_vertex_count_pos S
  have HDseven := actualShortComponent_deficit_seven hX hN11 D hD
  have HSone : actualShortComponentVertexCount S=1 := by
    by_contra hn
    have Hfive := actualShortComponent_deficit_five hX hN11 S (by omega)
    omega
  have HSeq : actualShortComponentEdgeCount S=0 := by
    have H := actualShortComponent_edges_choose_bound S
    rw [HSone] at H
    norm_num at H
    omega
  exact ⟨D,S,hDS,hcover,hD,HSone,by omega,HSeq,by omega,by omega⟩

theorem actual_dense_short_graph_connected (hX : UnitSeparated X)
    (hN6 : 6≤Fintype.card (ContactStarVertex X o)) (hN11 : Fintype.card (ContactStarVertex X o)≤11)
    (hdense : 3*Fintype.card (ContactStarVertex X o)-9≤(contactShortGraph X o).edgeFinset.card) :
    (contactShortGraph X o).Connected := by
  by_contra hd
  have H := actual_disconnected_edge_deficit_ten hX hN6 hN11 hd
  omega

theorem actual_short_graph_edge_deficit_seven (hX : UnitSeparated X)
    (hN6 : 6≤Fintype.card (ContactStarVertex X o)) (hN11 : Fintype.card (ContactStarVertex X o)≤11) :
    (contactShortGraph X o).edgeFinset.card+7≤3*Fintype.card (ContactStarVertex X o) := by
  by_cases hc : (contactShortGraph X o).Connected
  · letI : Nontrivial (ContactStarVertex X o) := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    exact actual_connected_edge_deficit_seven hX hc (by omega) hN11
  · have H := actual_disconnected_edge_deficit_ten hX hN6 hN11 hc
    omega

theorem actual_disconnected_eleven_equality_twenty_three (hX : UnitSeparated X)
    (hN : Fintype.card (ContactStarVertex X o)=11) (hd : ¬(contactShortGraph X o).Connected)
    (hE : (contactShortGraph X o).edgeFinset.card=23) :
    ∃D S : ActualShortComponent X o,D≠S ∧ (∀A : ActualShortComponent X o,A=D ∨ A=S) ∧
      actualShortComponentVertexCount D=10 ∧ actualShortComponentEdgeCount D=23 ∧
      actualShortComponentVertexCount S=1 ∧ actualShortComponentEdgeCount S=0 := by
  obtain ⟨D,S,hDS,hcover,_,hS,hV,hES,hED,_⟩ := actual_disconnected_equality_ten_components (o:=o) hX
    (by omega) (by omega) hd (by omega)
  exact ⟨D,S,hDS,hcover,by omega,by omega,hS,hES⟩

#print axioms actualShortComponent_large_total_bound
#print axioms actual_disconnected_edge_deficit_ten
#print axioms actual_disconnected_equality_ten_components
#print axioms actual_dense_short_graph_connected
#print axioms actual_short_graph_edge_deficit_seven
#print axioms actual_disconnected_eleven_equality_twenty_three
end
end Erdos1084.PaperBCompletion
