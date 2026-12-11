import PaperBCompletion.ActualConnectedEdgeDeficit
import PaperBCompletion.ActualContactStarRestriction

/-! Actual connected original subsets and genuine original components
inherit the derived seven-unit edge deficit. Component connectedness and
subset packing geometry are constructed, not supplied as admission data. -/
namespace Erdos1084.PaperBCompletion
open Erdos1084.Chain3D Erdos1084.Chain3D.PaperB Set Classical
noncomputable section
set_option maxHeartbeats 600000

theorem finiteGraph_component_induce_connected {V : Type*} (G : SimpleGraph V)
    (D : G.ConnectedComponent) : (G.induce {u | G.connectedComponentMk u=D}).Connected := by
  let S : Set V := {u | G.connectedComponentMk u=D}
  have Hwalk : ∀{a b : V},G.Walk a b → ∀(ha : a∈S) (hb : b∈S),
      (G.induce S).Walk ⟨a,ha⟩ ⟨b,hb⟩ := by
    intro a b p
    induction p with
    | nil=>intro ha hb;exact SimpleGraph.Walk.nil
    | @cons a c b hac p ih=>
      intro ha hb
      have hc : c∈S := (SimpleGraph.ConnectedComponent.sound hac.reachable).symm.trans ha
      have hstep : (G.induce S).Adj (⟨a,ha⟩:S) ⟨c,hc⟩ := hac
      exact SimpleGraph.Walk.cons hstep (ih hc hb)
  have hnon : Nonempty S := by
    obtain ⟨u,hu⟩ := Quot.mk_surjective D
    exact ⟨⟨u,hu⟩⟩
  have Hpre : (G.induce S).Preconnected := by
    intro a b
    obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.exact (a.property.trans b.property.symm)
    exact ⟨Hwalk p a.property b.property⟩
  exact { preconnected := Hpre, nonempty := hnon }

theorem actual_connected_subset_edge_deficit_seven {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (S : Finset (ContactStarVertex X o))
    (hconn : ((contactShortGraph X o).induce (S:Set _)).Connected)
    (hfour : 4≤S.card) (heleven : S.card≤11) :
    ((contactShortGraph X o).induce (S:Set _)).edgeFinset.card+7≤3*S.card := by
  classical
  let Y := actualContactStarSubsetSites S
  have hcard : Fintype.card (ContactStarVertex Y o)=S.card := actualContactStarSubsetVertex_card S
  letI : Nontrivial (ContactStarVertex Y o) := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hY : UnitSeparated Y := actualContactStarSubsetSites_unitSeparated hX S
  have hYC : (contactShortGraph Y o).Connected := (actualContactStarSubsetGraphIso S).connected_iff.mpr hconn
  have H := actual_connected_edge_deficit_seven (X:=Y) (o:=o) hY hYC (by omega) (by omega)
  rw [actualContactStarSubset_edges_card,hcard] at H
  exact H

def actualShortComponentVertices {X : Finset Pt} {o : Pt}
    (D : (contactShortGraph X o).ConnectedComponent) : Finset (ContactStarVertex X o) :=
  Finset.univ.filter (fun u=>(contactShortGraph X o).connectedComponentMk u=D)

theorem actualShortComponentVertices_coe {X : Finset Pt} {o : Pt}
    (D : (contactShortGraph X o).ConnectedComponent) :
    (actualShortComponentVertices D:Set (ContactStarVertex X o))=
      {u | (contactShortGraph X o).connectedComponentMk u=D} := by
  ext u
  simp only [actualShortComponentVertices,Finset.mem_coe,Finset.mem_filter,Finset.mem_univ,true_and,Set.mem_setOf_eq]

theorem actualShortComponentVertices_connected {X : Finset Pt} {o : Pt}
    (D : (contactShortGraph X o).ConnectedComponent) :
    ((contactShortGraph X o).induce (actualShortComponentVertices D:Set _)).Connected := by
  rw [actualShortComponentVertices_coe]
  exact finiteGraph_component_induce_connected (contactShortGraph X o) D

theorem actual_short_component_edge_deficit_seven {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (D : (contactShortGraph X o).ConnectedComponent)
    (hfour : 4≤(actualShortComponentVertices D).card) (heleven : (actualShortComponentVertices D).card≤11) :
    ((contactShortGraph X o).induce (actualShortComponentVertices D:Set _)).edgeFinset.card+7≤
      3*(actualShortComponentVertices D).card :=
  actual_connected_subset_edge_deficit_seven hX _ (actualShortComponentVertices_connected D) hfour heleven

#print axioms finiteGraph_component_induce_connected
#print axioms actual_connected_subset_edge_deficit_seven
#print axioms actual_short_component_edge_deficit_seven
end
end Erdos1084.PaperBCompletion
