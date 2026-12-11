import PaperBCompletion.ActualShortComponentDeficit
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fintype.Card

/-! Exact component counts of the FULL original short graph. Isolated
original vertices remain in the vertex sigma. Literal ordered endpoint
pairs identify the dart sigma, and the proved two-darts-per-edge identity
then counts each original unordered edge exactly once. -/
namespace Erdos1084.PaperBCompletion
open Set Erdos1084.Chain3D Erdos1084.Chain3D.PaperB Classical
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
variable {X : Finset Pt} {o : Pt}

abbrev ActualShortComponent (X : Finset Pt) (o : Pt) := (contactShortGraph X o).ConnectedComponent

abbrev ActualShortComponentVertex (D : ActualShortComponent X o) := ↥(actualShortComponentVertices D)

abbrev actualShortComponentGraph (D : ActualShortComponent X o) :=
  (contactShortGraph X o).induce (actualShortComponentVertices D:Set (ContactStarVertex X o))

def actualShortComponentVertexCount (D : ActualShortComponent X o) : ℕ :=
  (actualShortComponentVertices D).card

def actualShortComponentEdgeCount (D : ActualShortComponent X o) : ℕ :=
  (actualShortComponentGraph D).edgeFinset.card

def actualShortComponentVertexSigmaEquiv :
    (ΣD : ActualShortComponent X o,ActualShortComponentVertex D) ≃ ContactStarVertex X o where
  toFun z := z.2.val
  invFun u := ⟨(contactShortGraph X o).connectedComponentMk u,
    ⟨u,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩⟩⟩
  left_inv z := by
    rcases z with ⟨D,⟨u,hu⟩⟩
    have hD : (contactShortGraph X o).connectedComponentMk u=D := (Finset.mem_filter.mp hu).2
    cases hD
    rfl
  right_inv u := rfl

theorem actualShortComponent_vertices_card_sum [Fintype (ActualShortComponent X o)] :
    (∑D : ActualShortComponent X o,actualShortComponentVertexCount D)=
      Fintype.card (ContactStarVertex X o) := by
  simpa only [Fintype.card_sigma,Fintype.card_coe,actualShortComponentVertexCount] using
    Fintype.card_congr (actualShortComponentVertexSigmaEquiv (X:=X) (o:=o))

def actualShortComponentDartSigmaEquiv :
    (ΣD : ActualShortComponent X o,(actualShortComponentGraph D).Dart) ≃ ActualStarDart X o where
  toFun z := ⟨(z.2.fst.val,z.2.snd.val),z.2.adj⟩
  invFun d := ⟨(contactShortGraph X o).connectedComponentMk d.fst,
    ⟨(⟨d.fst,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩⟩,
      ⟨d.snd,Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (SimpleGraph.ConnectedComponent.sound d.adj.reachable).symm⟩⟩),d.adj⟩⟩
  left_inv z := by
    rcases z with ⟨D,⟨⟨⟨u,hu⟩,⟨v,hv⟩⟩,hadj⟩⟩
    have hD : (contactShortGraph X o).connectedComponentMk u=D := (Finset.mem_filter.mp hu).2
    cases hD
    rfl
  right_inv d := SimpleGraph.Dart.ext _ _ rfl

theorem actualShortComponent_edges_card_sum [Fintype (ActualShortComponent X o)] :
    (∑D : ActualShortComponent X o,actualShortComponentEdgeCount D)=
      (contactShortGraph X o).edgeFinset.card := by
  have H := Fintype.card_congr (actualShortComponentDartSigmaEquiv (X:=X) (o:=o))
  rw [Fintype.card_sigma] at H
  simp only [SimpleGraph.dart_card_eq_twice_card_edges] at H
  rw [←Finset.mul_sum] at H
  change 2*(∑D : ActualShortComponent X o,actualShortComponentEdgeCount D)=
    2*(contactShortGraph X o).edgeFinset.card at H
  omega

theorem actualShortComponent_vertex_count_pos (D : ActualShortComponent X o) :
    0<actualShortComponentVertexCount D := by
  obtain ⟨u,hu⟩ := Quot.mk_surjective D
  exact Finset.card_pos.mpr ⟨u,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu⟩⟩

theorem actualShortComponent_vertex_count_le (D : ActualShortComponent X o) :
    actualShortComponentVertexCount D≤Fintype.card (ContactStarVertex X o) := by
  simpa only [actualShortComponentVertexCount,actualShortComponentVertices,Finset.card_univ] using
    Finset.card_le_card (Finset.filter_subset
      (fun u=>(contactShortGraph X o).connectedComponentMk u=D) Finset.univ)

theorem actualShortComponent_two_le_card_of_disconnected [Fintype (ActualShortComponent X o)]
    (hN : 0<Fintype.card (ContactStarVertex X o)) (hd : ¬(contactShortGraph X o).Connected) :
    2≤Fintype.card (ActualShortComponent X o) := by
  by_contra hn
  have hcard : Fintype.card (ActualShortComponent X o)≤1 := by omega
  letI : Subsingleton (ActualShortComponent X o) := Fintype.card_le_one_iff_subsingleton.mp hcard
  letI : Nonempty (ContactStarVertex X o) := Fintype.card_pos_iff.mp hN
  apply hd
  have Hpre : (contactShortGraph X o).Preconnected := by
    intro u v
    exact SimpleGraph.ConnectedComponent.exact (Subsingleton.elim _ _)
  exact { preconnected := Hpre, nonempty := inferInstance }

theorem actualShortComponent_singleton_isolated (D : ActualShortComponent X o)
    (hcard : actualShortComponentVertexCount D=1) :
    ∃u : ContactStarVertex X o,actualShortComponentVertices D={u} ∧
      ∀v : ContactStarVertex X o,¬(contactShortGraph X o).Adj u v := by
  obtain ⟨u,hu⟩ := Finset.card_eq_one.mp hcard
  refine ⟨u,hu,?_⟩
  intro v huv
  have huS : u∈actualShortComponentVertices D := by rw [hu];exact Finset.mem_singleton_self _
  have huD : (contactShortGraph X o).connectedComponentMk u=D := (Finset.mem_filter.mp huS).2
  have hvD : (contactShortGraph X o).connectedComponentMk v=D :=
    (SimpleGraph.ConnectedComponent.sound huv.reachable).symm.trans huD
  have hvS : v∈actualShortComponentVertices D := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hvD⟩
  rw [hu,Finset.mem_singleton] at hvS
  exact huv.1 hvS.symm

#print axioms actualShortComponentVertexSigmaEquiv
#print axioms actualShortComponentDartSigmaEquiv
#print axioms actualShortComponent_vertices_card_sum
#print axioms actualShortComponent_edges_card_sum
#print axioms actualShortComponent_two_le_card_of_disconnected
#print axioms actualShortComponent_singleton_isolated
end
end Erdos1084.PaperBCompletion
