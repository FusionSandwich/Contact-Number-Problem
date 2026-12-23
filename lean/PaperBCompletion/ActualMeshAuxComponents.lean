import PaperBCompletion.ActualMeshAuxEdges
import PaperBCompletion.FiniteProperMeshStarInjectiveActual
import PaperBCompletion.FiniteProperMeshDualEndpoints
import PaperBCompletion.FiniteDualComponentRank

/-! Exact compatibility between the constructed actual auxiliary dual graph
and the endpoint-relation quotient used by the finite rank argument.
Endpoint pairs and complete incidence are derived from the actual mesh.
No component-count or component-registration premise is introduced. -/
namespace Erdos1084.PaperBCompletion
open Set Erdos1084.Chain3D Erdos1084.Chain3D.PaperB Classical
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
variable {X : Finset Pt} {o : Pt}

abbrev ActualAuxMeshEdge (hX : UnitSeparated X) [Fintype (ActualOriginalMeshFacet (o:=o) hX)] :=
  {e : Finset Pt // e∈actualMeshAuxEdgeFinset (o:=o) hX}

def actualAuxMeshEdgePair (hX : UnitSeparated X) [Fintype (ActualOriginalMeshFacet (o:=o) hX)]
    (e : ActualAuxMeshEdge (o:=o) hX) : ActualOriginalMeshFacet (o:=o) hX×ActualOriginalMeshFacet (o:=o) hX :=
  finiteMeshDualEdgePair (actualMeshFacetTriple (actualOriginalPlaneMesh (o:=o) hX))
    (actualMeshFacetTriple_proper _) (actualMeshFacetTriple_distinct _)
    (actualMeshFacetTriple_conforming _) (actualMeshFacetTriple_sphere_cover _) e.val
    (Finset.mem_filter.mp e.property).1

def actualAuxMeshEdgeSource (hX : UnitSeparated X) [Fintype (ActualOriginalMeshFacet (o:=o) hX)]
    (e : ActualAuxMeshEdge (o:=o) hX) : ActualOriginalMeshFacet (o:=o) hX := (actualAuxMeshEdgePair hX e).1

def actualAuxMeshEdgeTarget (hX : UnitSeparated X) [Fintype (ActualOriginalMeshFacet (o:=o) hX)]
    (e : ActualAuxMeshEdge (o:=o) hX) : ActualOriginalMeshFacet (o:=o) hX := (actualAuxMeshEdgePair hX e).2

theorem actualAuxMeshEdgePair_spec (hX : UnitSeparated X) [Fintype (ActualOriginalMeshFacet (o:=o) hX)]
    (e : ActualAuxMeshEdge (o:=o) hX) :
    actualAuxMeshEdgeSource (o:=o) hX e≠actualAuxMeshEdgeTarget (o:=o) hX e ∧
      ∀i,e.val∈finiteMeshFacetEdges (actualMeshFacetTriple (actualOriginalPlaneMesh (o:=o) hX) i) ↔
        i=actualAuxMeshEdgeSource (o:=o) hX e ∨ i=actualAuxMeshEdgeTarget (o:=o) hX e :=
  finiteMeshDualEdgePair_spec (actualMeshFacetTriple (actualOriginalPlaneMesh (o:=o) hX))
    (actualMeshFacetTriple_proper _) (actualMeshFacetTriple_distinct _)
    (actualMeshFacetTriple_conforming _) (actualMeshFacetTriple_sphere_cover _) e.val
    (Finset.mem_filter.mp e.property).1

theorem actualAuxMeshEdge_adj (hX : UnitSeparated X) [Fintype (ActualOriginalMeshFacet (o:=o) hX)]
    (e : ActualAuxMeshEdge (o:=o) hX) :
    (actualAuxDualGraph hX).Adj (actualAuxMeshEdgeSource (o:=o) hX e) (actualAuxMeshEdgeTarget (o:=o) hX e) := by
  obtain ⟨hne,hinc⟩ := actualAuxMeshEdgePair_spec hX e
  apply (actualAuxDual_adj_iff_unordered_edge hX _ _).mpr
  exact ⟨hne,e.val,(Finset.mem_filter.mp e.property).1,(Finset.mem_filter.mp e.property).2,
    (hinc _).mpr (Or.inl rfl),(hinc _).mpr (Or.inr rfl)⟩

def actualAuxEndpointClass (hX : UnitSeparated X) [Fintype (ActualOriginalMeshFacet (o:=o) hX)]
    (i : ActualOriginalMeshFacet (o:=o) hX) :
    FiniteEdgeComponent (actualAuxMeshEdgeSource (o:=o) hX) (actualAuxMeshEdgeTarget (o:=o) hX) := Quotient.mk _ i

theorem actualAuxEndpointClass_edge (hX : UnitSeparated X) [Fintype (ActualOriginalMeshFacet (o:=o) hX)]
    (e : ActualAuxMeshEdge (o:=o) hX) :
    actualAuxEndpointClass hX (actualAuxMeshEdgeSource (o:=o) hX e)=actualAuxEndpointClass hX (actualAuxMeshEdgeTarget (o:=o) hX e) :=
  Quotient.sound (Relation.EqvGen.rel _ _ ⟨e,rfl,rfl⟩)

theorem actualAuxEndpointClass_of_adj (hX : UnitSeparated X) [Fintype (ActualOriginalMeshFacet (o:=o) hX)]
    (i j : ActualOriginalMeshFacet (o:=o) hX) (hij : (actualAuxDualGraph hX).Adj i j) :
    actualAuxEndpointClass hX i=actualAuxEndpointClass hX j := by
  obtain ⟨hne,e,he,hfree,hEi,hEj⟩ := (actualAuxDual_adj_iff_unordered_edge hX i j).mp hij
  let a : ActualAuxMeshEdge (o:=o) hX := ⟨e,Finset.mem_filter.mpr ⟨he,hfree⟩⟩
  obtain ⟨hab,hinc⟩ := actualAuxMeshEdgePair_spec hX a
  have hi := (hinc i).mp hEi
  have hj := (hinc j).mp hEj
  rcases hi with hi|hi <;> rcases hj with hj|hj
  · exact (hne (hi.trans hj.symm)).elim
  · rw [hi,hj];exact actualAuxEndpointClass_edge hX a
  · rw [hi,hj];exact (actualAuxEndpointClass_edge hX a).symm
  · exact (hne (hi.trans hj.symm)).elim

theorem actualAuxEndpointClass_of_reachable (hX : UnitSeparated X) [Fintype (ActualOriginalMeshFacet (o:=o) hX)]
    (i j : ActualOriginalMeshFacet (o:=o) hX) (hij : (actualAuxDualGraph hX).Reachable i j) :
    actualAuxEndpointClass hX i=actualAuxEndpointClass hX j := by
  obtain ⟨w⟩ := hij
  induction w with
  | nil=>rfl
  | @cons i j k hij w ih=>exact (actualAuxEndpointClass_of_adj hX i j hij).trans ih

theorem actualAuxEndpoint_same_component (hX : UnitSeparated X) [Fintype (ActualOriginalMeshFacet (o:=o) hX)]
    (i j : ActualOriginalMeshFacet (o:=o) hX)
    (h : Relation.EqvGen (fun a b=>∃e : ActualAuxMeshEdge (o:=o) hX,
      actualAuxMeshEdgeSource (o:=o) hX e=a ∧ actualAuxMeshEdgeTarget (o:=o) hX e=b) i j) :
    (actualAuxDualGraph hX).connectedComponentMk i=(actualAuxDualGraph hX).connectedComponentMk j := by
  induction h with
  | rel i j h=>
    obtain ⟨e,rfl,rfl⟩ := h
    exact SimpleGraph.ConnectedComponent.sound (actualAuxMeshEdge_adj hX e).reachable
  | refl i=>rfl
  | symm i j _ ih=>exact ih.symm
  | trans i j k _ _ ih1 ih2=>exact ih1.trans ih2

def actualAuxEndpointComponentEquiv (hX : UnitSeparated X)
    [Fintype (ActualOriginalMeshFacet (o:=o) hX)] :
    FiniteEdgeComponent (actualAuxMeshEdgeSource (o:=o) hX) (actualAuxMeshEdgeTarget (o:=o) hX)≃ActualAuxDualComponent (o:=o) hX where
  toFun := Quotient.lift (fun i=>(actualAuxDualGraph hX).connectedComponentMk i)
    (fun i j h=>actualAuxEndpoint_same_component hX i j h)
  invFun := Quot.lift (actualAuxEndpointClass hX) (fun i j h=>actualAuxEndpointClass_of_reachable hX i j h)
  left_inv q := Quotient.inductionOn q (fun _=>rfl)
  right_inv q := Quot.induction_on q (fun _=>rfl)

theorem actualAuxEndpointComponent_card (hX : UnitSeparated X)
    [Fintype (ActualOriginalMeshFacet (o:=o) hX)] :
    Nat.card (FiniteEdgeComponent (actualAuxMeshEdgeSource (o:=o) hX) (actualAuxMeshEdgeTarget (o:=o) hX))=
      Nat.card (ActualAuxDualComponent (o:=o) hX) := Nat.card_congr (actualAuxEndpointComponentEquiv (o:=o) hX)

#print axioms actualAuxMeshEdgePair_spec
#print axioms actualAuxEndpointComponentEquiv
#print axioms actualAuxEndpointComponent_card
end
end Erdos1084.PaperBCompletion
