import PaperBCompletion.ActualRegionalMeshEndpoints

/-! The full endpoint quotient of the actual restricted facet family has
ONE component. Connectivity is derived by actual global walks staying in D. -/
namespace Erdos1084.PaperBCompletion
open Erdos1084.Chain3D Erdos1084.Chain3D.PaperB Set Classical
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
variable {X : Finset Pt} {o : Pt}

def actualRegionalEndpointClass (hX : UnitSeparated X)
    [Fintype (ActualOriginalMeshFacet (o:=o) hX)] (D : ActualAuxDualComponent (o:=o) hX)
    (i : ActualRegionalMeshFacet hX D) :
    FiniteEdgeComponent (actualRegionalMeshEdgeSource hX D) (actualRegionalMeshEdgeTarget hX D) := Quotient.mk _ i

theorem actualRegionalEndpointClass_edge (hX : UnitSeparated X)
    [Fintype (ActualOriginalMeshFacet (o:=o) hX)] (D : ActualAuxDualComponent (o:=o) hX)
    (e : ActualRegionalMeshEdge hX D) :
    actualRegionalEndpointClass hX D (actualRegionalMeshEdgeSource hX D e)=
      actualRegionalEndpointClass hX D (actualRegionalMeshEdgeTarget hX D e) :=
  Quotient.sound (Relation.EqvGen.rel _ _ ⟨e,rfl,rfl⟩)

theorem actualRegionalEndpointClass_of_adj (hX : UnitSeparated X)
    [Fintype (ActualOriginalMeshFacet (o:=o) hX)] (D : ActualAuxDualComponent (o:=o) hX)
    (i j : ActualRegionalMeshFacet hX D) (hij : (actualAuxDualGraph hX).Adj i.val j.val) :
    actualRegionalEndpointClass hX D i=actualRegionalEndpointClass hX D j := by
  obtain ⟨hne,e,he,hfree,hEi,hEj⟩ := (actualAuxDual_adj_iff_unordered_edge hX i.val j.val).mp hij
  have hA : e∈actualMeshAuxEdgeFinset (o:=o) hX := Finset.mem_filter.mpr ⟨he,hfree⟩
  let a : ActualRegionalMeshEdge hX D :=
    ⟨e,actualRegionalMesh_aux_edge_mem_of_facet hX D e hA i hEi⟩
  have H := actualRegionalMeshEdgePair_spec hX D a
  have hi := (H.2 i).mp hEi
  have hj := (H.2 j).mp hEj
  rcases hi with hi|hi <;> rcases hj with hj|hj
  · exact (hne (congrArg Subtype.val (hi.trans hj.symm))).elim
  · rw [hi,hj]
    exact actualRegionalEndpointClass_edge hX D a
  · rw [hi,hj]
    exact (actualRegionalEndpointClass_edge hX D a).symm
  · exact (hne (congrArg Subtype.val (hi.trans hj.symm))).elim

theorem actualRegionalEndpointClass_of_reachable (hX : UnitSeparated X)
    [Fintype (ActualOriginalMeshFacet (o:=o) hX)] (D : ActualAuxDualComponent (o:=o) hX)
    (i j : ActualRegionalMeshFacet hX D) (hij : (actualAuxDualGraph hX).Reachable i.val j.val) :
    actualRegionalEndpointClass hX D i=actualRegionalEndpointClass hX D j := by
  have H : ∀{i j : ActualOriginalMeshFacet (o:=o) hX},(actualAuxDualGraph hX).Walk i j →
      ∀(hi : (actualAuxDualGraph hX).connectedComponentMk i=D)
        (hj : (actualAuxDualGraph hX).connectedComponentMk j=D),
      actualRegionalEndpointClass hX D ⟨i,hi⟩=actualRegionalEndpointClass hX D ⟨j,hj⟩ := by
    intro i j p
    induction p with
    | nil=>intro hi hj;rfl
    | @cons i k j hik p ih=>
      intro hi hj
      have hk : (actualAuxDualGraph hX).connectedComponentMk k=D :=
        (SimpleGraph.ConnectedComponent.sound hik.reachable).symm.trans hi
      exact (actualRegionalEndpointClass_of_adj hX D ⟨i,hi⟩ ⟨k,hk⟩ hik).trans (ih hk hj)
  obtain ⟨p⟩ := hij
  exact H p i.property j.property

theorem actualRegionalEndpointClass_same (hX : UnitSeparated X)
    [Fintype (ActualOriginalMeshFacet (o:=o) hX)] (D : ActualAuxDualComponent (o:=o) hX)
    (i j : ActualRegionalMeshFacet hX D) :
    actualRegionalEndpointClass hX D i=actualRegionalEndpointClass hX D j :=
  actualRegionalEndpointClass_of_reachable hX D i j
    (SimpleGraph.ConnectedComponent.exact (i.property.trans j.property.symm))

theorem actualRegionalMesh_endpoint_component_card (hX : UnitSeparated X)
    [Fintype (ActualOriginalMeshFacet (o:=o) hX)] (D : ActualAuxDualComponent (o:=o) hX) :
    Fintype.card (FiniteEdgeComponent (actualRegionalMeshEdgeSource hX D)
      (actualRegionalMeshEdgeTarget hX D))=1 := by
  obtain ⟨i⟩ := actualRegionalMeshFacet_nonempty hX D
  apply Fintype.card_eq_one_iff.mpr
  refine ⟨actualRegionalEndpointClass hX D i,?_⟩
  intro q
  refine Quotient.inductionOn q ?_
  intro j
  exact actualRegionalEndpointClass_same hX D j i

#print axioms actualRegionalEndpointClass_of_adj
#print axioms actualRegionalEndpointClass_of_reachable
#print axioms actualRegionalMesh_endpoint_component_card
end
end Erdos1084.PaperBCompletion
