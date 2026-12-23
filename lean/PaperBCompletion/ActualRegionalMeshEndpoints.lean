import PaperBCompletion.ActualRegionalMeshData

/-! Restriction of the SAME actual global two-facet endpoint pair to an
actual auxiliary component. No local incidence datum is supplied. -/
namespace Erdos1084.PaperBCompletion
open Erdos1084.Chain3D Erdos1084.Chain3D.PaperB Set Classical
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
variable {X : Finset Pt} {o : Pt}

abbrev ActualRegionalMeshEdge (hX : UnitSeparated X)
    [Fintype (ActualOriginalMeshFacet (o:=o) hX)] (D : ActualAuxDualComponent (o:=o) hX) :=
  {e : Finset Pt // e∈actualRegionalAuxEdgeFinset hX D}

def actualRegionalMeshEdgeGlobal (hX : UnitSeparated X)
    [Fintype (ActualOriginalMeshFacet (o:=o) hX)] (D : ActualAuxDualComponent (o:=o) hX)
    (e : ActualRegionalMeshEdge hX D) : ActualAuxMeshEdge (o:=o) hX :=
  ⟨e.val,(Finset.mem_filter.mp e.property).1⟩

theorem actualRegionalMesh_aux_edge_mem_of_facet (hX : UnitSeparated X)
    [Fintype (ActualOriginalMeshFacet (o:=o) hX)] (D : ActualAuxDualComponent (o:=o) hX)
    (e : Finset Pt) (he : e∈actualMeshAuxEdgeFinset (o:=o) hX)
    (i : ActualRegionalMeshFacet hX D)
    (hei : e∈finiteMeshFacetEdges (actualRegionalMeshTriple hX D i)) :
    e∈actualRegionalAuxEdgeFinset hX D :=
  Finset.mem_filter.mpr ⟨he,i.val,hei,i.property⟩

theorem actualRegionalMeshEdge_component_endpoints (hX : UnitSeparated X)
    [Fintype (ActualOriginalMeshFacet (o:=o) hX)] (D : ActualAuxDualComponent (o:=o) hX)
    (e : ActualRegionalMeshEdge hX D) :
    (actualAuxDualGraph hX).connectedComponentMk (actualAuxMeshEdgeSource hX (actualRegionalMeshEdgeGlobal hX D e))=D ∧
      (actualAuxDualGraph hX).connectedComponentMk (actualAuxMeshEdgeTarget hX (actualRegionalMeshEdgeGlobal hX D e))=D := by
  let g := actualRegionalMeshEdgeGlobal hX D e
  obtain ⟨he,i,hei,hiD⟩ := Finset.mem_filter.mp e.property
  have hinc := (actualAuxMeshEdgePair_spec hX g).2
  have hcomp : (actualAuxDualGraph hX).connectedComponentMk (actualAuxMeshEdgeSource hX g)=
      (actualAuxDualGraph hX).connectedComponentMk (actualAuxMeshEdgeTarget hX g) :=
    SimpleGraph.ConnectedComponent.sound (actualAuxMeshEdge_adj hX g).reachable
  rcases (hinc i).mp hei with hi|hi
  · rw [hi] at hiD
    exact ⟨hiD,hcomp.symm.trans hiD⟩
  · rw [hi] at hiD
    exact ⟨hcomp.trans hiD,hiD⟩

def actualRegionalMeshEdgeSource (hX : UnitSeparated X)
    [Fintype (ActualOriginalMeshFacet (o:=o) hX)] (D : ActualAuxDualComponent (o:=o) hX)
    (e : ActualRegionalMeshEdge hX D) : ActualRegionalMeshFacet hX D :=
  ⟨actualAuxMeshEdgeSource hX (actualRegionalMeshEdgeGlobal hX D e),
    (actualRegionalMeshEdge_component_endpoints hX D e).1⟩

def actualRegionalMeshEdgeTarget (hX : UnitSeparated X)
    [Fintype (ActualOriginalMeshFacet (o:=o) hX)] (D : ActualAuxDualComponent (o:=o) hX)
    (e : ActualRegionalMeshEdge hX D) : ActualRegionalMeshFacet hX D :=
  ⟨actualAuxMeshEdgeTarget hX (actualRegionalMeshEdgeGlobal hX D e),
    (actualRegionalMeshEdge_component_endpoints hX D e).2⟩

theorem actualRegionalMeshEdgePair_spec (hX : UnitSeparated X)
    [Fintype (ActualOriginalMeshFacet (o:=o) hX)] (D : ActualAuxDualComponent (o:=o) hX)
    (e : ActualRegionalMeshEdge hX D) :
    actualRegionalMeshEdgeSource hX D e≠actualRegionalMeshEdgeTarget hX D e ∧
      ∀i : ActualRegionalMeshFacet hX D,e.val∈finiteMeshFacetEdges (actualRegionalMeshTriple hX D i) ↔
        i=actualRegionalMeshEdgeSource hX D e ∨ i=actualRegionalMeshEdgeTarget hX D e := by
  have H := actualAuxMeshEdgePair_spec hX (actualRegionalMeshEdgeGlobal hX D e)
  refine ⟨?_,?_⟩
  · intro he
    exact H.1 (congrArg Subtype.val he)
  · intro i
    constructor
    · intro hei
      rcases (H.2 i.val).mp hei with hi|hi
      · exact Or.inl (Subtype.ext hi)
      · exact Or.inr (Subtype.ext hi)
    · rintro (rfl|rfl)
      · exact (H.2 _).mpr (Or.inl rfl)
      · exact (H.2 _).mpr (Or.inr rfl)

#print axioms actualRegionalMeshEdge_component_endpoints
#print axioms actualRegionalMeshEdgePair_spec
end
end Erdos1084.PaperBCompletion
