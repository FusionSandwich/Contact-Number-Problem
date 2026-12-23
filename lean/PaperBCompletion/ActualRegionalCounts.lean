import PaperBCompletion.ActualRegionalMeshEndpoints
import Mathlib.Data.Fintype.Card

/-! Exact finite partitions of the CONSTRUCTED actual mesh by its genuine
auxiliary components. Free-vertex consistency and complete two-facet edge
incidence derive uniqueness of regional membership; no partition or regional
Euler datum is supplied. -/
namespace Erdos1084.PaperBCompletion
open Set Erdos1084.Chain3D Erdos1084.Chain3D.PaperB Classical
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
variable {X : Finset Pt} {o : Pt}

def actualRegionalFacetSigmaEquiv (hX : UnitSeparated X) :
    (ΣD : ActualAuxDualComponent (o:=o) hX,ActualRegionalMeshFacet hX D)≃ActualOriginalMeshFacet (o:=o) hX where
  toFun z := z.2.val
  invFun i := ⟨(actualAuxDualGraph hX).connectedComponentMk i,⟨i,rfl⟩⟩
  left_inv z := by
    rcases z with ⟨D,⟨i,hi⟩⟩
    cases hi
    rfl
  right_inv i := rfl

theorem actualRegional_facets_card_sum (hX : UnitSeparated X)
    [Fintype (ActualOriginalMeshFacet (o:=o) hX)] [Fintype (ActualAuxDualComponent (o:=o) hX)] :
    (∑D : ActualAuxDualComponent (o:=o) hX,Fintype.card (ActualRegionalMeshFacet hX D))=
      Fintype.card (ActualOriginalMeshFacet (o:=o) hX) := by
  simpa only [Fintype.card_sigma] using Fintype.card_congr (actualRegionalFacetSigmaEquiv (o:=o) hX)

theorem actualRegional_free_vertex_component_unique (hX : UnitSeparated X)
    [Fintype (ActualOriginalMeshFacet (o:=o) hX)] (D E : ActualAuxDualComponent (o:=o) hX)
    (q : Pt) (hD : q∈actualRegionalFreeVertexFinset hX D) (hE : q∈actualRegionalFreeVertexFinset hX E) : D=E := by
  obtain ⟨hq,i,hqi,hiE⟩ := Finset.mem_filter.mp hE
  have hiD := actualRegionalMesh_free_vertex_facet_component hX D q hD i hqi
  exact hiD.symm.trans hiE

theorem actualRegional_free_vertices_parts (hX : UnitSeparated X)
    [Fintype (ActualOriginalMeshFacet (o:=o) hX)] [Fintype (ActualAuxDualComponent (o:=o) hX)] :
    actualMeshFreeVertexFinset (o:=o) hX=Finset.univ.biUnion (actualRegionalFreeVertexFinset (o:=o) hX) := by
  ext q
  constructor
  · intro hq
    have hV := (Finset.mem_filter.mp hq).1
    obtain ⟨i,hqi⟩ := (finiteMesh_vertexFinset_mem _ q).mp hV
    have hqi' : q∈i.val := by rw [←actualRegionalMesh_global_vertices hX i];exact hqi
    exact Finset.mem_biUnion.mpr ⟨(actualAuxDualGraph hX).connectedComponentMk i,Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨hq,i,hqi',rfl⟩⟩
  · intro hq
    obtain ⟨D,_,hD⟩ := Finset.mem_biUnion.mp hq
    exact (Finset.mem_filter.mp hD).1

theorem actualRegional_free_vertices_disjoint (hX : UnitSeparated X)
    [Fintype (ActualOriginalMeshFacet (o:=o) hX)] (D E : ActualAuxDualComponent (o:=o) hX) (hne : D≠E) :
    Disjoint (actualRegionalFreeVertexFinset hX D) (actualRegionalFreeVertexFinset hX E) := by
  apply Finset.disjoint_left.mpr
  intro q hq hq'
  exact hne (actualRegional_free_vertex_component_unique hX D E q hq hq')

theorem actualRegional_free_vertices_card_sum (hX : UnitSeparated X)
    [Fintype (ActualOriginalMeshFacet (o:=o) hX)] [Fintype (ActualAuxDualComponent (o:=o) hX)] :
    (∑D : ActualAuxDualComponent (o:=o) hX,(actualRegionalFreeVertexFinset hX D).card)=
      (actualMeshFreeVertexFinset (o:=o) hX).card := by
  symm
  rw [actualRegional_free_vertices_parts,Finset.card_biUnion]
  intro D _ E _ hne
  exact actualRegional_free_vertices_disjoint hX D E hne

theorem actualRegional_aux_edge_component_unique (hX : UnitSeparated X)
    [Fintype (ActualOriginalMeshFacet (o:=o) hX)] (D E : ActualAuxDualComponent (o:=o) hX)
    (e : Finset Pt) (hD : e∈actualRegionalAuxEdgeFinset hX D) (hE : e∈actualRegionalAuxEdgeFinset hX E) : D=E := by
  let eD : ActualRegionalMeshEdge hX D := ⟨e,hD⟩
  let eE : ActualRegionalMeshEdge hX E := ⟨e,hE⟩
  have HD := (actualRegionalMeshEdge_component_endpoints hX D eD).1
  have HE := (actualRegionalMeshEdge_component_endpoints hX E eE).1
  have heq : actualRegionalMeshEdgeGlobal hX D eD=actualRegionalMeshEdgeGlobal hX E eE := Subtype.ext rfl
  rw [heq] at HD
  exact HD.symm.trans HE

theorem actualRegional_aux_edges_parts (hX : UnitSeparated X)
    [Fintype (ActualOriginalMeshFacet (o:=o) hX)] [Fintype (ActualAuxDualComponent (o:=o) hX)] :
    actualMeshAuxEdgeFinset (o:=o) hX=Finset.univ.biUnion (actualRegionalAuxEdgeFinset (o:=o) hX) := by
  ext e
  constructor
  · intro he
    have heMesh := (Finset.mem_filter.mp he).1
    obtain ⟨i,hei⟩ := (finiteMesh_edgeFinset_mem _ e).mp heMesh
    exact Finset.mem_biUnion.mpr ⟨(actualAuxDualGraph hX).connectedComponentMk i,Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨he,i,hei,rfl⟩⟩
  · intro he
    obtain ⟨D,_,hD⟩ := Finset.mem_biUnion.mp he
    exact (Finset.mem_filter.mp hD).1

theorem actualRegional_aux_edges_disjoint (hX : UnitSeparated X)
    [Fintype (ActualOriginalMeshFacet (o:=o) hX)] (D E : ActualAuxDualComponent (o:=o) hX) (hne : D≠E) :
    Disjoint (actualRegionalAuxEdgeFinset hX D) (actualRegionalAuxEdgeFinset hX E) := by
  apply Finset.disjoint_left.mpr
  intro e he he'
  exact hne (actualRegional_aux_edge_component_unique hX D E e he he')

theorem actualRegional_aux_edges_card_sum (hX : UnitSeparated X)
    [Fintype (ActualOriginalMeshFacet (o:=o) hX)] [Fintype (ActualAuxDualComponent (o:=o) hX)] :
    (∑D : ActualAuxDualComponent (o:=o) hX,(actualRegionalAuxEdgeFinset hX D).card)=
      (actualMeshAuxEdgeFinset (o:=o) hX).card := by
  symm
  rw [actualRegional_aux_edges_parts,Finset.card_biUnion]
  intro D _ E _ hne
  exact actualRegional_aux_edges_disjoint hX D E hne

#print axioms actualRegional_facets_card_sum
#print axioms actualRegional_free_vertices_card_sum
#print axioms actualRegional_aux_edges_card_sum
end
end Erdos1084.PaperBCompletion
