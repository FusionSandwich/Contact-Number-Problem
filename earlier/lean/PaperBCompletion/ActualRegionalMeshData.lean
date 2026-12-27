import PaperBCompletion.ActualMeshAuxComponents
import PaperBCompletion.ActualMeshAuxDualVertexLink

/-! Actual component-restricted facet/vertex/edge data. Full-mesh omitted
edge endpoint zeros are DERIVED from original trace and free-vertex labels. -/
namespace Erdos1084.PaperBCompletion
open Erdos1084.Chain3D Erdos1084.Chain3D.PaperB Set Classical
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
variable {X : Finset Pt} {o : Pt}

abbrev ActualRegionalMeshFacet (hX : UnitSeparated X) (D : ActualAuxDualComponent (o:=o) hX) :=
  {i : ActualOriginalMeshFacet (o:=o) hX // (actualAuxDualGraph hX).connectedComponentMk i=D}

instance actualRegionalMeshFacet_finite (hX : UnitSeparated X) (D : ActualAuxDualComponent (o:=o) hX) :
    Finite (ActualRegionalMeshFacet hX D) := by
  classical
  infer_instance

instance actualRegionalMeshFacet_fintype (hX : UnitSeparated X) (D : ActualAuxDualComponent (o:=o) hX) :
    Fintype (ActualRegionalMeshFacet hX D) := Fintype.ofFinite _

theorem actualRegionalMeshFacet_nonempty (hX : UnitSeparated X) (D : ActualAuxDualComponent (o:=o) hX) :
    Nonempty (ActualRegionalMeshFacet hX D) := by
  obtain ⟨i,hi⟩ := Quot.mk_surjective D
  exact ⟨⟨i,hi⟩⟩

def actualRegionalMeshTriple (hX : UnitSeparated X) (D : ActualAuxDualComponent (o:=o) hX)
    (i : ActualRegionalMeshFacet hX D) : Pt×Pt×Pt :=
  actualMeshFacetTriple (actualOriginalPlaneMesh (o:=o) hX) i.val

theorem actualRegionalMesh_global_vertices (hX : UnitSeparated X) (i : ActualOriginalMeshFacet (o:=o) hX) :
    finiteMeshTripleVertices (actualMeshFacetTriple (actualOriginalPlaneMesh (o:=o) hX) i)=i.val :=
  (actualFacetRepresentative_spec i.val ((actualOriginalPlaneMesh (o:=o) hX).proper i.val i.property)).2

theorem actualRegionalMeshTriple_proper (hX : UnitSeparated X) (D : ActualAuxDualComponent (o:=o) hX)
    (i : ActualRegionalMeshFacet hX D) :
    ActualProperConeTriangle (actualRegionalMeshTriple hX D i).1
      (actualRegionalMeshTriple hX D i).2.1 (actualRegionalMeshTriple hX D i).2.2 :=
  actualMeshFacetTriple_proper _ i.val

def actualRegionalFreeVertexFinset (hX : UnitSeparated X)
    [Fintype (ActualOriginalMeshFacet (o:=o) hX)] (D : ActualAuxDualComponent (o:=o) hX) : Finset Pt := by
  classical
  exact (actualMeshFreeVertexFinset (o:=o) hX).filter (fun q=>∃i : ActualOriginalMeshFacet (o:=o) hX,
    q∈i.val ∧ (actualAuxDualGraph hX).connectedComponentMk i=D)

def actualRegionalAuxEdgeFinset (hX : UnitSeparated X)
    [Fintype (ActualOriginalMeshFacet (o:=o) hX)] (D : ActualAuxDualComponent (o:=o) hX) : Finset (Finset Pt) := by
  classical
  exact (actualMeshAuxEdgeFinset (o:=o) hX).filter (fun e=>∃i : ActualOriginalMeshFacet (o:=o) hX,
    e∈finiteMeshFacetEdges (actualMeshFacetTriple (actualOriginalPlaneMesh (o:=o) hX) i) ∧
      (actualAuxDualGraph hX).connectedComponentMk i=D)

theorem actualRegionalMesh_free_vertex_facet_component (hX : UnitSeparated X)
    [Fintype (ActualOriginalMeshFacet (o:=o) hX)] (D : ActualAuxDualComponent (o:=o) hX)
    (q : Pt) (hq : q∈actualRegionalFreeVertexFinset hX D)
    (i : ActualOriginalMeshFacet (o:=o) hX) (hqi : q∈i.val) :
    (actualAuxDualGraph hX).connectedComponentMk i=D := by
  obtain ⟨hqU,j,hqj,hjD⟩ := Finset.mem_filter.mp hq
  have hfree : q∉Subtype.val '' actualSphericalTrace X o := (Finset.mem_filter.mp hqU).2
  exact (actualAuxDual_same_of_shared_free_vertex hX i j q hqi hqj hfree).trans hjD

theorem actualRegionalMesh_edge_vertex_mem_facet (hX : UnitSeparated X)
    (e : Finset Pt) (i : ActualOriginalMeshFacet (o:=o) hX)
    (he : e∈finiteMeshFacetEdges (actualMeshFacetTriple (actualOriginalPlaneMesh (o:=o) hX) i))
    (q : Pt) (hq : q∈e) : q∈i.val := by
  rw [←actualRegionalMesh_global_vertices hX i]
  simp only [finiteMeshFacetEdges,Finset.mem_insert,Finset.mem_singleton] at he
  rcases he with rfl|rfl|rfl
  all_goals simp only [Finset.mem_insert,Finset.mem_singleton] at hq
  all_goals rcases hq with rfl|rfl <;> simp [finiteMeshTripleVertices]

theorem actualRegionalMesh_full_excluded_endpoints (hX : UnitSeparated X)
    [Fintype (ActualOriginalMeshFacet (o:=o) hX)] (D : ActualAuxDualComponent (o:=o) hX)
    (e : Finset Pt)
    (he : e∈finiteMeshEdgeFinset (actualMeshFacetTriple (actualOriginalPlaneMesh (o:=o) hX)))
    (hn : e∉actualRegionalAuxEdgeFinset hX D) : ∀q∈e,q∉actualRegionalFreeVertexFinset hX D := by
  classical
  intro q hqe hq
  have hqU := (Finset.mem_filter.mp hq).1
  have hfree : q∉Subtype.val '' actualSphericalTrace X o := (Finset.mem_filter.mp hqU).2
  have haux : actualMeshAuxEdge X o e := by
    by_contra hna
    exact hfree (actualMeshAuxEdge_excluded_endpoints hX e he hna q hqe)
  obtain ⟨i,hei⟩ := (finiteMesh_edgeFinset_mem _ e).mp he
  have hqi := actualRegionalMesh_edge_vertex_mem_facet hX e i hei q hqe
  have hiD := actualRegionalMesh_free_vertex_facet_component hX D q hq i hqi
  apply hn
  exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨he,haux⟩,i,hei,hiD⟩

theorem actualRegionalMesh_free_vertices_subset (hX : UnitSeparated X)
    [Fintype (ActualOriginalMeshFacet (o:=o) hX)] (D : ActualAuxDualComponent (o:=o) hX) :
    actualRegionalFreeVertexFinset hX D⊆
      finiteMeshVertexFinset (actualMeshFacetTriple (actualOriginalPlaneMesh (o:=o) hX)) :=
  fun _ hq=>(Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1

theorem actualRegionalMesh_aux_edges_subset (hX : UnitSeparated X)
    [Fintype (ActualOriginalMeshFacet (o:=o) hX)] (D : ActualAuxDualComponent (o:=o) hX) :
    actualRegionalAuxEdgeFinset hX D⊆
      finiteMeshEdgeFinset (actualMeshFacetTriple (actualOriginalPlaneMesh (o:=o) hX)) :=
  fun _ he=>(Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1

theorem actualRegionalMesh_original_anchor (hX : UnitSeparated X)
    [Fintype (ActualOriginalMeshFacet (o:=o) hX)] (D : ActualAuxDualComponent (o:=o) hX)
    (u : ContactStarVertex X o) :
    contactStarRay u∈finiteMeshVertexFinset (actualMeshFacetTriple (actualOriginalPlaneMesh (o:=o) hX)) ∧
      contactStarRay u∉actualRegionalFreeVertexFinset hX D := by
  obtain ⟨haV,haTrace,haU⟩ := actualMesh_original_contact_zero_anchor hX u
  exact ⟨haV,fun hD=>haU (Finset.mem_filter.mp hD).1⟩

#print axioms actualRegionalMeshFacet_nonempty
#print axioms actualRegionalMesh_free_vertex_facet_component
#print axioms actualRegionalMesh_full_excluded_endpoints
#print axioms actualRegionalMesh_original_anchor
end
end Erdos1084.PaperBCompletion
