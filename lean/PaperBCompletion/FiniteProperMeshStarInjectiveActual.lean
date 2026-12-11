import PaperBCompletion.FiniteProperMeshStarInjective
import PaperBCompletion.ActualMeshAuxEdges
import PaperBCompletion.ActualDartRegionInjectiveMeshOriginalVertices

/-! Actual free-vertex and auxiliary-edge filters, with a zero anchor
DERIVED from one retained original contact. No supplied star injectivity. -/
namespace Erdos1084.PaperBCompletion
open Erdos1084.Chain3D Erdos1084.Chain3D.PaperB Set Classical
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 4096

def actualMeshFreeVertexFinset {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    [Fintype (ActualOriginalMeshFacet (o:=o) hX)] : Finset Pt := by
  classical
  exact (finiteMeshVertexFinset (actualMeshFacetTriple (actualOriginalPlaneMesh (o:=o) hX))).filter
    (fun q=>q∉Subtype.val '' actualSphericalTrace X o)

def actualMeshAuxEdgeFinset {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    [Fintype (ActualOriginalMeshFacet (o:=o) hX)] : Finset (Finset Pt) := by
  classical
  exact (finiteMeshEdgeFinset (actualMeshFacetTriple (actualOriginalPlaneMesh (o:=o) hX))).filter
    (actualMeshAuxEdge X o)

theorem actualMesh_free_vertex_excluded_edge {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    [Fintype (ActualOriginalMeshFacet (o:=o) hX)] (e : Finset Pt)
    (he : e∈finiteMeshEdgeFinset (actualMeshFacetTriple (actualOriginalPlaneMesh (o:=o) hX)))
    (hn : e∉actualMeshAuxEdgeFinset (o:=o) hX) :
    ∀q∈e,q∉actualMeshFreeVertexFinset (o:=o) hX := by
  classical
  have hna : ¬actualMeshAuxEdge X o e := by
    intro ha
    exact hn (Finset.mem_filter.mpr ⟨he,ha⟩)
  have H := actualMeshAuxEdge_excluded_endpoints hX e he hna
  intro q hq hU
  exact (Finset.mem_filter.mp hU).2 (H q hq)

/-- Every ORIGINAL contact is retained as an actual mesh vertex and as a
point of the FULL original trace, even when it is isolated in the short graph. -/
theorem actualMesh_original_contact_zero_anchor {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    [Fintype (ActualOriginalMeshFacet (o:=o) hX)] (u : ContactStarVertex X o) :
    contactStarRay u∈finiteMeshVertexFinset (actualMeshFacetTriple (actualOriginalPlaneMesh (o:=o) hX)) ∧
      contactStarRay u∈Subtype.val '' actualSphericalTrace X o ∧
      contactStarRay u∉actualMeshFreeVertexFinset (o:=o) hX := by
  classical
  let C := actualOriginalPlaneMesh (o:=o) hX
  obtain ⟨S,hS,huS⟩ := actualOriginalVertex_constructedMesh_vertex hX u
  let i : ActualOriginalMeshFacet (o:=o) hX := ⟨S,hS⟩
  have hrep := (actualFacetRepresentative_spec S (C.proper S hS)).2
  have hLit : contactStarRay u∈finiteMeshTripleVertices (actualMeshFacetTriple C i) := by
    change contactStarRay u∈actualFacetVertices (actualFacetRepresentative S)
    rw [hrep]
    exact huS
  have hV : contactStarRay u∈finiteMeshVertexFinset (actualMeshFacetTriple C) :=
    (finiteMesh_vertexFinset_mem _ _).mpr ⟨i,hLit⟩
  have htrace : contactStarRay u∈Subtype.val '' actualSphericalTrace X o :=
    ⟨complementaryVertexDirection u,Or.inl ⟨u,rfl⟩,rfl⟩
  exact ⟨hV,htrace,fun hU=>(Finset.mem_filter.mp hU).2 htrace⟩

variable {K : Type*} [Field K] [CharP K 2]

/-- Actual constructed mesh coefficient kernel zero, with all geometric
hypotheses and the zero anchor derived from hX and an ORIGINAL contact u. -/
theorem actualMesh_free_star_coefficients_zero {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    [Fintype (ActualOriginalMeshFacet (o:=o) hX)] (u : ContactStarVertex X o)
    (x : {q:Pt // q∈actualMeshFreeVertexFinset (o:=o) hX}→K)
    (hx : ∀e∈actualMeshAuxEdgeFinset (o:=o) hX,
      (∑v∈e,finiteMeshExtendVertex (actualMeshFreeVertexFinset (o:=o) hX) x v)=0) : x=0 := by
  classical
  let C := actualOriginalPlaneMesh (o:=o) hX
  let T := actualMeshFacetTriple C
  obtain ⟨haV,haTrace,haU⟩ := actualMesh_original_contact_zero_anchor hX u
  exact finiteProperMesh_star_coefficients_zero T (actualMeshFacetTriple_proper C)
    (fun i j hij=>by simpa only [finiteMeshTripleVertices,actualFacetVertices] using actualMeshFacetTriple_distinct C i j hij)
    (actualMeshFacetTriple_conforming C) (actualMeshFacetTriple_sphere_cover C)
    (actualMeshFreeVertexFinset (o:=o) hX) (fun q hq=>(Finset.mem_filter.mp hq).1)
    (actualMeshAuxEdgeFinset (o:=o) hX) (fun e he=>(Finset.mem_filter.mp he).1)
    (actualMesh_free_vertex_excluded_edge hX) (contactStarRay u) haV haU x hx

/-- Default finite enumeration form: no externally supplied mesh or
Fintype datum is needed beyond original hX and one original contact u. -/
theorem actualOriginalPlaneMesh_star_coefficients_zero {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (u : ContactStarVertex X o) :
    letI : Fintype (ActualOriginalMeshFacet (o:=o) hX) := Fintype.ofFinite _
    ∀x : {q:Pt // q∈actualMeshFreeVertexFinset (o:=o) hX}→K,
      (∀e∈actualMeshAuxEdgeFinset (o:=o) hX,
        (∑v∈e,finiteMeshExtendVertex (actualMeshFreeVertexFinset (o:=o) hX) x v)=0) → x=0 := by
  classical
  letI : Fintype (ActualOriginalMeshFacet (o:=o) hX) := Fintype.ofFinite _
  intro x hx
  exact actualMesh_free_star_coefficients_zero hX u x hx

#print axioms actualMesh_original_contact_zero_anchor
#print axioms actualMesh_free_star_coefficients_zero
#print axioms actualOriginalPlaneMesh_star_coefficients_zero
end
end Erdos1084.PaperBCompletion
