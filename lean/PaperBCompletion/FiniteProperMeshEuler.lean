import PaperBCompletion.FiniteProperMeshEdgeCounting
import PaperBCompletion.FiniteProperMeshAngleCounting
import PaperBCompletion.ActualDartRegionInjectiveMeshIteration

/-! Actual Euler identity from measured angle closure and proven edge
incidence, then its constructed original-plane mesh instantiation. -/
namespace Erdos1084.PaperBCompletion
open Erdos1084.Chain3D Erdos1084.Chain3D.PaperB Set Classical
noncomputable section
set_option maxHeartbeats 400000
set_option maxRecDepth 4096

theorem finiteProperMesh_euler {ι : Type*} [Fintype ι] (T : ι → Pt×Pt×Pt)
    (hT : ∀i,ActualProperConeTriangle (T i).1 (T i).2.1 (T i).2.2)
    (hd : ∀i j,i≠j → finiteMeshTripleVertices (T i)≠finiteMeshTripleVertices (T j))
    (hc : ∀i j,ConeTrianglesConforming (T i).1 (T i).2.1 (T i).2.2
      (T j).1 (T j).2.1 (T j).2.2)
    (hcover : (⋃i,sphericalMinorTriangle (T i).1 (T i).2.1 (T i).2.2)=univ) :
    ((finiteMeshVertexFinset T).card:ℝ)-((finiteMeshEdgeFinset T).card:ℝ)+
      (Fintype.card ι:ℝ)=2 := by
  have HV := finiteProperMesh_vertex_facet_count T hT hd hc hcover
  have HE := finiteProperMesh_edge_facet_count T hT hd hc hcover
  linarith only [HV,HE]

/-- The structure's geometric fields instantiate every generic hypothesis;
no Euler datum is a field of ActualFiniteProperConformingCover. -/
theorem actualFiniteProperConformingCover_euler (C : ActualFiniteProperConformingCover) :
    letI : Fintype (ActualMeshFacet C) := Fintype.ofFinite _
    ((finiteMeshVertexFinset (actualMeshFacetTriple C)).card:ℝ)-
      ((finiteMeshEdgeFinset (actualMeshFacetTriple C)).card:ℝ)+
        (Fintype.card (ActualMeshFacet C):ℝ)=2 := by
  classical
  letI : Fintype (ActualMeshFacet C) := Fintype.ofFinite _
  apply finiteProperMesh_euler (actualMeshFacetTriple C) (actualMeshFacetTriple_proper C)
  · intro i j hij
    simpa only [finiteMeshTripleVertices,actualFacetVertices] using actualMeshFacetTriple_distinct C i j hij
  · exact actualMeshFacetTriple_conforming C
  · exact actualMeshFacetTriple_sphere_cover C

/-- Concrete Euler for the mesh CONSTRUCTED from all actual original planes.
The input is only original UnitSeparated X; no mesh/angle/incidence/Euler datum. -/
theorem actualOriginalPlaneMesh_euler {X : Finset Pt} {o : Pt} (hX : UnitSeparated X) :
    let C := actualOriginalPlaneMesh (o:=o) hX
    letI : Fintype (ActualMeshFacet C) := Fintype.ofFinite _
    ((finiteMeshVertexFinset (actualMeshFacetTriple C)).card:ℝ)-
      ((finiteMeshEdgeFinset (actualMeshFacetTriple C)).card:ℝ)+
        (Fintype.card (ActualMeshFacet C):ℝ)=2 := by
  exact actualFiniteProperConformingCover_euler (actualOriginalPlaneMesh (o:=o) hX)

#print axioms finiteProperMesh_euler
#print axioms actualFiniteProperConformingCover_euler
#print axioms actualOriginalPlaneMesh_euler
end
end Erdos1084.PaperBCompletion
