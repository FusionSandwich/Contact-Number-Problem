import PaperBCompletion.ActualMeshAuxDual
import PaperBCompletion.FiniteProperMeshVertexLink

/-! All facets at a genuine FREE mesh vertex have the same actual auxiliary
dual component. Generic geometric vertex-link connectivity is instantiated
with the constructed actual mesh; every link edge is auxiliary because its
literal endpoint is free. No dual consistency premise is supplied. -/
namespace Erdos1084.PaperBCompletion
open Set Erdos1084.Chain3D Erdos1084.Chain3D.PaperB
noncomputable section
set_option maxHeartbeats 500000
set_option maxRecDepth 4096

theorem actualAuxDual_same_of_shared_free_vertex {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (i j : ActualOriginalMeshFacet (o:=o) hX) (u : Pt) (hui : u∈i.val) (huj : u∈j.val)
    (hfree : u∉Subtype.val '' actualSphericalTrace X o) :
    (actualAuxDualGraph hX).connectedComponentMk i=(actualAuxDualGraph hX).connectedComponentMk j := by
  classical
  let C := actualOriginalPlaneMesh (o:=o) hX
  letI : Fintype (ActualMeshFacet C) := Fintype.ofFinite _
  let T := actualMeshFacetTriple C
  have hkey (k : ActualMeshFacet C) : finiteMeshTripleVertices (T k)=k.val :=
    (actualFacetRepresentative_spec k.val (C.proper k.val k.property)).2
  have hT (k : ActualMeshFacet C) : ActualProperConeTriangle (T k).1 (T k).2.1 (T k).2.2 :=
    actualMeshFacetTriple_proper C k
  have hd : ∀k l : ActualMeshFacet C,k≠l →finiteMeshTripleVertices (T k)≠finiteMeshTripleVertices (T l) := by
    intro k l hkl
    exact actualMeshFacetTriple_distinct C k l hkl
  have hc : ∀k l : ActualMeshFacet C,ConeTrianglesConforming (T k).1 (T k).2.1 (T k).2.2
      (T l).1 (T l).2.1 (T l).2.2 := actualMeshFacetTriple_conforming C
  have hcov : (⋃k : ActualMeshFacet C,sphericalMinorTriangle (T k).1 (T k).2.1 (T k).2.2)=Set.univ :=
    actualMeshFacetTriple_sphere_cover C
  have hui' : u∈finiteMeshTripleVertices (T i) := by rw [hkey];exact hui
  have huj' : u∈finiteMeshTripleVertices (T j) := by rw [hkey];exact huj
  have H := finiteProperMesh_vertex_link_connected T hT hd hc hcov u ⟨i,hui'⟩ ⟨i,hui'⟩ ⟨j,huj'⟩
  have hstep (k l : FiniteMeshVertexIncident T u) (hkl : finiteMeshVertexLinkRel T u k l) :
      (actualAuxDualGraph hX).connectedComponentMk k.val=(actualAuxDualGraph hX).connectedComponentMk l.val := by
    by_cases he : k.val=l.val
    · rw [he]
    · obtain ⟨v,hvu,hvk,hvl⟩ := hkl
      have huk : u∈k.val.val := by rw [←hkey];exact k.property
      have hul : u∈l.val.val := by rw [←hkey];exact l.property
      have hvk' : v∈k.val.val := by rw [←hkey];exact hvk
      have hvl' : v∈l.val.val := by rw [←hkey];exact hvl
      apply SimpleGraph.ConnectedComponent.sound
      exact (show (actualAuxDualGraph hX).Adj k.val l.val from
        ⟨he,u,v,hvu.symm,huk,hvk',hul,hvl',
          actualAuxMidpointFree_of_free_endpoint hX k.val.val k.val.property u v huk hvk' hvu.symm hfree⟩).reachable
  have hEq (k l : FiniteMeshVertexIncident T u) (Hkl : Relation.EqvGen (finiteMeshVertexLinkRel T u) k l) :
      (actualAuxDualGraph hX).connectedComponentMk k.val=(actualAuxDualGraph hX).connectedComponentMk l.val := by
    induction Hkl with
    | rel k l hkl=>exact hstep k l hkl
    | refl k=>rfl
    | symm k l _ ih=>exact ih.symm
    | trans k l m _ _ ih1 ih2=>exact ih1.trans ih2
  exact hEq _ _ H

#print axioms actualAuxDual_same_of_shared_free_vertex
end
end Erdos1084.PaperBCompletion
