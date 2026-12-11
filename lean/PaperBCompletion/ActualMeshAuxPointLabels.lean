import PaperBCompletion.ActualMeshAuxDualVertexLink
import PaperBCompletion.FiniteProperMeshCommonFace

/-! A genuine free sphere point has a unique auxiliary dual component.
The common-face classifier and actual vertex-link theorem prove independence
of the chosen containing facet. No point label or consistency is supplied. -/
namespace Erdos1084.PaperBCompletion
open Set Erdos1084.Chain3D Erdos1084.Chain3D.PaperB
noncomputable section
set_option maxHeartbeats 500000
set_option maxRecDepth 4096

theorem actualAuxDual_same_of_free_common_point {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (i j : ActualOriginalMeshFacet (o:=o) hX) (p : UnitDirections)
    (hpi : (p:Pt)∈actualFacetCone i.val) (hpj : (p:Pt)∈actualFacetCone j.val)
    (hfree : p∉actualSphericalTrace X o) :
    (actualAuxDualGraph hX).connectedComponentMk i=(actualAuxDualGraph hX).connectedComponentMk j := by
  classical
  by_cases hij : i=j
  · rw [hij]
  let C := actualOriginalPlaneMesh (o:=o) hX
  let T := actualMeshFacetTriple C
  have hi := actualFacetRepresentative_spec i.val (C.proper i.val i.property)
  have hj := actualFacetRepresentative_spec j.val (C.proper j.val j.property)
  have H := finiteProperMesh_distinct_common_point (T i).1 (T i).2.1 (T i).2.2
    (T j).1 (T j).2.1 (T j).2.2 (actualMeshFacetTriple_proper C i)
    (actualMeshFacetTriple_proper C j) (actualMeshFacetTriple_distinct C i j hij)
    (actualMeshFacetTriple_conforming C i j) p hpi hpj
  change FiniteMeshPointCommonFace (actualFacetVertices (actualFacetRepresentative i.val))
    (actualFacetVertices (actualFacetRepresentative j.val)) p at H
  rw [hi.2,hj.2] at H
  rcases H with ⟨u,hui,huj,hpu⟩|⟨u,v,huv,hui,huj,hvi,hvj,hparc⟩
  · apply actualAuxDual_same_of_shared_free_vertex hX i j u hui huj
    rintro ⟨q,hq,hqu⟩
    have hqp : q=p := Subtype.ext (hqu.trans hpu.symm)
    exact hfree (hqp ▸ hq)
  · apply SimpleGraph.ConnectedComponent.sound
    exact (actualAuxDual_adj_of_free_edge_point hX i j hij u v huv hui hvi huj hvj p hparc hfree).reachable

theorem actualMeshPointFacet_exists (C : ActualFiniteProperConformingCover) (p : UnitDirections) :
    ∃i : ActualMeshFacet C,(p:Pt)∈actualFacetCone i.val := by
  have H : (p:Pt)∈⋃S∈C.facets,actualFacetCone S := by rw [C.cover];trivial
  obtain ⟨S,H⟩ := Set.mem_iUnion.mp H
  obtain ⟨hS,H⟩ := Set.mem_iUnion.mp H
  exact ⟨⟨S,hS⟩,H⟩

def actualMeshPointFacet (C : ActualFiniteProperConformingCover) (p : UnitDirections) : ActualMeshFacet C :=
  Classical.choose (actualMeshPointFacet_exists C p)

theorem actualMeshPointFacet_contains (C : ActualFiniteProperConformingCover) (p : UnitDirections) :
    (p:Pt)∈actualFacetCone (actualMeshPointFacet C p).val :=
  Classical.choose_spec (actualMeshPointFacet_exists C p)

def actualAuxPointComponent {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (p : UnitDirections) : ActualAuxDualComponent (o:=o) hX :=
  (actualAuxDualGraph hX).connectedComponentMk (actualMeshPointFacet (actualOriginalPlaneMesh (o:=o) hX) p)

theorem actualAuxPointComponent_eq_of_facet {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (p : UnitDirections) (hfree : p∉actualSphericalTrace X o)
    (i : ActualOriginalMeshFacet (o:=o) hX) (hpi : (p:Pt)∈actualFacetCone i.val) :
    actualAuxPointComponent hX p=(actualAuxDualGraph hX).connectedComponentMk i :=
  actualAuxDual_same_of_free_common_point hX _ i p (actualMeshPointFacet_contains _ p) hpi hfree

#print axioms actualAuxDual_same_of_free_common_point
#print axioms actualAuxPointComponent_eq_of_facet
end
end Erdos1084.PaperBCompletion
