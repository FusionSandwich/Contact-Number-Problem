import PaperBCompletion.ActualTraceSubdivisionVertexParts
import PaperBCompletion.ActualTraceSubdivisionEdgeParts
import PaperBCompletion.FiniteProperMeshStarInjectiveActual

/-! Exact subdivision balance for the FULL original trace. Each original
unordered edge contributes once; isolated original vertices also contribute
once. No subdivision, Euler, or original-face realization premise is used. -/
namespace Erdos1084.PaperBCompletion
open Set Erdos1084.Chain3D Erdos1084.Chain3D.PaperB Classical
open scoped BigOperators
noncomputable section

theorem actualSubdivisionMeshVertices_eq {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    [Fintype (ActualOriginalMeshFacet (o:=o) hX)] :
    actualSubdivisionMeshVertices (o:=o) hX=
      finiteMeshVertexFinset (actualMeshFacetTriple (actualOriginalPlaneMesh (o:=o) hX)) := by
  exact congrArg (fun I : Fintype (ActualOriginalMeshFacet (o:=o) hX) =>
    @finiteMeshVertexFinset _ I (actualMeshFacetTriple (actualOriginalPlaneMesh (o:=o) hX)))
      (Subsingleton.elim _ _)

theorem actualSubdivisionMeshEdges_eq {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    [Fintype (ActualOriginalMeshFacet (o:=o) hX)] :
    actualSubdivisionMeshEdges (o:=o) hX=
      finiteMeshEdgeFinset (actualMeshFacetTriple (actualOriginalPlaneMesh (o:=o) hX)) := by
  exact congrArg (fun I : Fintype (ActualOriginalMeshFacet (o:=o) hX) =>
    @finiteMeshEdgeFinset _ I (actualMeshFacetTriple (actualOriginalPlaneMesh (o:=o) hX)))
      (Subsingleton.elim _ _)

theorem actualTraceMeshVertices_eq_sdiff {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    [Fintype (ActualOriginalMeshFacet (o:=o) hX)] :
    actualTraceMeshVertices (o:=o) hX=
      finiteMeshVertexFinset (actualMeshFacetTriple (actualOriginalPlaneMesh (o:=o) hX)) \
        actualMeshFreeVertexFinset (o:=o) hX := by
  unfold actualTraceMeshVertices
  rw [actualSubdivisionMeshVertices_eq]
  ext p
  simp only [actualMeshFreeVertexFinset,Finset.mem_filter,Finset.mem_sdiff]
  tauto

theorem actualTraceMeshEdges_eq_sdiff {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    [Fintype (ActualOriginalMeshFacet (o:=o) hX)] :
    actualTraceMeshEdges (o:=o) hX=
      finiteMeshEdgeFinset (actualMeshFacetTriple (actualOriginalPlaneMesh (o:=o) hX)) \
        actualMeshAuxEdgeFinset (o:=o) hX := by
  unfold actualTraceMeshEdges
  rw [actualSubdivisionMeshEdges_eq]
  ext e
  simp only [actualMeshAuxEdgeFinset,Finset.mem_filter,Finset.mem_sdiff]
  tauto

theorem actual_trace_subdivision_filter_balance {X : Finset Pt} {o : Pt} (hX : UnitSeparated X) :
    (actualTraceMeshEdges (o:=o) hX).card+Fintype.card (ContactStarVertex X o)=
      (contactShortGraph X o).edgeFinset.card+(actualTraceMeshVertices (o:=o) hX).card := by
  rw [actualTraceMeshEdges_card,actualTraceMeshVertices_card]
  have H : (∑e : ActualSubdivisionOriginalEdge X o,
      (actualArcMeshEdges hX (actualSubdivisionOriginalDart e)).card)=
      (∑e : ActualSubdivisionOriginalEdge X o,
        (actualArcStrictMeshVertices hX (actualSubdivisionOriginalDart e)).card)+
      Fintype.card (ActualSubdivisionOriginalEdge X o) := by
    simp_rw [actualArcMeshEdges_strict_card]
    rw [Finset.sum_add_distrib]
    simp
  rw [H,actualSubdivisionOriginalEdge_card]
  omega

theorem actual_trace_subdivision_balance {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    [Fintype (ActualOriginalMeshFacet (o:=o) hX)] :
    (finiteMeshEdgeFinset (actualMeshFacetTriple (actualOriginalPlaneMesh (o:=o) hX)) \
        actualMeshAuxEdgeFinset (o:=o) hX).card+Fintype.card (ContactStarVertex X o)=
      (contactShortGraph X o).edgeFinset.card+
      (finiteMeshVertexFinset (actualMeshFacetTriple (actualOriginalPlaneMesh (o:=o) hX)) \
        actualMeshFreeVertexFinset (o:=o) hX).card := by
  rw [←actualTraceMeshEdges_eq_sdiff,←actualTraceMeshVertices_eq_sdiff]
  exact actual_trace_subdivision_filter_balance hX

#print axioms actualSubdivisionMeshVertices_eq
#print axioms actualSubdivisionMeshEdges_eq
#print axioms actualTraceMeshVertices_eq_sdiff
#print axioms actualTraceMeshEdges_eq_sdiff
#print axioms actual_trace_subdivision_filter_balance
#print axioms actual_trace_subdivision_balance
end
end Erdos1084.PaperBCompletion
