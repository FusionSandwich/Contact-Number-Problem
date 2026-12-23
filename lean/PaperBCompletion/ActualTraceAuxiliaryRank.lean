import PaperBCompletion.FiniteProperMeshAuxiliaryRank
import PaperBCompletion.ActualMeshAuxComponents
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod

/-! Concrete actual trace-versus-dual lower count. Every geometric, cycle,
independence and endpoint-component datum comes from the original hX/u. -/
namespace Erdos1084.PaperBCompletion
open Erdos1084.Chain3D Erdos1084.Chain3D.PaperB Set Classical
noncomputable section
set_option maxHeartbeats 600000

theorem actualTrace_auxiliary_dual_component_lower_bound {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) [Fintype (ActualOriginalMeshFacet (o:=o) hX)]
    (u : ContactStarVertex X o) :
    (finiteMeshEdgeFinset (actualMeshFacetTriple (actualOriginalPlaneMesh (o:=o) hX)) \
      actualMeshAuxEdgeFinset (o:=o) hX).card+2≤
    (finiteMeshVertexFinset (actualMeshFacetTriple (actualOriginalPlaneMesh (o:=o) hX)) \
      actualMeshFreeVertexFinset (o:=o) hX).card+Nat.card (ActualAuxDualComponent (o:=o) hX) := by
  classical
  let C := actualOriginalPlaneMesh (o:=o) hX
  let T := actualMeshFacetTriple C
  let U := actualMeshFreeVertexFinset (o:=o) hX
  let A := actualMeshAuxEdgeFinset (o:=o) hX
  obtain ⟨haV,haTrace,haU⟩ := actualMesh_original_contact_zero_anchor hX u
  have H := finiteProperMesh_auxiliary_component_lower_bound (K:=ZMod 2) T
    (actualMeshFacetTriple_proper C)
    (fun i j hij=>by simpa only [finiteMeshTripleVertices,actualFacetVertices] using actualMeshFacetTriple_distinct C i j hij)
    (actualMeshFacetTriple_conforming C) (actualMeshFacetTriple_sphere_cover C)
    U (fun q hq=>(Finset.mem_filter.mp hq).1)
    A (fun e he=>(Finset.mem_filter.mp he).1)
    (actualMesh_free_vertex_excluded_edge hX) (contactStarRay u) haV haU
    (actualAuxMeshEdgeSource (o:=o) hX) (actualAuxMeshEdgeTarget (o:=o) hX)
    (fun e=>(actualAuxMeshEdgePair_spec hX e).1)
    (fun e i=>(actualAuxMeshEdgePair_spec hX e).2 i)
  have HC : Fintype.card (FiniteEdgeComponent (actualAuxMeshEdgeSource (o:=o) hX)
      (actualAuxMeshEdgeTarget (o:=o) hX))=Nat.card (ActualAuxDualComponent (o:=o) hX) := by
    rw [←Nat.card_eq_fintype_card]
    exact actualAuxEndpointComponent_card (o:=o) hX
  rw [HC] at H
  exact H

theorem actualOriginalPlaneMesh_trace_dual_lower_bound {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (u : ContactStarVertex X o) :
    letI : Fintype (ActualOriginalMeshFacet (o:=o) hX) := Fintype.ofFinite _
    (finiteMeshEdgeFinset (actualMeshFacetTriple (actualOriginalPlaneMesh (o:=o) hX)) \
      actualMeshAuxEdgeFinset (o:=o) hX).card+2≤
    (finiteMeshVertexFinset (actualMeshFacetTriple (actualOriginalPlaneMesh (o:=o) hX)) \
      actualMeshFreeVertexFinset (o:=o) hX).card+Nat.card (ActualAuxDualComponent (o:=o) hX) := by
  classical
  letI : Fintype (ActualOriginalMeshFacet (o:=o) hX) := Fintype.ofFinite _
  exact actualTrace_auxiliary_dual_component_lower_bound hX u

#print axioms actualTrace_auxiliary_dual_component_lower_bound
#print axioms actualOriginalPlaneMesh_trace_dual_lower_bound
end
end Erdos1084.PaperBCompletion
