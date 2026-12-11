import PaperBCompletion.ActualRegionalMeshConnected
import PaperBCompletion.FiniteProperMeshLocalRank
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod

/-! Actual regional chi<=1 from DERIVED full-primal star independence,
local triangle cycles and a proved single local endpoint component. -/
namespace Erdos1084.PaperBCompletion
open Erdos1084.Chain3D Erdos1084.Chain3D.PaperB Set Classical
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
variable {X : Finset Pt} {o : Pt}

/-- Subtraction-free actual regional Euler upper inequality. It does NOT
assume a disk, local sphere cover, regional Euler or Gauss-Bonnet premise. -/
theorem actualRegionalMesh_chi_le_one (hX : UnitSeparated X)
    [Fintype (ActualOriginalMeshFacet (o:=o) hX)] (u : ContactStarVertex X o)
    (D : ActualAuxDualComponent (o:=o) hX) :
    Fintype.card (ActualRegionalMeshFacet hX D)+(actualRegionalFreeVertexFinset hX D).card≤
      (actualRegionalAuxEdgeFinset hX D).card+1 := by
  classical
  let C := actualOriginalPlaneMesh (o:=o) hX
  let T := actualMeshFacetTriple C
  let U := actualRegionalFreeVertexFinset hX D
  let A := actualRegionalAuxEdgeFinset hX D
  let R := actualRegionalMeshTriple hX D
  obtain ⟨haV,haU⟩ := actualRegionalMesh_original_anchor hX D u
  have H := finiteProperMesh_local_auxiliary_component_rank (K:=ZMod 2) T
    (actualMeshFacetTriple_proper C)
    (fun i j hij=>by simpa only [finiteMeshTripleVertices,actualFacetVertices] using actualMeshFacetTriple_distinct C i j hij)
    (actualMeshFacetTriple_conforming C) (actualMeshFacetTriple_sphere_cover C)
    U (actualRegionalMesh_free_vertices_subset hX D)
    A (actualRegionalMesh_aux_edges_subset hX D)
    (actualRegionalMesh_full_excluded_endpoints hX D) (contactStarRay u) haV haU
    R (actualRegionalMeshTriple_proper hX D)
    (actualRegionalMeshEdgeSource hX D) (actualRegionalMeshEdgeTarget hX D)
    (fun e=>(actualRegionalMeshEdgePair_spec hX D e).1)
    (fun e i=>(actualRegionalMeshEdgePair_spec hX D e).2 i)
    (fun j e he hn=>actualRegionalMesh_full_excluded_endpoints hX D e
      ((finiteMesh_edgeFinset_mem T e).mpr ⟨j.val,he⟩) hn)
  rw [actualRegionalMesh_endpoint_component_card hX D] at H
  exact H

/-- Real-valued chi form, casting BEFORE subtraction. -/
theorem actualRegionalMesh_chi_real_le_one (hX : UnitSeparated X)
    [Fintype (ActualOriginalMeshFacet (o:=o) hX)] (u : ContactStarVertex X o)
    (D : ActualAuxDualComponent (o:=o) hX) :
    (Fintype.card (ActualRegionalMeshFacet hX D):ℝ)-
      ((actualRegionalAuxEdgeFinset hX D).card:ℝ)+((actualRegionalFreeVertexFinset hX D).card:ℝ)≤1 := by
  have H := actualRegionalMesh_chi_le_one hX u D
  have HR : (Fintype.card (ActualRegionalMeshFacet hX D):ℝ)+
      ((actualRegionalFreeVertexFinset hX D).card:ℝ)≤((actualRegionalAuxEdgeFinset hX D).card:ℝ)+1 := by
    exact_mod_cast H
  linarith only [HR]

theorem actualOriginalPlaneMesh_regional_chi_le_one (hX : UnitSeparated X) (u : ContactStarVertex X o) :
    letI : Fintype (ActualOriginalMeshFacet (o:=o) hX) := Fintype.ofFinite _
    ∀D : ActualAuxDualComponent (o:=o) hX,
      Fintype.card (ActualRegionalMeshFacet hX D)+(actualRegionalFreeVertexFinset hX D).card≤
        (actualRegionalAuxEdgeFinset hX D).card+1 := by
  classical
  letI : Fintype (ActualOriginalMeshFacet (o:=o) hX) := Fintype.ofFinite _
  intro D
  exact actualRegionalMesh_chi_le_one hX u D

#print axioms actualRegionalMesh_chi_le_one
#print axioms actualRegionalMesh_chi_real_le_one
#print axioms actualOriginalPlaneMesh_regional_chi_le_one
end
end Erdos1084.PaperBCompletion
