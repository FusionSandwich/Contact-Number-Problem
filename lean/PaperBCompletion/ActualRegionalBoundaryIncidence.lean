import PaperBCompletion.ActualRegionalMeshEndpoints
import PaperBCompletion.ActualTraceSubdivisionMain

/-! Literal trace-edge/facet occurrences. A bridge whose two facets lie
in the same actual component is counted twice; no boundary simplification. -/
namespace Erdos1084.PaperBCompletion
open Erdos1084.Chain3D Erdos1084.Chain3D.PaperB Set Classical
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
variable {X : Finset Pt} {o : Pt}

def actualRegionalBoundaryIncidence (hX : UnitSeparated X)
    [Fintype (ActualOriginalMeshFacet (o:=o) hX)] (D : ActualAuxDualComponent (o:=o) hX) : ℕ :=
  ∑i : ActualRegionalMeshFacet hX D,
    ((finiteMeshFacetEdges (actualRegionalMeshTriple hX D i)).filter
      (fun e=>¬actualMeshAuxEdge X o e)).card

theorem actualRegional_local_aux_iff (hX : UnitSeparated X)
    [Fintype (ActualOriginalMeshFacet (o:=o) hX)] (D : ActualAuxDualComponent (o:=o) hX)
    (i : ActualRegionalMeshFacet hX D) (e : Finset Pt)
    (he : e∈finiteMeshFacetEdges (actualRegionalMeshTriple hX D i)) :
    e∈actualRegionalAuxEdgeFinset hX D ↔ actualMeshAuxEdge X o e := by
  constructor
  · intro h
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2
  · intro h
    apply actualRegionalMesh_aux_edge_mem_of_facet hX D e _ i he
    exact Finset.mem_filter.mpr ⟨(finiteMesh_edgeFinset_mem _ e).mpr ⟨i.val,he⟩,h⟩

theorem actualRegional_boundary_edges_eq_sdiff (hX : UnitSeparated X)
    [Fintype (ActualOriginalMeshFacet (o:=o) hX)] (D : ActualAuxDualComponent (o:=o) hX)
    (i : ActualRegionalMeshFacet hX D) :
    (finiteMeshFacetEdges (actualRegionalMeshTriple hX D i)).filter
      (fun e=>¬actualMeshAuxEdge X o e)=
    finiteMeshFacetEdges (actualRegionalMeshTriple hX D i)\actualRegionalAuxEdgeFinset hX D := by
  classical
  ext e
  simp only [Finset.mem_filter,Finset.mem_sdiff]
  constructor
  · rintro ⟨he,hn⟩
    exact ⟨he,fun h=>hn ((actualRegional_local_aux_iff hX D i e he).mp h)⟩
  · rintro ⟨he,hn⟩
    exact ⟨he,fun h=>hn ((actualRegional_local_aux_iff hX D i e he).mpr h)⟩

theorem actualRegional_boundary_edges_eq_trace_inter (hX : UnitSeparated X)
    [Fintype (ActualOriginalMeshFacet (o:=o) hX)] (D : ActualAuxDualComponent (o:=o) hX)
    (i : ActualRegionalMeshFacet hX D) :
    (finiteMeshFacetEdges (actualRegionalMeshTriple hX D i)).filter
      (fun e=>¬actualMeshAuxEdge X o e)=
    finiteMeshFacetEdges (actualRegionalMeshTriple hX D i)∩actualTraceMeshEdges (o:=o) hX := by
  classical
  rw [actualTraceMeshEdges_eq_sdiff hX]
  ext e
  simp only [Finset.mem_filter,Finset.mem_inter,Finset.mem_sdiff,actualMeshAuxEdgeFinset]
  constructor
  · rintro ⟨he,hn⟩
    exact ⟨he,(finiteMesh_edgeFinset_mem _ e).mpr ⟨i.val,he⟩,fun h=>hn h.2⟩
  · rintro ⟨he,heG,hn⟩
    exact ⟨he,fun h=>hn ⟨heG,h⟩⟩

theorem actualRegionalBoundaryIncidence_eq_trace (hX : UnitSeparated X)
    [Fintype (ActualOriginalMeshFacet (o:=o) hX)] (D : ActualAuxDualComponent (o:=o) hX) :
    actualRegionalBoundaryIncidence hX D=∑i : ActualRegionalMeshFacet hX D,
      (finiteMeshFacetEdges (actualRegionalMeshTriple hX D i)∩actualTraceMeshEdges (o:=o) hX).card := by
  unfold actualRegionalBoundaryIncidence
  simp_rw [actualRegional_boundary_edges_eq_trace_inter hX D]

theorem actualRegional_aux_incidence_two (hX : UnitSeparated X)
    [Fintype (ActualOriginalMeshFacet (o:=o) hX)] (D : ActualAuxDualComponent (o:=o) hX)
    (e : ActualRegionalMeshEdge hX D) :
    (Finset.univ.filter (fun i : ActualRegionalMeshFacet hX D=>
      e.val∈finiteMeshFacetEdges (actualRegionalMeshTriple hX D i))).card=2 := by
  classical
  have H := actualRegionalMeshEdgePair_spec hX D e
  have heq : Finset.univ.filter (fun i : ActualRegionalMeshFacet hX D=>
      e.val∈finiteMeshFacetEdges (actualRegionalMeshTriple hX D i))=
      {actualRegionalMeshEdgeSource hX D e,actualRegionalMeshEdgeTarget hX D e} := by
    ext i
    simpa only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,Finset.mem_singleton]
      using H.2 i
  rw [heq]
  simp [H.1]

theorem actualRegional_internal_edge_doublecount (hX : UnitSeparated X)
    [Fintype (ActualOriginalMeshFacet (o:=o) hX)] (D : ActualAuxDualComponent (o:=o) hX) :
    (∑i : ActualRegionalMeshFacet hX D,
      (finiteMeshFacetEdges (actualRegionalMeshTriple hX D i)∩actualRegionalAuxEdgeFinset hX D).card)=
      2*(actualRegionalAuxEdgeFinset hX D).card := by
  classical
  let A := actualRegionalAuxEdgeFinset hX D
  let R := actualRegionalMeshTriple hX D
  calc
    _=∑i : ActualRegionalMeshFacet hX D,∑e∈A,
        if e∈finiteMeshFacetEdges (R i) then (1:ℕ) else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      have heq : A.filter (fun e=>e∈finiteMeshFacetEdges (R i))=
          finiteMeshFacetEdges (R i)∩A := by
        ext e
        simp only [Finset.mem_filter,Finset.mem_inter]
        exact and_comm
      rw [←Finset.sum_filter,heq]
      simp
      rfl
    _=∑e∈A,∑i : ActualRegionalMeshFacet hX D,
        if e∈finiteMeshFacetEdges (R i) then (1:ℕ) else 0 := Finset.sum_comm
    _=∑e∈A,(2:ℕ) := by
      apply Finset.sum_congr rfl
      intro e he
      rw [←Finset.sum_filter]
      simpa using
        actualRegional_aux_incidence_two hX D ⟨e,he⟩
    _=_ := by simp [A,Nat.mul_comm]

theorem actualRegional_boundary_incidence_count (hX : UnitSeparated X)
    [Fintype (ActualOriginalMeshFacet (o:=o) hX)] (D : ActualAuxDualComponent (o:=o) hX) :
    3*Fintype.card (ActualRegionalMeshFacet hX D)=
      2*(actualRegionalAuxEdgeFinset hX D).card+actualRegionalBoundaryIncidence hX D := by
  classical
  let A := actualRegionalAuxEdgeFinset hX D
  let R := actualRegionalMeshTriple hX D
  have Hpart (i : ActualRegionalMeshFacet hX D) :
      (finiteMeshFacetEdges (R i)∩A).card+
        ((finiteMeshFacetEdges (R i)).filter (fun e=>¬actualMeshAuxEdge X o e)).card=3 := by
    rw [actualRegional_boundary_edges_eq_sdiff hX D i]
    exact (Finset.card_inter_add_card_sdiff (finiteMeshFacetEdges (R i)) A).trans
      (finiteMesh_facet_edges_card (R i) (actualRegionalMeshTriple_proper hX D i))
  have Htotal : (∑i : ActualRegionalMeshFacet hX D,(finiteMeshFacetEdges (R i)∩A).card)+
      actualRegionalBoundaryIncidence hX D=3*Fintype.card (ActualRegionalMeshFacet hX D) := by
    change (∑i : ActualRegionalMeshFacet hX D,(finiteMeshFacetEdges (R i)∩A).card)+
      (∑i : ActualRegionalMeshFacet hX D,
        ((finiteMeshFacetEdges (R i)).filter (fun e=>¬actualMeshAuxEdge X o e)).card)=_
    rw [←Finset.sum_add_distrib]
    calc
      _=∑i : ActualRegionalMeshFacet hX D,(3:ℕ) := Finset.sum_congr rfl (fun i _=>Hpart i)
      _=_ := by simp [Nat.mul_comm]
  rw [actualRegional_internal_edge_doublecount hX D] at Htotal
  exact Htotal.symm

#print axioms actualRegionalBoundaryIncidence_eq_trace
#print axioms actualRegional_local_aux_iff
#print axioms actualRegional_aux_incidence_two
#print axioms actualRegional_boundary_incidence_count
end
end Erdos1084.PaperBCompletion
