import PaperBCompletion.FiniteProperMeshEdgeCountingCore

/-! True finite double count of actual unordered facet-edge incidences.
Three and two incidences are derived, not supplied counting hypotheses. -/
namespace Erdos1084.PaperBCompletion
open Erdos1084.Chain3D Erdos1084.Chain3D.PaperB Set Classical
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 4096

theorem finiteMesh_unordered_edge_incidence_two {ι : Type*} [Fintype ι]
    (T : ι → Pt×Pt×Pt)
    (hT : ∀i,ActualProperConeTriangle (T i).1 (T i).2.1 (T i).2.2)
    (hd : ∀i j,i≠j → finiteMeshTripleVertices (T i)≠finiteMeshTripleVertices (T j))
    (hc : ∀i j,ConeTrianglesConforming (T i).1 (T i).2.1 (T i).2.2
      (T j).1 (T j).2.1 (T j).2.2)
    (hcover : (⋃i,sphericalMinorTriangle (T i).1 (T i).2.1 (T i).2.2)=univ)
    (e : Finset Pt) (he : e∈finiteMeshEdgeFinset T) :
    (Finset.univ.filter (fun i=>e∈finiteMeshFacetEdges (T i))).card=2 := by
  classical
  obtain ⟨u,v,huv,rfl,huvI⟩ := finiteMesh_edge_endpoints T hT e he
  have hfilter : Finset.univ.filter (fun i=>({u,v}:Finset Pt)∈finiteMeshFacetEdges (T i))=
      Finset.univ.filter (fun i=>u∈finiteMeshTripleVertices (T i) ∧ v∈finiteMeshTripleVertices (T i)) := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    exact finiteMesh_pair_mem_facet_edges (T i) u v huv
  rw [hfilter]
  exact finiteProperMesh_edge_incidence_exact_two T hT hd hc hcover u v huv huvI

/-- Finite incidence summation identity, valid independently of geometry. -/
theorem finiteMesh_edge_incidence_doublecount {ι : Type*} [Fintype ι] (T : ι → Pt×Pt×Pt) :
    (∑i,(finiteMeshFacetEdges (T i)).card)=
      ∑e∈finiteMeshEdgeFinset T,(Finset.univ.filter (fun i=>e∈finiteMeshFacetEdges (T i))).card := by
  classical
  have hsub (i : ι) : finiteMeshFacetEdges (T i)⊆finiteMeshEdgeFinset T := by
    intro e he
    exact (finiteMesh_edgeFinset_mem T e).mpr ⟨i,he⟩
  calc
    _=∑i,∑e∈finiteMeshEdgeFinset T,if e∈finiteMeshFacetEdges (T i) then (1:ℕ) else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      have hfilter : (finiteMeshEdgeFinset T).filter (fun e=>e∈finiteMeshFacetEdges (T i))=
          finiteMeshFacetEdges (T i) := by
        ext e
        simp only [Finset.mem_filter]
        exact ⟨fun h=>h.2,fun h=>⟨hsub i h,h⟩⟩
      rw [←Finset.sum_filter,hfilter]
      simp
    _=∑e∈finiteMeshEdgeFinset T,∑i,if e∈finiteMeshFacetEdges (T i) then (1:ℕ) else 0 := Finset.sum_comm
    _=_ := by
      apply Finset.sum_congr rfl
      intro e _
      rw [←Finset.sum_filter]
      simp

theorem finiteProperMesh_edge_facet_count_nat {ι : Type*} [Fintype ι]
    (T : ι → Pt×Pt×Pt)
    (hT : ∀i,ActualProperConeTriangle (T i).1 (T i).2.1 (T i).2.2)
    (hd : ∀i j,i≠j → finiteMeshTripleVertices (T i)≠finiteMeshTripleVertices (T j))
    (hc : ∀i j,ConeTrianglesConforming (T i).1 (T i).2.1 (T i).2.2
      (T j).1 (T j).2.1 (T j).2.2)
    (hcover : (⋃i,sphericalMinorTriangle (T i).1 (T i).2.1 (T i).2.2)=univ) :
    3*Fintype.card ι=2*(finiteMeshEdgeFinset T).card := by
  classical
  have hL : (∑i,(finiteMeshFacetEdges (T i)).card)=3*Fintype.card ι := by
    calc
      _=∑i,(3:ℕ) := Finset.sum_congr rfl (fun i _=>finiteMesh_facet_edges_card (T i) (hT i))
      _=_ := by simp [Nat.mul_comm]
  have hR : (∑e∈finiteMeshEdgeFinset T,
      (Finset.univ.filter (fun i=>e∈finiteMeshFacetEdges (T i))).card)=2*(finiteMeshEdgeFinset T).card := by
    calc
      _=∑e∈finiteMeshEdgeFinset T,(2:ℕ) := Finset.sum_congr rfl
        (fun e he=>finiteMesh_unordered_edge_incidence_two T hT hd hc hcover e he)
      _=_ := by simp [Nat.mul_comm]
  exact hL.symm.trans ((finiteMesh_edge_incidence_doublecount T).trans hR)

theorem finiteProperMesh_edge_facet_count {ι : Type*} [Fintype ι]
    (T : ι → Pt×Pt×Pt)
    (hT : ∀i,ActualProperConeTriangle (T i).1 (T i).2.1 (T i).2.2)
    (hd : ∀i j,i≠j → finiteMeshTripleVertices (T i)≠finiteMeshTripleVertices (T j))
    (hc : ∀i j,ConeTrianglesConforming (T i).1 (T i).2.1 (T i).2.2
      (T j).1 (T j).2.1 (T j).2.2)
    (hcover : (⋃i,sphericalMinorTriangle (T i).1 (T i).2.1 (T i).2.2)=univ) :
    (3:ℝ)*(Fintype.card ι:ℝ)=2*((finiteMeshEdgeFinset T).card:ℝ) := by
  have H := congrArg (fun n:ℕ=>(n:ℝ)) (finiteProperMesh_edge_facet_count_nat T hT hd hc hcover)
  simpa only [Nat.cast_mul,Nat.cast_ofNat] using H

#print axioms finiteMesh_unordered_edge_incidence_two
#print axioms finiteMesh_edge_incidence_doublecount
#print axioms finiteProperMesh_edge_facet_count_nat
#print axioms finiteProperMesh_edge_facet_count
end
end Erdos1084.PaperBCompletion
