import PaperBCompletion.FiniteProperMeshEdgeCounting

/-! Construct the TWO actual incident facet endpoints of each unordered
mesh edge. Neither endpoint choice nor exact incidence is a supplied datum. -/
namespace Erdos1084.PaperBCompletion
open Erdos1084.Chain3D Erdos1084.Chain3D.PaperB Set Classical
noncomputable section
set_option maxHeartbeats 500000
variable {ι : Type*} [Fintype ι]

theorem finiteMesh_edge_facet_pair_exists (T : ι→Pt×Pt×Pt)
    (hT : ∀i,ActualProperConeTriangle (T i).1 (T i).2.1 (T i).2.2)
    (hd : ∀i j,i≠j → finiteMeshTripleVertices (T i)≠finiteMeshTripleVertices (T j))
    (hc : ∀i j,ConeTrianglesConforming (T i).1 (T i).2.1 (T i).2.2
      (T j).1 (T j).2.1 (T j).2.2)
    (hcover : (⋃i,sphericalMinorTriangle (T i).1 (T i).2.1 (T i).2.2)=univ)
    (e : Finset Pt) (he : e∈finiteMeshEdgeFinset T) :
    ∃i j,i≠j ∧ ∀k,e∈finiteMeshFacetEdges (T k) ↔ k=i ∨ k=j := by
  classical
  have H := finiteMesh_unordered_edge_incidence_two T hT hd hc hcover e he
  obtain ⟨i,j,hij,hset⟩ := Finset.card_eq_two.mp H
  refine ⟨i,j,hij,?_⟩
  intro k
  have Hk := Finset.ext_iff.mp hset k
  simpa only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,Finset.mem_singleton] using Hk

def finiteMeshDualEdgePair (T : ι→Pt×Pt×Pt)
    (hT : ∀i,ActualProperConeTriangle (T i).1 (T i).2.1 (T i).2.2)
    (hd : ∀i j,i≠j → finiteMeshTripleVertices (T i)≠finiteMeshTripleVertices (T j))
    (hc : ∀i j,ConeTrianglesConforming (T i).1 (T i).2.1 (T i).2.2
      (T j).1 (T j).2.1 (T j).2.2)
    (hcover : (⋃i,sphericalMinorTriangle (T i).1 (T i).2.1 (T i).2.2)=univ)
    (e : Finset Pt) (he : e∈finiteMeshEdgeFinset T) : ι×ι :=
  let H := finiteMesh_edge_facet_pair_exists T hT hd hc hcover e he
  (Classical.choose H,Classical.choose (Classical.choose_spec H))

theorem finiteMeshDualEdgePair_spec (T : ι→Pt×Pt×Pt)
    (hT : ∀i,ActualProperConeTriangle (T i).1 (T i).2.1 (T i).2.2)
    (hd : ∀i j,i≠j → finiteMeshTripleVertices (T i)≠finiteMeshTripleVertices (T j))
    (hc : ∀i j,ConeTrianglesConforming (T i).1 (T i).2.1 (T i).2.2
      (T j).1 (T j).2.1 (T j).2.2)
    (hcover : (⋃i,sphericalMinorTriangle (T i).1 (T i).2.1 (T i).2.2)=univ)
    (e : Finset Pt) (he : e∈finiteMeshEdgeFinset T) :
    let p := finiteMeshDualEdgePair T hT hd hc hcover e he
    p.1≠p.2 ∧ ∀k,e∈finiteMeshFacetEdges (T k) ↔ k=p.1 ∨ k=p.2 := by
  exact Classical.choose_spec (Classical.choose_spec (finiteMesh_edge_facet_pair_exists T hT hd hc hcover e he))

#print axioms finiteMesh_edge_facet_pair_exists
#print axioms finiteMeshDualEdgePair_spec
end
end Erdos1084.PaperBCompletion
