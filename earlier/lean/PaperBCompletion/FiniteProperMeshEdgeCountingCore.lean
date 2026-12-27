import PaperBCompletion.FiniteProperMeshEdgeUniqueness

/-! Literal unordered finite mesh edges; all three facet edges and their
endpoint incidences are derived from the original proper triples. -/
namespace Erdos1084.PaperBCompletion
open Erdos1084.Chain3D Erdos1084.Chain3D.PaperB Set Classical
noncomputable section
set_option maxHeartbeats 500000
set_option maxRecDepth 4096

def finiteMeshFacetEdges (t : Pt×Pt×Pt) : Finset (Finset Pt) := by
  classical
  exact {{t.1,t.2.1},{t.1,t.2.2},{t.2.1,t.2.2}}

def finiteMeshEdgeFinset {ι : Type*} [Fintype ι] (T : ι → Pt×Pt×Pt) : Finset (Finset Pt) := by
  classical
  exact Finset.univ.biUnion (fun i=>finiteMeshFacetEdges (T i))

theorem finiteMesh_pair_swap (u v : Pt) : ({u,v}:Finset Pt)={v,u} := by
  classical
  ext p
  simp only [Finset.mem_insert,Finset.mem_singleton]
  tauto

theorem finiteMesh_facet_edges_card (t : Pt×Pt×Pt)
    (h : ActualProperConeTriangle t.1 t.2.1 t.2.2) : (finiteMeshFacetEdges t).card=3 := by
  classical
  rcases t with ⟨a,b,c⟩
  obtain ⟨hab,hac,hbc⟩ := properSplit_literal_distinct a b c h.independent
  have h12 : ({a,b}:Finset Pt)≠{a,c} := by
    intro he
    have H : b∈({a,b}:Finset Pt) := by simp
    rw [he] at H
    simpa [Ne.symm hab,hbc] using H
  have h13 : ({a,b}:Finset Pt)≠{b,c} := by
    intro he
    have H : a∈({a,b}:Finset Pt) := by simp
    rw [he] at H
    simpa [hab,hac] using H
  have h23 : ({a,c}:Finset Pt)≠{b,c} := by
    intro he
    have H : a∈({a,c}:Finset Pt) := by simp
    rw [he] at H
    simpa [hab,hac] using H
  simp [finiteMeshFacetEdges,h12,h13,h23]

theorem finiteMesh_pair_mem_facet_edges (t : Pt×Pt×Pt) (u v : Pt) (hne : u≠v) :
    ({u,v}:Finset Pt)∈finiteMeshFacetEdges t ↔
      u∈finiteMeshTripleVertices t ∧ v∈finiteMeshTripleVertices t := by
  classical
  rcases t with ⟨a,b,c⟩
  constructor
  · intro he
    have H (x y : Pt) (he : ({u,v}:Finset Pt)={x,y})
        (hx : x∈({a,b,c}:Set Pt)) (hy : y∈({a,b,c}:Set Pt)) :
        u∈finiteMeshTripleVertices (a,b,c) ∧ v∈finiteMeshTripleVertices (a,b,c) := by
      have hp (q : Pt) (hq : q∈({u,v}:Finset Pt)) : q∈({a,b,c}:Set Pt) := by
        rw [he] at hq
        simp only [Finset.mem_insert,Finset.mem_singleton] at hq
        rcases hq with rfl|rfl
        · exact hx
        · exact hy
      exact ⟨hp u (by simp),hp v (by simp)⟩
    simp only [finiteMeshFacetEdges,Finset.mem_insert,Finset.mem_singleton] at he
    rcases he with he|he|he
    · exact H a b he (by simp) (by simp)
    · exact H a c he (by simp) (by simp)
    · exact H b c he (by simp) (by simp)
  · rintro ⟨hu,hv⟩
    change u∈({a,b,c}:Set Pt) at hu
    change v∈({a,b,c}:Set Pt) at hv
    rcases hu with hu|hu|hu <;> rcases hv with hv|hv|hv <;> subst u <;> subst v
    · exact (hne rfl).elim
    · simp [finiteMeshFacetEdges]
    · simp [finiteMeshFacetEdges]
    · rw [finiteMesh_pair_swap b a]
      simp [finiteMeshFacetEdges]
    · exact (hne rfl).elim
    · simp [finiteMeshFacetEdges]
    · rw [finiteMesh_pair_swap c a]
      simp [finiteMeshFacetEdges]
    · rw [finiteMesh_pair_swap c b]
      simp [finiteMeshFacetEdges]
    · exact (hne rfl).elim

theorem finiteMesh_edgeFinset_mem {ι : Type*} [Fintype ι] (T : ι → Pt×Pt×Pt) (e : Finset Pt) :
    e∈finiteMeshEdgeFinset T ↔ ∃i,e∈finiteMeshFacetEdges (T i) := by
  classical
  simp [finiteMeshEdgeFinset]

theorem finiteMesh_edge_endpoints {ι : Type*} [Fintype ι] (T : ι → Pt×Pt×Pt)
    (hT : ∀i,ActualProperConeTriangle (T i).1 (T i).2.1 (T i).2.2)
    (e : Finset Pt) (he : e∈finiteMeshEdgeFinset T) :
    ∃u v : Pt,u≠v ∧ e={u,v} ∧ ∃i,u∈finiteMeshTripleVertices (T i) ∧ v∈finiteMeshTripleVertices (T i) := by
  classical
  obtain ⟨i,hi⟩ := (finiteMesh_edgeFinset_mem T e).mp he
  obtain ⟨hab,hac,hbc⟩ := properSplit_literal_distinct (T i).1 (T i).2.1 (T i).2.2 (hT i).independent
  simp only [finiteMeshFacetEdges,Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with hi|hi|hi
  · exact ⟨(T i).1,(T i).2.1,hab,hi,i,by simp [finiteMeshTripleVertices],by simp [finiteMeshTripleVertices]⟩
  · exact ⟨(T i).1,(T i).2.2,hac,hi,i,by simp [finiteMeshTripleVertices],by simp [finiteMeshTripleVertices]⟩
  · exact ⟨(T i).2.1,(T i).2.2,hbc,hi,i,by simp [finiteMeshTripleVertices],by simp [finiteMeshTripleVertices]⟩

#print axioms finiteMesh_facet_edges_card
#print axioms finiteMesh_pair_mem_facet_edges
#print axioms finiteMesh_edge_endpoints
end
end Erdos1084.PaperBCompletion
