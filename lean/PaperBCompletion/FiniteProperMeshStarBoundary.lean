import PaperBCompletion.FiniteProperMeshEdgeCountingCore
import Mathlib.Algebra.CharP.Two

/-! Actual triangular endpoint-star cancellation in characteristic two.
This supplies the local cycle identity for the finite auxiliary dual count. -/
namespace Erdos1084.PaperBCompletion
open Erdos1084.Chain3D Erdos1084.Chain3D.PaperB Set Classical
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 500000
variable {K : Type*} [Field K] [CharP K 2]

theorem finiteMesh_triangle_endpoint_boundary_zero (t : Pt×Pt×Pt)
    (h : ActualProperConeTriangle t.1 t.2.1 t.2.2) (x : Pt→K) :
    (∑e∈finiteMeshFacetEdges t,∑v∈e,x v)=0 := by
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
  have H : (∑e∈finiteMeshFacetEdges (a,b,c),∑v∈e,x v)=
      (x a+x b)+(x a+x c)+(x b+x c) := by
    simp [finiteMeshFacetEdges,h12,h13,h23,hab,hac,hbc,add_assoc]
  rw [H]
  calc
    _=(x a+x a)+(x b+x b)+(x c+x c) := by ring
    _=0 := by simp only [CharTwo.add_self_eq_zero,add_zero]

/-- The coefficient extension is zero on all vertices outside the actual
free-vertex set, retaining the whole original trace as a zero boundary. -/
def finiteMeshExtendVertex (U : Finset Pt) (x : {u : Pt // u∈U}→K) (v : Pt) : K := by
  classical
  exact if hv : v∈U then x ⟨v,hv⟩ else 0

theorem finiteMesh_extend_vertex_outside (U : Finset Pt) (x : {u : Pt // u∈U}→K)
    (v : Pt) (hv : v∉U) : finiteMeshExtendVertex U x v=0 := by
  simp only [finiteMeshExtendVertex,dif_neg hv]

theorem finiteMesh_excluded_edge_star_zero (U : Finset Pt) (x : {u : Pt // u∈U}→K)
    (e : Finset Pt) (he : ∀v∈e,v∉U) :
    (∑v∈e,finiteMeshExtendVertex U x v)=0 := by
  exact Finset.sum_eq_zero (fun v hv=>finiteMesh_extend_vertex_outside U x v (he v hv))

/-- Removing only edges whose endpoint stars actually vanish preserves
the derived zero boundary of each ORIGINAL proper triangular facet. -/
theorem finiteMesh_auxiliary_face_star_zero (t : Pt×Pt×Pt)
    (h : ActualProperConeTriangle t.1 t.2.1 t.2.2)
    (A : Finset (Finset Pt)) (x : Pt→K)
    (hzero : ∀e∈finiteMeshFacetEdges t,e∉A → (∑v∈e,x v)=0) :
    (∑e∈A,if e∈finiteMeshFacetEdges t then (∑v∈e,x v) else 0)=0 := by
  classical
  let B := A.filter (fun e=>e∈finiteMeshFacetEdges t)
  have hsub : B⊆finiteMeshFacetEdges t := fun e he=>(Finset.mem_filter.mp he).2
  have H : (∑e∈B,∑v∈e,x v)=∑e∈finiteMeshFacetEdges t,∑v∈e,x v := by
    apply Finset.sum_subset hsub
    intro e he hn
    exact hzero e he (by intro heA;exact hn (Finset.mem_filter.mpr ⟨heA,he⟩))
  calc
    _=∑e∈B,∑v∈e,x v := by dsimp only [B];rw [Finset.sum_filter]
    _=∑e∈finiteMeshFacetEdges t,∑v∈e,x v := H
    _=0 := finiteMesh_triangle_endpoint_boundary_zero t h x

#print axioms finiteMesh_triangle_endpoint_boundary_zero
#print axioms finiteMesh_excluded_edge_star_zero
#print axioms finiteMesh_auxiliary_face_star_zero
end
end Erdos1084.PaperBCompletion
