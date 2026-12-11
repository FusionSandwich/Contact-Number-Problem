import PaperBCompletion.FiniteProperMeshPrimalConnected
import PaperBCompletion.FiniteProperMeshStarBoundary

/-! Actual endpoint-star kernel triviality with a genuine outside-U anchor.
No star injectivity or graph connectivity premise is supplied. -/
namespace Erdos1084.PaperBCompletion
open Erdos1084.Chain3D Erdos1084.Chain3D.PaperB Set Classical
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 500000
set_option maxRecDepth 4096

variable {K : Type*} [Field K] [CharP K 2]

theorem finiteMesh_charTwo_pair_values_equal (U : Finset Pt) (x : {u:Pt // u∈U}→K)
    (u v : Pt) (huv : u≠v)
    (h : (∑w∈({u,v}:Finset Pt),finiteMeshExtendVertex U x w)=0) :
    finiteMeshExtendVertex U x u=finiteMeshExtendVertex U x v := by
  classical
  have H : finiteMeshExtendVertex U x u+finiteMeshExtendVertex U x v=0 := by simpa [huv] using h
  simpa only [zero_add] using (CharTwo.add_eq_iff_eq_add.mp H)

/-- Kernel zero for the actual vertex-star endpoint equations. All omitted
mesh edges have zero endpoints, and a genuine actual vertex fixes constants. -/
theorem finiteProperMesh_star_coefficients_zero {ι : Type*} [Fintype ι]
    (T : ι → Pt×Pt×Pt)
    (hT : ∀i,ActualProperConeTriangle (T i).1 (T i).2.1 (T i).2.2)
    (hd : ∀i j,i≠j → finiteMeshTripleVertices (T i)≠finiteMeshTripleVertices (T j))
    (hc : ∀i j,ConeTrianglesConforming (T i).1 (T i).2.1 (T i).2.2
      (T j).1 (T j).2.1 (T j).2.2)
    (hcover : (⋃i,sphericalMinorTriangle (T i).1 (T i).2.1 (T i).2.2)=univ)
    (U : Finset Pt) (hU : U⊆finiteMeshVertexFinset T)
    (A : Finset (Finset Pt)) (_hA : A⊆finiteMeshEdgeFinset T)
    (hexcluded : ∀e∈finiteMeshEdgeFinset T,e∉A → ∀v∈e,v∉U)
    (a : Pt) (haV : a∈finiteMeshVertexFinset T) (haU : a∉U)
    (x : {u:Pt // u∈U}→K)
    (hx : ∀e∈A,(∑v∈e,finiteMeshExtendVertex U x v)=0) : x=0 := by
  classical
  let f : FiniteMeshPrimalVertex T → K := fun v=>finiteMeshExtendVertex U x (v:Pt)
  have hE (u v : FiniteMeshPrimalVertex T) (h : (finiteMeshPrimalGraph T).Adj u v) : f u=f v := by
    obtain ⟨huv,he⟩ := (finiteMeshPrimalGraph_adj_iff_edge T u v).mp h
    by_cases heA : ({(u:Pt),(v:Pt)}:Finset Pt)∈A
    · exact finiteMesh_charTwo_pair_values_equal U x (u:Pt) (v:Pt) huv (hx _ heA)
    · have huU := hexcluded _ he heA (u:Pt) (by simp)
      have hvU := hexcluded _ he heA (v:Pt) (by simp)
      change finiteMeshExtendVertex U x (u:Pt)=finiteMeshExtendVertex U x (v:Pt)
      rw [finiteMesh_extend_vertex_outside U x (u:Pt) huU,finiteMesh_extend_vertex_outside U x (v:Pt) hvU]
  have hfA : f (⟨a,haV⟩:FiniteMeshPrimalVertex T)=0 := finiteMesh_extend_vertex_outside U x a haU
  have hall := finiteProperMesh_primal_invariant_zero T hT hd hc hcover f hE ⟨a,haV⟩ hfA
  funext u
  have H := hall ⟨(u:Pt),hU u.property⟩
  change finiteMeshExtendVertex U x (u:Pt)=0 at H
  simp only [finiteMeshExtendVertex,dif_pos u.property] at H
  exact H

#print axioms finiteMesh_charTwo_pair_values_equal
#print axioms finiteProperMesh_star_coefficients_zero
end
end Erdos1084.PaperBCompletion
