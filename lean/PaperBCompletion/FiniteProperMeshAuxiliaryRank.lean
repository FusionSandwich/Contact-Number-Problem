import PaperBCompletion.FiniteProperMeshStarFunctional
import PaperBCompletion.FiniteProperMeshStarInjective
import PaperBCompletion.FiniteProperMeshEuler

/-! A DERIVED auxiliary-dual component lower bound from actual mesh
geometry, constructed star cycles and connected primal propagation. -/
namespace Erdos1084.PaperBCompletion
open Erdos1084.Chain3D Erdos1084.Chain3D.PaperB Set Classical
noncomputable section
set_option maxHeartbeats 600000
theorem finiteProperMesh_auxiliary_component_rank (K : Type*) [Field K] [CharP K 2]
    {ι : Type*} [Fintype ι]
    (T : ι→Pt×Pt×Pt)
    (hT : ∀i,ActualProperConeTriangle (T i).1 (T i).2.1 (T i).2.2)
    (hd : ∀i j,i≠j → finiteMeshTripleVertices (T i)≠finiteMeshTripleVertices (T j))
    (hc : ∀i j,ConeTrianglesConforming (T i).1 (T i).2.1 (T i).2.2
      (T j).1 (T j).2.1 (T j).2.2)
    (hcover : (⋃i,sphericalMinorTriangle (T i).1 (T i).2.1 (T i).2.2)=univ)
    (U : Finset Pt) (hU : U⊆finiteMeshVertexFinset T)
    (A : Finset (Finset Pt)) (hA : A⊆finiteMeshEdgeFinset T)
    (hexcluded : ∀e∈finiteMeshEdgeFinset T,e∉A → ∀v∈e,v∉U)
    (a : Pt) (haV : a∈finiteMeshVertexFinset T) (haU : a∉U)
    (s t : {e // e∈A}→ι) (hne : ∀e,s e≠t e)
    (hinc : ∀e i,e.val∈finiteMeshFacetEdges (T i) ↔ i=s e ∨ i=t e) :
    Fintype.card ι+U.card≤A.card+Fintype.card (FiniteEdgeComponent s t) := by
  classical
  let S := finiteMeshStarFunctional (K:=K) U A
  have hS : Function.Injective S := by
    apply LinearMap.ker_eq_bot.mp
    apply (Submodule.eq_bot_iff _).mpr
    intro x hx
    change S x=0 at hx
    have H := (finiteMeshStarFunctional_eq_zero_iff U A x).mp hx
    have hx0 := finiteProperMesh_star_coefficients_zero T hT hd hc hcover U hU A hA
      hexcluded a haV haU x H
    exact hx0
  have hcycle : (finiteEdgeCoboundary (K:=K) s t).dualMap.comp S=0 :=
    finiteMeshStarFunctional_cycle T hT U A s t hne hinc
      (fun i e he hn=>hexcluded e ((finiteMesh_edgeFinset_mem T e).mpr ⟨i,he⟩) hn)
  have H := finiteEdge_component_rank_lower_bound (K:=K) s t S hS hcycle
  simpa only [Fintype.card_coe] using H

/-- Subtraction-free trace-complement count. No dual count, cycle,
independence, graph connectedness or Euler premise is supplied. -/
theorem finiteProperMesh_auxiliary_component_lower_bound (K : Type*) [Field K] [CharP K 2]
    {ι : Type*} [Fintype ι]
    (T : ι→Pt×Pt×Pt)
    (hT : ∀i,ActualProperConeTriangle (T i).1 (T i).2.1 (T i).2.2)
    (hd : ∀i j,i≠j → finiteMeshTripleVertices (T i)≠finiteMeshTripleVertices (T j))
    (hc : ∀i j,ConeTrianglesConforming (T i).1 (T i).2.1 (T i).2.2
      (T j).1 (T j).2.1 (T j).2.2)
    (hcover : (⋃i,sphericalMinorTriangle (T i).1 (T i).2.1 (T i).2.2)=univ)
    (U : Finset Pt) (hU : U⊆finiteMeshVertexFinset T)
    (A : Finset (Finset Pt)) (hA : A⊆finiteMeshEdgeFinset T)
    (hexcluded : ∀e∈finiteMeshEdgeFinset T,e∉A → ∀v∈e,v∉U)
    (a : Pt) (haV : a∈finiteMeshVertexFinset T) (haU : a∉U)
    (s t : {e // e∈A}→ι) (hne : ∀e,s e≠t e)
    (hinc : ∀e i,e.val∈finiteMeshFacetEdges (T i) ↔ i=s e ∨ i=t e) :
    (finiteMeshEdgeFinset T \ A).card+2≤
      (finiteMeshVertexFinset T \ U).card+Fintype.card (FiniteEdgeComponent s t) := by
  classical
  have HR := finiteProperMesh_auxiliary_component_rank (K:=K) T hT hd hc hcover U hU A hA
    hexcluded a haV haU s t hne hinc
  have HE := finiteProperMesh_euler T hT hd hc hcover
  have HEnat : (finiteMeshVertexFinset T).card+Fintype.card ι=(finiteMeshEdgeFinset T).card+2 := by
    exact_mod_cast (show ((finiteMeshVertexFinset T).card:ℝ)+(Fintype.card ι:ℝ)=
      ((finiteMeshEdgeFinset T).card:ℝ)+2 by linarith only [HE])
  have HV := Finset.card_sdiff_add_card_eq_card hU
  have HA := Finset.card_sdiff_add_card_eq_card hA
  omega

#print axioms finiteProperMesh_auxiliary_component_rank
#print axioms finiteProperMesh_auxiliary_component_lower_bound
end
end Erdos1084.PaperBCompletion
