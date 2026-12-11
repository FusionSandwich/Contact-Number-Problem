import PaperBCompletion.FiniteProperMeshAuxiliaryRank

/-! A local dual rank bound whose star independence is derived on the
ACTUAL full primal mesh. The selected facet family need not cover S^2;
no disk or regional Euler premise is introduced. -/
namespace Erdos1084.PaperBCompletion
open Erdos1084.Chain3D Erdos1084.Chain3D.PaperB Set Classical
noncomputable section
set_option maxHeartbeats 600000
variable {K : Type*} [Field K] [CharP K 2]

theorem finiteProperMesh_star_functional_injective {ι : Type*} [Fintype ι]
    (T : ι→Pt×Pt×Pt)
    (hT : ∀i,ActualProperConeTriangle (T i).1 (T i).2.1 (T i).2.2)
    (hd : ∀i j,i≠j → finiteMeshTripleVertices (T i)≠finiteMeshTripleVertices (T j))
    (hc : ∀i j,ConeTrianglesConforming (T i).1 (T i).2.1 (T i).2.2
      (T j).1 (T j).2.1 (T j).2.2)
    (hcover : (⋃i,sphericalMinorTriangle (T i).1 (T i).2.1 (T i).2.2)=univ)
    (U : Finset Pt) (hU : U⊆finiteMeshVertexFinset T)
    (A : Finset (Finset Pt)) (hA : A⊆finiteMeshEdgeFinset T)
    (hexcluded : ∀e∈finiteMeshEdgeFinset T,e∉A → ∀v∈e,v∉U)
    (a : Pt) (haV : a∈finiteMeshVertexFinset T) (haU : a∉U) :
    Function.Injective (finiteMeshStarFunctional (K:=K) U A) := by
  apply LinearMap.ker_eq_bot.mp
  apply (Submodule.eq_bot_iff _).mpr
  intro x hx
  change finiteMeshStarFunctional U A x=0 at hx
  exact finiteProperMesh_star_coefficients_zero T hT hd hc hcover U hU A hA
    hexcluded a haV haU x ((finiteMeshStarFunctional_eq_zero_iff U A x).mp hx)

/-- The full primal mesh supplies independence; ACTUAL local triangles
supply the cycle identity. Consequently no local sphere-cover is required. -/
theorem finiteProperMesh_local_auxiliary_component_rank
    (K : Type*) [Field K] [CharP K 2] {ι J : Type*} [Fintype ι] [Fintype J]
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
    (R : J→Pt×Pt×Pt)
    (hR : ∀j,ActualProperConeTriangle (R j).1 (R j).2.1 (R j).2.2)
    (s t : {e // e∈A}→J) (hne : ∀e,s e≠t e)
    (hinc : ∀e j,e.val∈finiteMeshFacetEdges (R j) ↔ j=s e ∨ j=t e)
    (hlocal : ∀j e,e∈finiteMeshFacetEdges (R j) → e∉A → ∀v∈e,v∉U) :
    Fintype.card J+U.card≤A.card+Fintype.card (FiniteEdgeComponent s t) := by
  let S := finiteMeshStarFunctional (K:=K) U A
  have hS : Function.Injective S := finiteProperMesh_star_functional_injective T hT hd hc hcover
    U hU A hA hexcluded a haV haU
  have hcycle : (finiteEdgeCoboundary (K:=K) s t).dualMap.comp S=0 :=
    finiteMeshStarFunctional_cycle R hR U A s t hne hinc hlocal
  have H := finiteEdge_component_rank_lower_bound (K:=K) s t S hS hcycle
  simpa only [Fintype.card_coe] using H

#print axioms finiteProperMesh_star_functional_injective
#print axioms finiteProperMesh_local_auxiliary_component_rank
end
end Erdos1084.PaperBCompletion
