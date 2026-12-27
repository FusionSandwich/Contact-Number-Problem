import PaperBCompletion.FiniteProperMeshStarBoundary
import PaperBCompletion.FiniteDualComponentRank

/-! Derived characteristic-two auxiliary star-cycle annihilation. The
edge/facet endpoint incidence is exact finite data to be supplied by the
already proved actual two-facet incidence, not a topological cycle premise. -/
namespace Erdos1084.PaperBCompletion
open Erdos1084.Chain3D Erdos1084.Chain3D.PaperB Set Classical
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 600000
variable {K : Type*} [Field K] [CharP K 2]

theorem finiteMesh_dual_endpoint_sum {ι : Type*} [Fintype ι]
    (T : ι→Pt×Pt×Pt) (A : Finset (Finset Pt)) (s t : {e // e∈A}→ι)
    (hne : ∀e,s e≠t e)
    (hinc : ∀e i,e.val∈finiteMeshFacetEdges (T i) ↔ i=s e ∨ i=t e)
    (e : {e // e∈A}) (c : K) (g : ι→K) :
    c*(g (t e)-g (s e))=∑i,if e.val∈finiteMeshFacetEdges (T i) then c*g i else 0 := by
  classical
  have H : (∑i,if e.val∈finiteMeshFacetEdges (T i) then c*g i else 0)=
      c*g (s e)+c*g (t e) := by
    simp_rw [hinc e]
    have hi (i : ι) : (if i=s e ∨ i=t e then c*g i else 0)=
        (if i=s e then c*g i else 0)+(if i=t e then c*g i else 0) := by
      by_cases h1 : i=s e <;> by_cases h2 : i=t e
      · exact False.elim (hne e (h1.symm.trans h2))
      · simp only [h1,h2,hne e,Ne.symm (hne e),or_true,true_or,if_true,if_false,add_zero]
      · simp only [h1,h2,hne e,Ne.symm (hne e),or_true,true_or,if_true,if_false,zero_add]
      · simp only [h1,h2,or_false,false_or,if_false,zero_add]
    simp_rw [hi]
    rw [Finset.sum_add_distrib]
    simp
  rw [H,CharTwo.sub_eq_add]
  ring

theorem finiteMesh_auxiliary_star_annihilates_coboundary {ι : Type*} [Fintype ι]
    (T : ι→Pt×Pt×Pt)
    (hT : ∀i,ActualProperConeTriangle (T i).1 (T i).2.1 (T i).2.2)
    (A : Finset (Finset Pt)) (s t : {e // e∈A}→ι)
    (hne : ∀e,s e≠t e)
    (hinc : ∀e i,e.val∈finiteMeshFacetEdges (T i) ↔ i=s e ∨ i=t e)
    (x : Pt→K)
    (hzero : ∀i e,e∈finiteMeshFacetEdges (T i) → e∉A → (∑v∈e,x v)=0)
    (g : ι→K) :
    (∑e : {e // e∈A},(∑v∈e.val,x v)*(g (t e)-g (s e)))=0 := by
  classical
  calc
    _=∑e : {e // e∈A},∑i,if e.val∈finiteMeshFacetEdges (T i) then (∑v∈e.val,x v)*g i else 0 :=
      Finset.sum_congr rfl (fun e _=>finiteMesh_dual_endpoint_sum T A s t hne hinc e _ g)
    _=∑i,∑e : {e // e∈A},if e.val∈finiteMeshFacetEdges (T i) then (∑v∈e.val,x v)*g i else 0 :=
      Finset.sum_comm
    _=∑i,(∑e∈A,if e∈finiteMeshFacetEdges (T i) then (∑v∈e,x v) else 0)*g i := by
      apply Finset.sum_congr rfl
      intro i _
      have HC := Finset.sum_coe_sort A (fun e : Finset Pt=>
        if e∈finiteMeshFacetEdges (T i) then (∑v∈e,x v)*g i else (0:K))
      rw [HC,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro e he
      split_ifs <;> simp only [zero_mul]
    _=0 := Finset.sum_eq_zero (fun i _=>by
      rw [finiteMesh_auxiliary_face_star_zero (T i) (hT i) A x (hzero i),zero_mul])

#print axioms finiteMesh_dual_endpoint_sum
#print axioms finiteMesh_auxiliary_star_annihilates_coboundary
end
end Erdos1084.PaperBCompletion
