import PaperBCompletion.FiniteProperMeshStarCycles

/-! The actual auxiliary endpoint-star linear functional and its DERIVED
dual-coboundary cycle identity. Independence is a separate geometric lemma. -/
namespace Erdos1084.PaperBCompletion
open Erdos1084.Chain3D Erdos1084.Chain3D.PaperB Set Classical
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 600000
variable {K : Type*} [Field K] [CharP K 2]

theorem finiteMesh_extend_vertex_add (U : Finset Pt) (x y : {u : Pt // u∈U}→K) (v : Pt) :
    finiteMeshExtendVertex U (x+y) v=finiteMeshExtendVertex U x v+finiteMeshExtendVertex U y v := by
  classical
  unfold finiteMeshExtendVertex
  split_ifs <;> simp only [Pi.add_apply,add_zero]

theorem finiteMesh_extend_vertex_smul (U : Finset Pt) (c : K) (x : {u : Pt // u∈U}→K) (v : Pt) :
    finiteMeshExtendVertex U (c • x) v=c*finiteMeshExtendVertex U x v := by
  classical
  unfold finiteMeshExtendVertex
  split_ifs <;> simp only [Pi.smul_apply,smul_eq_mul,mul_zero]

def finiteMeshStarFunctional (U : Finset Pt) (A : Finset (Finset Pt)) :
    ({u : Pt // u∈U}→K) →ₗ[K] Module.Dual K ({e : Finset Pt // e∈A}→K) where
  toFun x := {
    toFun := fun y=>∑e : {e : Finset Pt // e∈A},(∑v∈e.val,finiteMeshExtendVertex U x v)*y e
    map_add' := by
      intro y z
      simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib]
    map_smul' := by
      intro c y
      simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro e _
      ring }
  map_add' := by
    intro x z
    apply LinearMap.ext
    intro y
    change (∑e : {e : Finset Pt // e∈A},(∑v∈e.val,finiteMeshExtendVertex U (x+z) v)*y e)=
      (∑e : {e : Finset Pt // e∈A},(∑v∈e.val,finiteMeshExtendVertex U x v)*y e)+
      (∑e : {e : Finset Pt // e∈A},(∑v∈e.val,finiteMeshExtendVertex U z v)*y e)
    simp only [finiteMesh_extend_vertex_add,Finset.sum_add_distrib,add_mul,LinearMap.add_apply]
  map_smul' := by
    intro c x
    apply LinearMap.ext
    intro y
    change (∑e : {e : Finset Pt // e∈A},(∑v∈e.val,finiteMeshExtendVertex U (c • x) v)*y e)=
      c*(∑e : {e : Finset Pt // e∈A},(∑v∈e.val,finiteMeshExtendVertex U x v)*y e)
    simp only [finiteMesh_extend_vertex_smul,←Finset.mul_sum,LinearMap.smul_apply,
      smul_eq_mul,RingHom.id_apply]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    ring

theorem finiteMeshStarFunctional_value (U : Finset Pt) (A : Finset (Finset Pt))
    (x : {u : Pt // u∈U}→K) (y : {e : Finset Pt // e∈A}→K) :
    finiteMeshStarFunctional U A x y=
      ∑e : {e : Finset Pt // e∈A},(∑v∈e.val,finiteMeshExtendVertex U x v)*y e := rfl

theorem finiteMeshStarFunctional_eq_zero_iff (U : Finset Pt) (A : Finset (Finset Pt))
    (x : {u : Pt // u∈U}→K) :
    finiteMeshStarFunctional U A x=0 ↔ ∀e∈A,(∑v∈e,finiteMeshExtendVertex U x v)=0 := by
  classical
  constructor
  · intro H e he
    let E : {e : Finset Pt // e∈A} := ⟨e,he⟩
    have HE := congrArg (fun f : Module.Dual K ({e : Finset Pt // e∈A}→K)=>f (Pi.single E 1)) H
    simpa only [finiteMeshStarFunctional_value,LinearMap.zero_apply,Pi.single_apply,
      mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true] using HE
  · intro H
    apply LinearMap.ext
    intro y
    change (∑e : {e : Finset Pt // e∈A},(∑v∈e.val,finiteMeshExtendVertex U x v)*y e)=0
    exact Finset.sum_eq_zero (fun e _=>by rw [H e.val e.property,zero_mul])

theorem finiteMeshStarFunctional_cycle {ι : Type*} [Fintype ι]
    (T : ι→Pt×Pt×Pt)
    (hT : ∀i,ActualProperConeTriangle (T i).1 (T i).2.1 (T i).2.2)
    (U : Finset Pt) (A : Finset (Finset Pt)) (s t : {e // e∈A}→ι)
    (hne : ∀e,s e≠t e)
    (hinc : ∀e i,e.val∈finiteMeshFacetEdges (T i) ↔ i=s e ∨ i=t e)
    (houtside : ∀i e,e∈finiteMeshFacetEdges (T i) → e∉A → ∀v∈e,v∉U) :
    (finiteEdgeCoboundary (K:=K) s t).dualMap.comp (finiteMeshStarFunctional U A)=0 := by
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro g
  change (∑e : {e // e∈A},(∑v∈e.val,finiteMeshExtendVertex U x v)*(g (t e)-g (s e)))=0
  exact finiteMesh_auxiliary_star_annihilates_coboundary T hT A s t hne hinc
    (finiteMeshExtendVertex U x)
    (fun i e he hn=>finiteMesh_excluded_edge_star_zero U x e (houtside i e he hn)) g

#print axioms finiteMeshStarFunctional
#print axioms finiteMeshStarFunctional_eq_zero_iff
#print axioms finiteMeshStarFunctional_cycle
end
end Erdos1084.PaperBCompletion
