import PaperBCompletion.ActualDartRegionInjectiveInitialArea

/-! The initial octant triangles satisfy actual independence, not merely
unit/area data. These are the proper input triangles of plane refinement. -/
namespace Erdos1084.PaperBCompletion
open Erdos1084.Chain3D
open scoped RealInnerProductSpace
noncomputable section

theorem injectiveInitialVertex_linearIndependent (τ : Fin 3→Bool) :
    LinearIndependent ℝ (injectiveInitialVertex τ) := by
  apply linearIndependent_of_ne_zero_of_inner_eq_zero
  · intro i
    apply norm_pos_iff.mp
    rw [injectiveInitialVertex_norm]
    norm_num
  · intro i j hij
    exact injectiveInitialVertex_pair_inner τ i j hij

theorem injectiveInitialTriple_linearIndependent (τ : Fin 3→Bool) :
    LinearIndependent ℝ ![injectiveInitialVertex τ 0,injectiveInitialVertex τ 1,injectiveInitialVertex τ 2] := by
  convert injectiveInitialVertex_linearIndependent τ using 1
  funext i
  fin_cases i <;> rfl

#print axioms injectiveInitialTriple_linearIndependent
end
end Erdos1084.PaperBCompletion
