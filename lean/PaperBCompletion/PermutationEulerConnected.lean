import PaperBCompletion.PermutationEulerCycles

/-! The upper Euler bound for a genuinely transitive pair of finite
permutations. Connectedness is the explicit equivalence closure of the
two actual permutation moves, not a supplied dimension inequality. -/
namespace Erdos1084.PaperBCompletion
open Module Classical
noncomputable section
variable {D : Type*} [Fintype D]

def PermutationPairConnected (σ τ : Equiv.Perm D) : Prop :=
  ∀a b,Relation.EqvGen (fun x y=>y=σ x ∨ y=τ x) a b

theorem permutationPairConnected_invariant_constant (σ τ : Equiv.Perm D)
    (hconn : PermutationPairConnected σ τ) (f : D→ℝ)
    (hσ : ∀d,f (σ d)=f d) (hτ : ∀d,f (τ d)=f d) (a b : D) : f a=f b := by
  have H := hconn a b
  induction H with
  | rel x y h=>
      rcases h with rfl|rfl
      · exact (hσ x).symm
      · exact (hτ x).symm
  | refl x=>rfl
  | symm x y _ ih=>exact ih.symm
  | trans x y z _ _ ih₁ ih₂=>exact ih₁.trans ih₂

private def commonInvariantEvaluation (σ τ : Equiv.Perm D) (a : D) :
    (isometryFixedSpace (permutationFunctionIsometry σ) ⊓
      isometryFixedSpace (permutationFunctionIsometry τ) :
        Submodule ℝ (EuclideanSpace ℝ D)) →ₗ[ℝ] ℝ where
  toFun f := (f:EuclideanSpace ℝ D) a
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem permutationPairConnected_common_fixedSpace_finrank_le_one
    (σ τ : Equiv.Perm D) (hconn : PermutationPairConnected σ τ) (a : D) :
    finrank ℝ (isometryFixedSpace (permutationFunctionIsometry σ) ⊓
      isometryFixedSpace (permutationFunctionIsometry τ) :
        Submodule ℝ (EuclideanSpace ℝ D)) ≤ 1 := by
  have hinj : Function.Injective (commonInvariantEvaluation σ τ a) := by
    intro f g hfg
    apply Subtype.ext
    ext d
    have Hf := permutationPairConnected_invariant_constant σ τ hconn
      (f:EuclideanSpace ℝ D)
      ((permutationFunctionIsometry_mem_iff σ _).mp f.property.1)
      ((permutationFunctionIsometry_mem_iff τ _).mp f.property.2) d a
    have Hg := permutationPairConnected_invariant_constant σ τ hconn
      (g:EuclideanSpace ℝ D)
      ((permutationFunctionIsometry_mem_iff σ _).mp g.property.1)
      ((permutationFunctionIsometry_mem_iff τ _).mp g.property.2) d a
    exact Hf.trans (hfg.trans Hg.symm)
  simpa using LinearMap.finrank_le_finrank_of_injective hinj

/-- Full cycle counts of a connected finite permutation pair. This is an
upper bound only and does not assert geometric planarity or Euler equality. -/
theorem fullPermutationCycle_connected_upper_bound (σ τ : Equiv.Perm D)
    (hconn : PermutationPairConnected σ τ) (a : D) :
    Fintype.card (FullPermutationCycle σ)+Fintype.card (FullPermutationCycle τ)+
      Fintype.card (FullPermutationCycle (τ*σ)) ≤ Fintype.card D+2 := by
  have H := fullPermutationCycle_dimension_inequality σ τ
  have K := permutationPairConnected_common_fixedSpace_finrank_le_one σ τ hconn a
  omega

#print axioms permutationPairConnected_invariant_constant
#print axioms fullPermutationCycle_connected_upper_bound
end
end Erdos1084.PaperBCompletion
