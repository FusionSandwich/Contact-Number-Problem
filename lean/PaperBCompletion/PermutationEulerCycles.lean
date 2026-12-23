import PaperBCompletion.PermutationEulerLinearAlgebra
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Data.Fintype.Quotient

/-! Full permutation cycles as fixed function spaces. Singleton cycles are
included; this is not cycleFactorsFinset.card. -/
namespace Erdos1084.PaperBCompletion
open Module Classical
noncomputable section
variable {D : Type*} [Fintype D]

abbrev FullPermutationCycle (σ : Equiv.Perm D) := Quotient (Equiv.Perm.SameCycle.setoid σ)

instance fullPermutationCycleFintype (σ : Equiv.Perm D) :
    Fintype (FullPermutationCycle σ) := Fintype.ofFinite _

def permutationFunctionIsometry (σ : Equiv.Perm D) :
    EuclideanSpace ℝ D ≃ₗᵢ[ℝ] EuclideanSpace ℝ D :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ.symm

@[simp] theorem permutationFunctionIsometry_apply (σ : Equiv.Perm D)
    (f : EuclideanSpace ℝ D) (d : D) : permutationFunctionIsometry σ f d=f (σ d) := rfl

theorem permutationFunctionIsometry_mem_iff (σ : Equiv.Perm D) (f : EuclideanSpace ℝ D) :
    f∈isometryFixedSpace (permutationFunctionIsometry σ) ↔ ∀d,f (σ d)=f d := by
  rw [mem_isometryFixedSpace]
  constructor
  · intro h d; exact congrArg (fun g : EuclideanSpace ℝ D=>g d) h
  · intro h; ext d; exact h d

theorem fixedFunction_sameCycle (σ : Equiv.Perm D) (f : D→ℝ)
    (hf : ∀d,f (σ d)=f d) {a b : D} (hab : σ.SameCycle a b) : f a=f b := by
  have H (n : ℕ) (d : D) : f ((σ^n) d)=f d := by
    induction n with
    | zero=>rfl
    | succ n ih=>rw [pow_succ',Equiv.Perm.mul_apply,hf,ih]
  obtain ⟨n,_,hn⟩ := hab.exists_pow_eq'
  rw [←hn,H]

def permutationFixedSpaceCycleEquiv (σ : Equiv.Perm D) :
    isometryFixedSpace (permutationFunctionIsometry σ) ≃ₗ[ℝ]
      (FullPermutationCycle σ→ℝ) where
  toFun f := Quotient.lift (fun d=>(f:EuclideanSpace ℝ D) d)
    (fun _ _ h=>fixedFunction_sameCycle σ _
      ((permutationFunctionIsometry_mem_iff σ _).mp f.property) h)
  invFun g := by
    refine ⟨(WithLp.equiv 2 (D→ℝ)).symm (fun d=>g (Quotient.mk _ d)),?_⟩
    apply (permutationFunctionIsometry_mem_iff σ _).mpr
    intro d
    change g (Quotient.mk _ (σ d))=g (Quotient.mk _ d)
    apply congrArg g
    exact Quotient.sound (Equiv.Perm.sameCycle_apply_left.mpr (Equiv.Perm.SameCycle.refl σ d))
  left_inv f := by apply Subtype.ext; ext d; rfl
  right_inv g := by funext q; exact Quotient.inductionOn q (fun _=>rfl)
  map_add' f g := by funext q; exact Quotient.inductionOn q (fun _=>rfl)
  map_smul' c f := by funext q; exact Quotient.inductionOn q (fun _=>rfl)

theorem permutation_fixedSpace_finrank (σ : Equiv.Perm D) :
    finrank ℝ (isometryFixedSpace (permutationFunctionIsometry σ))=
      Fintype.card (FullPermutationCycle σ) := by
  rw [(permutationFixedSpaceCycleEquiv σ).finrank_eq]
  simp

theorem permutationFunctionIsometry_comp (σ τ : Equiv.Perm D) :
    (permutationFunctionIsometry τ).trans (permutationFunctionIsometry σ)=
      permutationFunctionIsometry (τ*σ) := by
  ext f d
  rfl

/-- A pure permutation inequality with the common invariant function space
still explicit. No geometric or connectedness claim is hidden in this step. -/
theorem fullPermutationCycle_dimension_inequality (σ τ : Equiv.Perm D) :
    Fintype.card (FullPermutationCycle σ)+Fintype.card (FullPermutationCycle τ)+
      Fintype.card (FullPermutationCycle (τ*σ)) ≤ Fintype.card D+
        2*finrank ℝ (isometryFixedSpace (permutationFunctionIsometry σ) ⊓
          isometryFixedSpace (permutationFunctionIsometry τ) : Submodule ℝ (EuclideanSpace ℝ D)) := by
  have H := isometry_fixedSpace_dimension_inequality
    (permutationFunctionIsometry σ) (permutationFunctionIsometry τ)
  rw [permutationFunctionIsometry_comp,permutation_fixedSpace_finrank,
    permutation_fixedSpace_finrank,permutation_fixedSpace_finrank] at H
  simpa only [finrank_euclideanSpace] using H

#print axioms permutation_fixedSpace_finrank
#print axioms fullPermutationCycle_dimension_inequality
end
end Erdos1084.PaperBCompletion
