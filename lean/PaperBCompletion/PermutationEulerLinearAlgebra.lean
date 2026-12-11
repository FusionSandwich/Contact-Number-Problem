import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Tactic.Abel

/-! A finite-dimensional fixed-space inequality for two real isometries.
This is pure linear algebra. No planar graph, geometric face, Euler identity,
or supplied triangulation occurs in its hypotheses. -/
namespace Erdos1084.PaperBCompletion
open Module
open scoped RealInnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

def isometryFixedSpace (A : E ≃ₗᵢ[ℝ] E) : Submodule ℝ E where
  carrier := {x | A x=x}
  zero_mem' := A.map_zero
  add_mem' := by
    intro x y hx hy
    change A (x+y)=x+y
    rw [map_add,hx,hy]
  smul_mem' := by
    intro c x hx
    change A (c • x)=c • x
    rw [map_smul,hx]

@[simp] theorem mem_isometryFixedSpace (A : E ≃ₗᵢ[ℝ] E) (x : E) :
    x∈isometryFixedSpace A ↔ A x=x := Iff.rfl

private def fixedSpaceDifference (A B : E ≃ₗᵢ[ℝ] E) :
    isometryFixedSpace (B.trans A) →ₗ[ℝ] E where
  toFun x := B (x:E)-(x:E)
  map_add' := by intro x y; simp only [Submodule.coe_add,map_add]; abel
  map_smul' := by intro c x; simp only [Submodule.coe_smul,map_smul,smul_sub,RingHom.id_apply]

private def fixedSpaceDifferenceKernelEquiv (A B : E ≃ₗᵢ[ℝ] E) :
    LinearMap.ker (fixedSpaceDifference A B) ≃ₗ[ℝ]
      (isometryFixedSpace A ⊓ isometryFixedSpace B : Submodule ℝ E) where
  toFun x := by
    have hB : B (x.val:E)=(x.val:E) := sub_eq_zero.mp x.property
    have hAB : A (B (x.val:E))=(x.val:E) := x.val.property
    refine ⟨(x.val:E), ⟨?_,hB⟩⟩
    change A (x.val:E) = (x.val:E)
    rwa [hB] at hAB
  invFun y := by
    have hA : A (y:E)=(y:E) := y.property.1
    have hB : B (y:E)=(y:E) := y.property.2
    refine ⟨⟨(y:E),?_⟩,?_⟩
    · change A (B (y:E))=(y:E)
      rw [hB,hA]
    · change B (y:E)-(y:E)=0
      rw [hB,sub_self]
  left_inv x := by apply Subtype.ext; apply Subtype.ext; rfl
  right_inv y := by apply Subtype.ext; rfl
  map_add' x y := by apply Subtype.ext; rfl
  map_smul' c x := by apply Subtype.ext; rfl

private theorem fixedSpaceDifference_range_le (A B : E ≃ₗᵢ[ℝ] E) :
    LinearMap.range (fixedSpaceDifference A B) ≤
      (isometryFixedSpace A ⊔ isometryFixedSpace B : Submodule ℝ E)ᗮ := by
  rintro z ⟨x,rfl⟩
  intro t ht
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp ht
  have hA : A u=u := hu
  have hB : B v=v := hv
  have hAB : A (B (x:E))=(x:E) := x.property
  have H := A.inner_map_map u (B (x:E))
  rw [hA,hAB] at H
  have K := B.inner_map_map v (x:E)
  rw [hB] at K
  change ⟪u+v,B (x:E)-(x:E)⟫=0
  rw [inner_add_left,inner_sub_right,inner_sub_right,H,K]
  simp only [sub_self,add_zero]

/-- The full fixed spaces include singleton permutation cycles. This
inequality will provide a combinatorial upper Euler bound after actual
permutation fixed spaces and joint transitivity have been identified. -/
theorem isometry_fixedSpace_dimension_inequality (A B : E ≃ₗᵢ[ℝ] E) :
    finrank ℝ (isometryFixedSpace A)+finrank ℝ (isometryFixedSpace B)+
      finrank ℝ (isometryFixedSpace (B.trans A)) ≤
    finrank ℝ E+2*finrank ℝ
      (isometryFixedSpace A ⊓ isometryFixedSpace B : Submodule ℝ E) := by
  have hrank := (fixedSpaceDifference A B).finrank_range_add_finrank_ker
  have hker := (fixedSpaceDifferenceKernelEquiv A B).finrank_eq
  have hbound := Submodule.finrank_mono (fixedSpaceDifference_range_le A B)
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq
    (isometryFixedSpace A) (isometryFixedSpace B)
  have horth := (isometryFixedSpace A ⊔ isometryFixedSpace B :
    Submodule ℝ E).finrank_add_finrank_orthogonal
  omega

#print axioms isometry_fixedSpace_dimension_inequality
end
end Erdos1084.PaperBCompletion
