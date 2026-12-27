import PaperBUniform.CapTwoTriangleCorrection
import PaperBUniform.SixHexagonIncidenceGrid

/-! The cap-union calculation credits all four triangle intersections.
Start at one triangle and add the three remaining vertices along the
triangulation. Each new triangle uses a different insertion term. -/
namespace Erdos1084.PaperBUniform

open Set MeasureTheory Finset PaperBCompletion SixHexagonCensusGrid
open scoped BigOperators

noncomputable section

variable {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]

def hexagonTriangleVertices (central : Bool) (k : Fin 4) : Finset (Fin 6) :=
  let (a,b,c) := shapeTriangle central k
  {a,b,c}

private theorem cap_union_remainder_hexagon (A : Fin 6 → Set α)
    (hM : ∀ i, MeasurableSet (A i)) (central : Bool) :
    (∑ k : Fin 4, μ.real (finiteCapIntersection A (hexagonTriangleVertices central k))) ≤
      capUnionRemainder μ A Finset.univ := by
  let m (s : Finset (Fin 6)) := μ.real (finiteCapIntersection A s)
  cases central
  · let S₀ : Finset (Fin 6) := {0,1,5}
    let S₁ := insert 2 S₀
    let S₂ := insert 4 S₁
    let S₃ := insert 3 S₂
    have hU : S₃ = Finset.univ := by decide
    have h₀ := capUnionRemainder_one_triangle μ A hM S₀ S₀ (fun _ h => h) (by decide)
    have h₁ := capUnionRemainder_insert_triangle μ A hM S₀
      (t:=2) (i:=1) (j:=5) (by decide) (by decide) (by decide) (by decide)
    have h₂ := capUnionRemainder_insert_triangle μ A hM S₁
      (t:=4) (i:=2) (j:=5) (by decide) (by decide) (by decide) (by decide)
    have h₃ := capUnionRemainder_insert_triangle μ A hM S₂
      (t:=3) (i:=2) (j:=4) (by decide) (by decide) (by decide) (by decide)
    change m S₀ ≤ capUnionRemainder μ A S₀ at h₀
    change capUnionRemainder μ A S₀ + m {2,1,5} ≤ capUnionRemainder μ A S₁ at h₁
    change capUnionRemainder μ A S₁ + m {4,2,5} ≤ capUnionRemainder μ A S₂ at h₂
    change capUnionRemainder μ A S₂ + m {3,2,4} ≤ capUnionRemainder μ A S₃ at h₃
    rw [hU] at h₃
    rw [show ({2,1,5}:Finset (Fin 6)) = {1,2,5} by decide] at h₁
    rw [show ({4,2,5}:Finset (Fin 6)) = {2,4,5} by decide] at h₂
    rw [show ({3,2,4}:Finset (Fin 6)) = {2,3,4} by decide] at h₃
    calc
      _ = m S₀+m {1,2,5}+m {2,3,4}+m {2,4,5} := by
        simp [Fin.sum_univ_succ,hexagonTriangleVertices,shapeTriangle,m,S₀,add_assoc]
      _ ≤ _ := by linarith only [h₀,h₁,h₂,h₃]
  · let S₀ : Finset (Fin 6) := {1,3,5}
    let S₁ := insert 0 S₀
    let S₂ := insert 2 S₁
    let S₃ := insert 4 S₂
    have hU : S₃ = Finset.univ := by decide
    have h₀ := capUnionRemainder_one_triangle μ A hM S₀ S₀ (fun _ h => h) (by decide)
    have h₁ := capUnionRemainder_insert_triangle μ A hM S₀
      (t:=0) (i:=1) (j:=5) (by decide) (by decide) (by decide) (by decide)
    have h₂ := capUnionRemainder_insert_triangle μ A hM S₁
      (t:=2) (i:=1) (j:=3) (by decide) (by decide) (by decide) (by decide)
    have h₃ := capUnionRemainder_insert_triangle μ A hM S₂
      (t:=4) (i:=3) (j:=5) (by decide) (by decide) (by decide) (by decide)
    change m S₀ ≤ capUnionRemainder μ A S₀ at h₀
    change capUnionRemainder μ A S₀ + m {0,1,5} ≤ capUnionRemainder μ A S₁ at h₁
    change capUnionRemainder μ A S₁ + m {2,1,3} ≤ capUnionRemainder μ A S₂ at h₂
    change capUnionRemainder μ A S₂ + m {4,3,5} ≤ capUnionRemainder μ A S₃ at h₃
    rw [hU] at h₃
    rw [show ({2,1,3}:Finset (Fin 6)) = {1,2,3} by decide] at h₂
    rw [show ({4,3,5}:Finset (Fin 6)) = {3,4,5} by decide] at h₃
    calc
      _ = m {0,1,5}+m {1,2,3}+m S₀+m {3,4,5} := by
        simp [Fin.sum_univ_succ,hexagonTriangleVertices,shapeTriangle,m,S₀,add_assoc]
      _ ≤ _ := by linarith only [h₀,h₁,h₂,h₃]

/-- In either hexagon arrangement all four triple intersections may be
subtracted from the two-term upper bound on free area. -/
theorem finite_cap_free_hexagon_correction (A : Fin 6 → Set α)
    (hM : ∀ i, MeasurableSet (A i)) (central : Bool) :
    μ.real (⋃ i, A i)ᶜ ≤ μ.real Set.univ-(∑ i, μ.real (A i))+finiteCapPairSum μ A-
      ∑ k : Fin 4, μ.real (finiteCapIntersection A (hexagonTriangleVertices central k)) := by
  classical
  have h := cap_union_remainder_hexagon μ A hM central
  rw [capUnionRemainder_univ] at h
  have hU := measureReal_inter_add_sdiff (μ := μ) (s := Set.univ) (t := ⋃ i, A i)
    (MeasurableSet.iUnion hM) (measure_ne_top _ _)
  rw [Set.univ_inter,←Set.compl_eq_univ_diff] at hU
  linarith only [h,hU]

#print axioms finite_cap_free_hexagon_correction

end
end Erdos1084.PaperBUniform
