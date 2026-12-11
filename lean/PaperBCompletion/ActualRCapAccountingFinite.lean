import PaperBCompletion.SphericalTriangleMeasureAccounting
import Mathlib.MeasureTheory.Measure.AEDisjoint
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-! Finite inclusion-exclusion with actual null triple intersections.
Each unordered pair is represented exactly once by i < j. -/
namespace Erdos1084.PaperBCompletion
open Set MeasureTheory Classical
open scoped BigOperators
noncomputable section

def finiteCapPairSum {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {n : ℕ} (A : Fin n → Set α) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, if i < j then (μ (A i ∩ A j)).toReal else 0

theorem finite_real_iUnion_aedisjoint {α I : Type*} [MeasurableSpace α]
    [Fintype I] (μ : Measure α) [IsFiniteMeasure μ] (A : I → Set α)
    (hM : ∀ i, MeasurableSet (A i))
    (hD : Pairwise (fun i j => AEDisjoint μ (A i) (A j))) :
    (μ (⋃ i, A i)).toReal = ∑ i, (μ (A i)).toReal := by
  have H := measure_iUnion₀ hD (fun i => (hM i).nullMeasurableSet)
  rw [tsum_fintype] at H
  have h := congrArg ENNReal.toReal H
  rw [ENNReal.toReal_sum (fun i _ => measure_ne_top μ (A i))] at h
  exact h

theorem finiteCapPairSum_succ {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {n : ℕ} (A : Fin (n+1) → Set α) :
    finiteCapPairSum μ A = (∑ i : Fin n, (μ (A 0 ∩ A i.succ)).toReal)+
      finiteCapPairSum μ (fun i : Fin n => A i.succ) := by
  simp [finiteCapPairSum,Fin.sum_univ_succ]

theorem finite_iUnion_zero_succ {α : Type*} {n : ℕ} (A : Fin (n+1) → Set α) :
    (⋃ i, A i) = A 0 ∪ ⋃ i : Fin n, A i.succ := by
  ext p
  simp only [Set.mem_iUnion,Set.mem_union]
  constructor
  · rintro ⟨i,hi⟩
    refine Fin.cases (fun h => Or.inl h) (fun j h => Or.inr ⟨j,h⟩) i hi
  · rintro (h | ⟨i,hi⟩)
    · exact ⟨0,h⟩
    · exact ⟨i.succ,hi⟩

theorem finite_union_null_triples_account {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (n : ℕ) (A : Fin n → Set α)
    (hM : ∀ i, MeasurableSet (A i))
    (hT : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → μ (A i ∩ A j ∩ A k) = 0) :
    (μ (⋃ i, A i)).toReal + finiteCapPairSum μ A = ∑ i, (μ (A i)).toReal := by
  induction n with
  | zero => simp [finiteCapPairSum]
  | succ n ih =>
    have hMs : ∀ i : Fin n, MeasurableSet (A i.succ) := fun i => hM i.succ
    have hTs : ∀ i j k : Fin n, i ≠ j → i ≠ k → j ≠ k →
        μ (A i.succ ∩ A j.succ ∩ A k.succ) = 0 := by
      intro i j k hij hik hjk
      exact hT i.succ j.succ k.succ
        (fun h => hij (Fin.succ_injective n h))
        (fun h => hik (Fin.succ_injective n h))
        (fun h => hjk (Fin.succ_injective n h))
    have hI := ih (fun i : Fin n => A i.succ) hMs hTs
    have hD : Pairwise (fun i j : Fin n =>
        AEDisjoint μ (A 0 ∩ A i.succ) (A 0 ∩ A j.succ)) := by
      intro i j hij
      change μ ((A 0 ∩ A i.succ) ∩ (A 0 ∩ A j.succ)) = 0
      have he : (A 0 ∩ A i.succ) ∩ (A 0 ∩ A j.succ) = A 0 ∩ A i.succ ∩ A j.succ := by
        ext p
        simp only [Set.mem_inter_iff]
        tauto
      rw [he]
      exact hT 0 i.succ j.succ
        (Fin.succ_ne_zero i).symm (Fin.succ_ne_zero j).symm
        (fun h => hij (Fin.succ_injective n h))
    have hP := finite_real_iUnion_aedisjoint μ (fun i : Fin n => A 0 ∩ A i.succ)
      (fun i => (hM 0).inter (hM i.succ)) hD
    have hU := finite_measure_union_real μ (A 0) (⋃ i : Fin n, A i.succ)
      (MeasurableSet.iUnion hMs)
    rw [Set.inter_iUnion] at hU
    rw [hP] at hU
    rw [finite_iUnion_zero_succ,finiteCapPairSum_succ,Fin.sum_univ_succ]
    linarith only [hI,hU]

#print axioms finite_real_iUnion_aedisjoint
#print axioms finite_union_null_triples_account
end
end Erdos1084.PaperBCompletion
