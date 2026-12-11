import PaperBCompletion.ActualRCapAccountingFinite
import Chain3D.PaperBMeasureRealCompat

/-! Two-term cap accounting when triple overlaps may have positive area.
This permits the wider intermediate caps used by the 4.06 local prices. -/

namespace Erdos1084.PaperBUniform

open Set MeasureTheory PaperBCompletion
open scoped BigOperators

noncomputable section

theorem finite_cap_union_bonferroni {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (n : ℕ) (A : Fin n → Set α)
    (hM : ∀ i, MeasurableSet (A i)) :
    (∑ i, μ.real (A i)) ≤ μ.real (⋃ i, A i) + finiteCapPairSum μ A := by
  induction n with
  | zero => simp [finiteCapPairSum, Measure.real]
  | succ n ih =>
      have hMs : ∀ i : Fin n, MeasurableSet (A i.succ) := fun i => hM i.succ
      have hI := ih (fun i : Fin n => A i.succ) hMs
      have hP : μ.real (⋃ i : Fin n, A 0 ∩ A i.succ) ≤
          ∑ i : Fin n, μ.real (A 0 ∩ A i.succ) := by
        have h := measure_iUnion_le (μ := μ) (fun i : Fin n => A 0 ∩ A i.succ)
        rw [tsum_fintype] at h
        have hf : (∑ i : Fin n, μ (A 0 ∩ A i.succ)) ≠ ⊤ :=
          ENNReal.sum_ne_top.mpr (fun i _ => measure_ne_top _ _)
        have hout := ENNReal.toReal_mono hf h
        rw [ENNReal.toReal_sum (fun i _ => measure_ne_top μ (A 0 ∩ A i.succ))] at hout
        exact hout
      have hU := finite_measure_union_real μ (A 0) (⋃ i : Fin n, A i.succ)
        (MeasurableSet.iUnion hMs)
      rw [Set.inter_iUnion] at hU
      rw [finite_iUnion_zero_succ, finiteCapPairSum_succ, Fin.sum_univ_succ]
      change μ.real (A 0) + (∑ i : Fin n, μ.real (A i.succ)) ≤
        μ.real (A 0 ∪ ⋃ i : Fin n, A i.succ) +
          ((∑ i : Fin n, μ.real (A 0 ∩ A i.succ)) +
            finiteCapPairSum μ (fun i : Fin n => A i.succ))
      change μ.real (A 0 ∪ ⋃ i : Fin n, A i.succ) +
        μ.real (⋃ i : Fin n, A 0 ∩ A i.succ) =
          μ.real (A 0) + μ.real (⋃ i : Fin n, A i.succ) at hU
      linarith only [hI, hU, hP]

theorem finite_cap_free_bonferroni {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (n : ℕ) (A : Fin n → Set α)
    (hM : ∀ i, MeasurableSet (A i)) :
    μ.real (⋃ i, A i)ᶜ ≤ μ.real Set.univ - (∑ i, μ.real (A i)) + finiteCapPairSum μ A := by
  have h := finite_cap_union_bonferroni μ n A hM
  have hsum := measureReal_inter_add_sdiff (μ := μ) (s := Set.univ) (t := ⋃ i, A i)
    (MeasurableSet.iUnion hM) (measure_ne_top μ _)
  rw [Set.univ_inter, ← Set.compl_eq_univ_diff] at hsum
  linarith only [h, hsum]

#print axioms finite_cap_union_bonferroni
#print axioms finite_cap_free_bonferroni

end
end Erdos1084.PaperBUniform
