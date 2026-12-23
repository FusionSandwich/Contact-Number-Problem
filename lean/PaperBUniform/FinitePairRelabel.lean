import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-! Reindex a finite sum of symmetric pair values while keeping one
copy of each unordered pair. No order preservation is needed. -/
namespace Erdos1084.PaperBUniform

open scoped BigOperators

private theorem sum_distinct_eq_twice_sum_lt {n : ℕ}
    (f : Fin n → Fin n → ℝ) (hs : ∀ i j, f i j = f j i) :
    (∑ i, ∑ j, if i ≠ j then f i j else 0) =
      2*(∑ i, ∑ j, if i < j then f i j else 0) := by
  have hTerm (i j : Fin n) : (if i ≠ j then f i j else 0) =
      (if i < j then f i j else 0)+(if j < i then f j i else 0) := by
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h,h.ne,not_lt_of_ge h.le]
    · simp
    · simp [h,h.ne.symm,not_lt_of_ge h.le,hs i j]
  calc
    _ = (∑ i, ∑ j, if i < j then f i j else 0)+
        (∑ i, ∑ j, if j < i then f j i else 0) := by
      simp_rw [hTerm,Finset.sum_add_distrib]
    _ = _ := by
      rw [show (∑ i, ∑ j, if j < i then f j i else 0) =
        (∑ i, ∑ j, if i < j then f i j else 0) from Finset.sum_comm, two_mul]

theorem finite_pair_sum_relabel {m n : ℕ} (e : Fin m ≃ Fin n)
    (f : Fin n → Fin n → ℝ) (hs : ∀ i j, f i j = f j i) :
    (∑ i : Fin m, ∑ j : Fin m, if i < j then f (e i) (e j) else 0) =
      ∑ i : Fin n, ∑ j : Fin n, if i < j then f i j else 0 := by
  have hFull :
      (∑ i : Fin m, ∑ j : Fin m, if i ≠ j then f (e i) (e j) else 0) =
        ∑ i : Fin n, ∑ j : Fin n, if i ≠ j then f i j else 0 := by
    calc
      _ = ∑ i : Fin m, ∑ j : Fin n, if e i ≠ j then f (e i) j else 0 := by
        apply Finset.sum_congr rfl
        intro i _
        simpa only [ne_eq,e.injective.eq_iff] using!
          e.sum_comp (fun j : Fin n => if e i ≠ j then f (e i) j else 0)
      _ = _ := e.sum_comp (fun i : Fin n => ∑ j : Fin n, if i ≠ j then f i j else 0)
  rw [sum_distinct_eq_twice_sum_lt _ (fun i j => hs (e i) (e j)),
    sum_distinct_eq_twice_sum_lt _ hs] at hFull
  linarith only [hFull]

#print axioms finite_pair_sum_relabel

end Erdos1084.PaperBUniform
