import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! The five-gap upper envelope for fixed total angle. Count the gaps
whose excess over the covered width is positive. The two bounds on
their sum give the same envelope as the extreme-point argument. -/
namespace Erdos1084.PaperBUniform

open Finset BigOperators

private theorem five_count_positive_part (lo hi middle w s : ℝ) (k : ℕ) (hk : k ≤ 5)
    (hhi : s ≤ (k:ℝ)*hi) (hlo : s+(5-(k:ℝ))*lo ≤ 2*hi+middle+2*lo) :
    s-(k:ℝ)*w ≤ 2*max 0 (hi-w)+max 0 (middle-w)+2*max 0 (lo-w) := by
  have hi0 := le_max_left (0:ℝ) (hi-w)
  have hi1 := le_max_right (0:ℝ) (hi-w)
  have hm0 := le_max_left (0:ℝ) (middle-w)
  have hm1 := le_max_right (0:ℝ) (middle-w)
  have hl0 := le_max_left (0:ℝ) (lo-w)
  have hl1 := le_max_right (0:ℝ) (lo-w)
  interval_cases k <;> norm_num at hhi hlo ⊢ <;>
    linarith only [hhi,hlo,hi0,hi1,hm0,hm1,hl0,hl1]

theorem five_gap_positive_part_bound (g : Fin 5 → ℝ) (lo hi middle w : ℝ)
    (hl : ∀ i, lo ≤ g i) (hh : ∀ i, g i ≤ hi)
    (hsum : ∑ i, g i = 2*hi+middle+2*lo) :
    (∑ i, max 0 (g i-w)) ≤ 2*max 0 (hi-w)+max 0 (middle-w)+2*max 0 (lo-w) := by
  classical
  let A := (univ : Finset (Fin 5)).filter (fun i => w < g i)
  let B := (univ : Finset (Fin 5)) \ A
  have hsplit : (∑ i∈B, g i)+(∑ i∈A, g i) = 2*hi+middle+2*lo := by
    calc
      _ = ∑ i : Fin 5, g i := Finset.sum_sdiff (Finset.subset_univ A)
      _ = _ := hsum
  have hcard : B.card + A.card = 5 := by
    change ((univ : Finset (Fin 5)) \ A).card + A.card = 5
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ A),Finset.card_univ,Fintype.card_fin]
    have h := Finset.card_le_univ A
    rw [Fintype.card_fin] at h
    omega
  have hcardR : (B.card:ℝ)+(A.card:ℝ) = 5 := by exact_mod_cast hcard
  have hhi : (∑ i∈A, g i) ≤ (A.card:ℝ)*hi := by
    simpa only [Finset.sum_const,nsmul_eq_mul] using
      (Finset.sum_le_sum (s:=A) (fun i _ => hh i))
  have hlo : (B.card:ℝ)*lo ≤ ∑ i∈B, g i := by
    simpa only [Finset.sum_const,nsmul_eq_mul] using
      (Finset.sum_le_sum (s:=B) (fun i _ => hl i))
  have hb : (∑ i∈A, g i)+(5-(A.card:ℝ))*lo ≤ 2*hi+middle+2*lo := by
    have h : 5-(A.card:ℝ) = B.card := by linarith only [hcardR]
    rw [h]
    linarith only [hsplit,hlo]
  have hreduce : (∑ i, max 0 (g i-w)) = ∑ i∈A, (g i-w) := by
    symm
    unfold A
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases H : w < g i
    · simp [H,max_eq_right (sub_nonneg.mpr H.le)]
    · simp [H,max_eq_left (sub_nonpos.mpr (le_of_not_gt H))]
  rw [hreduce,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul]
  exact five_count_positive_part lo hi middle w _ A.card (by omega) hhi hb

#print axioms five_gap_positive_part_bound

end Erdos1084.PaperBUniform
