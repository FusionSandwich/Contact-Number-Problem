import Chain3D.PaperBContactLedger
import PaperBUniform.Normalize

/-! Reuse the older contact ledger for the degree bins in the uniform proof.
This calculation is about the ordinary six-core and requires only the
degree-twelve cap, which is the geometric input for this identity. -/

namespace Erdos1084.PaperBUniform

open BigOperators Chain3D

noncomputable section

theorem degree_counts_nonneg (X : Finset Pt) (i : DegreeIndex) :
    0 ≤ degreeCounts X i := by
  unfold degreeCounts
  exact Nat.cast_nonneg _

theorem degree_counts_deficit (X : Finset Pt) (h6 : SixCore X)
    (h12 : ∀ x ∈ X, contactDegree X x ≤ 12) :
    ∑ i : DegreeIndex, missing i * degreeCounts X i = 2 * deficit X := by
  classical
  calc
    _ = ∑ x ∈ X, (12 - (contactDegree X x : ℝ)) := by
      simp only [degreeCounts, Finset.card_filter, Nat.cast_sum, Nat.cast_ite,
        Nat.cast_one, Nat.cast_zero, Finset.mul_sum, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x hx
      have hlo := h6 x hx
      have hhi := h12 x hx
      by_cases heq : contactDegree X x = 12
      · rw [heq]
        norm_num
        apply Finset.sum_eq_zero
        intro i _
        have hi := i.isLt
        exact if_neg (by omega)
      · let i : DegreeIndex := ⟨contactDegree X x - 6, by omega⟩
        have hi : contactDegree X x = 6 + i.val := by
          dsimp [i]
          omega
        rw [Finset.sum_eq_single i]
        · rw [if_pos hi, missing]
          have hreal : (contactDegree X x : ℝ) = 6 + (i.val : ℝ) := by
            exact_mod_cast hi
          rw [hreal]
          ring
        · intro j _ hj
          apply if_neg
          intro h
          exact hj (Fin.ext (by omega))
        · simp
    _ = 2 * deficit X := by
      rw [deficit_eq_sum_kissingCharge, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      change _ = 2 * ((12 - (contactDegree X x : ℝ)) / 2)
      ring

/-- Build the uniform transfer's estimates once geometry supplies the degree cap
and the area and volume inequalities on the ordinary six-core. -/
def coreEstimatesOfDegreeCap (X : Finset Pt) (h6 : SixCore X)
    (h12 : ∀ x ∈ X, contactDegree X x ≤ 12)
    (area volume : ℝ) (ha : 0 ≤ area)
    (harea : area ≤ ∑ i, (missing i * degreeCounts X i) * price i)
    (hiso : (36 * Real.pi) * volume ^ 2 ≤ area ^ 3)
    (hu : dodecVol * X.card ≤ volume - sector * area)
    (hr : cellVol * X.card - (cellVol - dodecVol) * cellCountBound (degreeCounts X)
      ≤ volume - sector * area) :
    CoreEstimates X.card (deficit X) where
  counts := degreeCounts X
  counts_nonneg := degree_counts_nonneg X
  count_deficit := degree_counts_deficit X h6 h12
  area := area
  volume := volume
  area_nonneg := ha
  area_bound := harea
  isoperimetric := hiso
  universal_volume := hu
  retained_volume := hr

#print axioms degree_counts_nonneg
#print axioms degree_counts_deficit
#print axioms coreEstimatesOfDegreeCap

end
end Erdos1084.PaperBUniform
