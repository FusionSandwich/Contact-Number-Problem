import Chain3D.PaperBCommonContactCredit
import PaperBUniform.BallUnionGeometry

/-!
The degree-resolved price table is charged against one copy of each
physical disk on the ordinary six-core. The six-contact and marked
site arguments may establish the local inequalities independently.
-/

namespace Erdos1084.PaperBUniform

open Classical BigOperators Chain3D Chain3D.PaperB PaperBSplitWheel

noncomputable section

/-- Regroup six degree bins as a sum over the actual sites. -/
theorem sum_degreeBins (Y : Finset Pt) (f : DegreeIndex → ℝ) :
    (∑ i, f i * degreeCounts Y i) =
      ∑ y ∈ Y, ∑ i : DegreeIndex, if contactDegree Y y = 6 + i.val then f i else 0 := by
  classical
  simp only [degreeCounts, Finset.card_filter, Nat.cast_sum, Nat.cast_ite,
    Nat.cast_one, Nat.cast_zero, Finset.mul_sum, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_comm]

/-- The total weight in the six degree bins paid by one site.
A degree-twelve site has no bin and pays zero. -/
def degreePriceBill (Y : Finset Pt) (y : Pt) : ℝ :=
  ∑ i : DegreeIndex, if contactDegree Y y = 6 + i.val then missing i * price i else 0

theorem degreePriceBill_at_degree (Y : Finset Pt) (y : Pt) (i : DegreeIndex)
    (h : contactDegree Y y = 6 + i.val) :
    degreePriceBill Y y = missing i * price i := by
  unfold degreePriceBill
  rw [Finset.sum_eq_single i]
  · rw [if_pos h]
  · intro j _ hj
    apply if_neg
    intro h'
    exact hj (Fin.ext (by omega))
  · simp

theorem degreePriceBill_twelve (Y : Finset Pt) (y : Pt) (h : contactDegree Y y = 12) :
    degreePriceBill Y y = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  have hi := i.isLt
  exact if_neg (by omega)

theorem commonContactIncome_total_le (Y : Finset Pt) :
    (∑ y ∈ Y, commonContactIncome Y y) ≤
      ∑ x ∈ Y, ∑ z ∈ nearNoncontacts Y x, endpointDiskArea x z := by
  classical
  unfold commonContactIncome
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro x _
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum (fun z hz => commonContactCredit_capacity Y Y (fun _ h => h) x z hz)

/-- The remaining local paid prices, including the price on every surviving
six-contact site. Every site uses its own total share of the disks. -/
def UniformPaidLocalPrices : Prop :=
  ∀ Y : Finset Pt, UnitSeparated Y → SixCore Y → ∀ y ∈ Y,
    actualContactArea Y y ≤ degreePriceBill Y y + commonContactIncome Y y

/-- Sum the locally paid bills and debit each physical disk exactly once. -/
theorem uniform_area_prices_of_paid_local (hlocal : UniformPaidLocalPrices) :
    UniformAreaPrices := by
  intro Y hY h6
  have physical := actual_global_noncontact_disk_debit Y hY
  change actualOutsideArea Y +
    (∑ x ∈ Y, ∑ z ∈ nearNoncontacts Y x, endpointDiskArea x z) ≤
      ∑ y ∈ Y, actualContactArea Y y at physical
  have paid := Finset.sum_le_sum (hlocal Y hY h6)
  rw [Finset.sum_add_distrib] at paid
  have hincome := commonContactIncome_total_le Y
  have hbill := sum_degreeBins Y (fun i => missing i * price i)
  change (∑ i, (missing i * price i) * degreeCounts Y i) =
    ∑ y ∈ Y, degreePriceBill Y y at hbill
  have hrs : (∑ i, (missing i * degreeCounts Y i) * price i) =
      ∑ i, (missing i * price i) * degreeCounts Y i := by
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hrs]
  linarith

#print axioms sum_degreeBins
#print axioms uniform_area_prices_of_paid_local

end
end Erdos1084.PaperBUniform
