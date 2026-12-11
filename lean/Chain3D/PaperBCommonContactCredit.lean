import Chain3D.PaperBAssemblyLedger
import Chain3D.PaperBCommonHubsCore

/-! Actual simultaneous sharing across all original common contact neighbours.
The per-marked-hub lower bound and local face prices remain open inputs. -/
namespace Erdos1084.Chain3D.PaperB
open MeasureTheory Finset Classical

noncomputable def commonContactCredit (X : Finset Pt) (h x z : Pt) : ℝ :=
  if h ∈ pairCommonHubs X x z then
    endpointDiskArea x z / ((pairCommonHubs X x z).card : ℝ) else 0

theorem endpointDiskArea_nonneg (X : Finset Pt) (x z : Pt)
    (hz : z ∈ nearNoncontacts X x) : 0 ≤ endpointDiskArea x z := by
  unfold endpointDiskArea
  rw [← actualNearDisk_area X x z hz]
  exact mul_nonneg (sq_nonneg _) ENNReal.toReal_nonneg

theorem pairCommonHubs_subset (X : Finset Pt) (x z : Pt) : pairCommonHubs X x z ⊆ X := by
  intro h hh
  exact (Finset.mem_filter.mp (Finset.mem_inter.mp hh).1).1

theorem commonContactCredit_nonneg (X : Finset Pt) (h x z : Pt)
    (hz : z ∈ nearNoncontacts X x) : 0 ≤ commonContactCredit X h x z := by
  unfold commonContactCredit
  split_ifs
  · exact div_nonneg (endpointDiskArea_nonneg X x z hz) (Nat.cast_nonneg _)
  · exact le_rfl

theorem commonContactCredit_total (X : Finset Pt) (x z : Pt) :
    (∑ h ∈ X, commonContactCredit X h x z) =
      if (pairCommonHubs X x z).Nonempty then endpointDiskArea x z else 0 := by
  classical
  unfold commonContactCredit
  rw [← Finset.sum_filter]
  have he : X.filter (fun h => h ∈ pairCommonHubs X x z) = pairCommonHubs X x z := by
    ext h
    simp only [Finset.mem_filter]
    exact ⟨fun hh => hh.2,fun hh => ⟨pairCommonHubs_subset X x z hh,hh⟩⟩
  rw [he,Finset.sum_const,nsmul_eq_mul]
  by_cases hn : (pairCommonHubs X x z).Nonempty
  · rw [if_pos hn]
    have hc : ((pairCommonHubs X x z).card : ℝ) ≠ 0 := by
      exact_mod_cast (Finset.card_pos.mpr hn).ne'
    field_simp
  · have hc : (pairCommonHubs X x z).card = 0 := by
      exact Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hn)
    simp [hc,hn]

/-- Every original endpoint capacity is respected simultaneously, without
an assumed 4/5 multiplicity bound or an assumed receipt family. -/
theorem commonContactCredit_capacity (X M : Finset Pt) (hM : M ⊆ X)
    (x z : Pt) (hz : z ∈ nearNoncontacts X x) :
    (∑ h ∈ M, commonContactCredit X h x z) ≤ endpointDiskArea x z := by
  have H : (∑ h ∈ M, commonContactCredit X h x z) ≤
      ∑ h ∈ X, commonContactCredit X h x z :=
    Finset.sum_le_sum_of_subset_of_nonneg hM (fun h _ _ => commonContactCredit_nonneg X h x z hz)
  rw [commonContactCredit_total] at H
  split_ifs at H
  · exact H
  · exact H.trans (endpointDiskArea_nonneg X x z hz)

/-- Arbitrarily chosen wheel occurrences may discard shares, never copy them. -/
theorem selectedCommonContactCredit_capacity (X M : Finset Pt) (hM : M ⊆ X)
    (keep : Pt → Pt → Pt → Bool) (x z : Pt) (hz : z ∈ nearNoncontacts X x) :
    (∑ h ∈ M, if keep h x z then commonContactCredit X h x z else 0) ≤
      endpointDiskArea x z := by
  apply le_trans (b := ∑ h ∈ M, commonContactCredit X h x z)
  · apply Finset.sum_le_sum
    intro h _
    split_ifs
    · exact le_rfl
    · exact commonContactCredit_nonneg X h x z hz
  · exact commonContactCredit_capacity X M hM x z hz

noncomputable def commonContactIncome (X : Finset Pt) (h : Pt) : ℝ :=
  ∑ x ∈ X, ∑ z ∈ nearNoncontacts X x, commonContactCredit X h x z

/-- A canonical actual allocation replaces the arbitrary receipt/capacity
hypothesis. Adequate income for every marked hub is NOT asserted. -/
theorem pstar_of_local_prices_and_commonContactIncome (X : Finset Pt) (hX : UnitSeparated X)
    (M : Finset Pt) (hM : M ⊆ X) (B β : ℝ)
    (hlocal : ∀ x ∈ X, actualContactArea X x ≤
      B*(12-(contactDeg X x : ℝ))+(if x ∈ M then β else 0))
    (hincome : ∀ h ∈ M, β ≤ commonContactIncome X h) :
    actualOutsideArea X ≤ 2*B*deficit X := by
  exact pstar_of_actual_local_prices_and_receipts X hX M hM B β
    (commonContactCredit X) hlocal hincome
    (fun x _ z hz => commonContactCredit_capacity X M hM x z hz)
#print axioms commonContactCredit_total
#print axioms commonContactCredit_capacity
#print axioms pstar_of_local_prices_and_commonContactIncome
end Erdos1084.Chain3D.PaperB
