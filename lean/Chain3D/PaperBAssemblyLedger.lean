import Chain3D.PaperBDiskDebit

/-!
# P* assembly on one actual physical endpoint account

This is a CONDITIONAL assembly. It does not prove the local contact prices
or construct genuine wheel receipts. Both remain explicit in the theorem
type; successful compilation cannot discharge them.
-/
namespace Erdos1084.Chain3D.PaperB

open MeasureTheory Classical

noncomputable def actualOutsideArea (X : Finset Pt) : ℝ :=
  ∑ x ∈ X, (158731/100000 : ℝ)^2*solidAngle.real
    (outsideUnitDirections (twicePacking X) ((2 : ℝ) • x) (158731/100000))

noncomputable def actualContactArea (X : Finset Pt) (x : Pt) : ℝ :=
  (158731/100000 : ℝ)^2*solidAngle.real (contactFreeUnitDirections X x)

noncomputable def endpointDiskArea (x z : Pt) : ℝ :=
  (158731/100000 : ℝ)^2*(2*Real.pi*(1-physicalDiskCos ‖z-x‖))

theorem actual_contact_profile_sum (X : Finset Pt) :
    (∑ x ∈ X, (12-(contactDeg X x : ℝ))) = 2*deficit X := by
  rw [Finset.sum_sub_distrib,deficit,orderedContacts_eq_sum_contactDeg,Nat.cast_sum]
  simp only [Finset.sum_const,nsmul_eq_mul]
  ring

theorem actual_marked_sum (X M : Finset Pt) (hM : M ⊆ X) (β : ℝ) :
    (∑ x ∈ X, if x ∈ M then β else 0) = β*(M.card : ℝ) := by
  classical
  rw [← Finset.sum_filter]
  have he : X.filter (fun x => x ∈ M) = M := by
    ext x
    simp only [Finset.mem_filter]
    exact ⟨fun h => h.2,fun h => ⟨hM h,h⟩⟩
  rw [he]
  simp only [Finset.sum_const,nsmul_eq_mul]
  ring

/-- Every receipt uses the SAME original ordered endpoint pair capacities.
No independent copy is available for different hubs. -/
theorem actual_original_receipt_capacity (X M : Finset Pt) (β : ℝ)
    (credit : Pt → Pt → Pt → ℝ)
    (hmark : ∀ h ∈ M, β ≤ ∑ x ∈ X, ∑ z ∈ nearNoncontacts X x, credit h x z)
    (hpair : ∀ x ∈ X, ∀ z ∈ nearNoncontacts X x,
      (∑ h ∈ M, credit h x z) ≤ endpointDiskArea x z) :
    β*(M.card : ℝ) ≤ ∑ x ∈ X, ∑ z ∈ nearNoncontacts X x, endpointDiskArea x z := by
  have hl := Finset.sum_le_sum hmark
  have he : (∑ h ∈ M, ∑ x ∈ X, ∑ z ∈ nearNoncontacts X x, credit h x z) =
      ∑ x ∈ X, ∑ z ∈ nearNoncontacts X x, ∑ h ∈ M, credit h x z := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x hx
    rw [Finset.sum_comm]
  rw [he] at hl
  have hp := Finset.sum_le_sum (fun x hx => Finset.sum_le_sum (fun z hz => hpair x hx z hz))
  have hc : (∑ h ∈ M, β) = β*(M.card : ℝ) := by simp; ring
  rw [hc] at hl
  exact hl.trans hp

/-- Conditional P*: local actual contact prices and one simultaneous original
pair allocation remain hypotheses. The perimeter bound itself is not assumed. -/
theorem pstar_of_actual_local_prices_and_receipts (X : Finset Pt) (hX : UnitSeparated X)
    (M : Finset Pt) (hM : M ⊆ X) (B β : ℝ) (credit : Pt → Pt → Pt → ℝ)
    (hlocal : ∀ x ∈ X, actualContactArea X x ≤
      B*(12-(contactDeg X x : ℝ))+(if x ∈ M then β else 0))
    (hmark : ∀ h ∈ M, β ≤ ∑ x ∈ X, ∑ z ∈ nearNoncontacts X x, credit h x z)
    (hpair : ∀ x ∈ X, ∀ z ∈ nearNoncontacts X x,
      (∑ h ∈ M, credit h x z) ≤ endpointDiskArea x z) :
    actualOutsideArea X ≤ 2*B*deficit X := by
  have hd := actual_global_noncontact_disk_debit X hX
  change actualOutsideArea X+(∑ x ∈ X, ∑ z ∈ nearNoncontacts X x, endpointDiskArea x z) ≤
    ∑ x ∈ X, actualContactArea X x at hd
  have hl := Finset.sum_le_sum hlocal
  rw [Finset.sum_add_distrib,← Finset.mul_sum,actual_contact_profile_sum,
    actual_marked_sum X M hM β] at hl
  have hc := actual_original_receipt_capacity X M β credit hmark hpair
  nlinarith

#print axioms actual_original_receipt_capacity
#print axioms pstar_of_actual_local_prices_and_receipts
end Erdos1084.Chain3D.PaperB
