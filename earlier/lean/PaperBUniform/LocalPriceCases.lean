import PaperBUniform.DodecahedralVolume

/-! The degree-twelve price follows from the published weighted bound.
Only the six cohort prices for degrees six through eleven remain. -/

namespace Erdos1084.PaperBUniform

open Classical BigOperators Chain3D Chain3D.PaperB PaperBSplitWheel

noncomputable section

theorem uniform_commonContactIncome_nonneg (Y : Finset Pt) (y : Pt) :
    0 ≤ commonContactIncome Y y := by
  unfold commonContactIncome
  apply Finset.sum_nonneg
  intro x _
  exact Finset.sum_nonneg (fun z hz => commonContactCredit_nonneg Y y x z hz)

theorem uniform_paid_twelve (hH : PublishedHalesWeightedBound) (Y : Finset Pt)
    (hY : UnitSeparated Y) (y : Pt) (hd : contactDegree Y y = 12) :
    actualContactArea Y y ≤ degreePriceBill Y y + commonContactIncome Y y := by
  rw [degreePriceBill_twelve Y y hd, zero_add]
  unfold actualContactArea
  rw [contactFree_degree_twelve_area_zero hH Y hY y hd, mul_zero]
  exact uniform_commonContactIncome_nonneg Y y

/-- The paid local price at the actual degree represented by one of the six
table entries, for an arbitrary ordinary six-core. -/
def UniformBinPrice (i : DegreeIndex) : Prop :=
  ∀ Y : Finset Pt, UnitSeparated Y → SixCore Y → ∀ y ∈ Y,
    contactDegree Y y = 6 + i.val →
      actualContactArea Y y ≤ missing i * price i + commonContactIncome Y y

theorem uniform_paid_local_of_bins (hH : PublishedHalesWeightedBound)
    (hbins : ∀ i : DegreeIndex, UniformBinPrice i) : UniformPaidLocalPrices := by
  intro Y hY h6 y hy
  have hlo := h6 y hy
  have hhi := uniform_degree_cap hH Y hY y hy
  by_cases hd : contactDegree Y y = 12
  · exact uniform_paid_twelve hH Y hY y hd
  let i : DegreeIndex := ⟨contactDegree Y y - 6, by omega⟩
  have hi : contactDegree Y y = 6 + i.val := by
    dsimp [i]
    omega
  rw [degreePriceBill_at_degree Y y i hi]
  exact hbins i Y hY h6 y hy hi

theorem uniform_coefficient_from_bins (hH : PublishedHalesWeightedBound)
    (hclass : PublishedNativeShellClassification) (hBM : CompactBrunnMinkowski3)
    (hD : PublishedDodecahedralTruncation) (hbins : ∀ i, UniformBinPrice i)
    (X : Finset Pt) (hX : UnitSeparated X) (hXne : X.Nonempty) :
    splitCoefficient * sizePower X.card < deficit X :=
  all_cardinality_from_local_prices hH hclass hBM hD
    (uniform_paid_local_of_bins hH hbins) X hX hXne

theorem uniform_coefficient_weak_from_bins (hH : PublishedHalesWeightedBound)
    (hclass : PublishedNativeShellClassification) (hBM : CompactBrunnMinkowski3)
    (hD : PublishedDodecahedralTruncation) (hbins : ∀ i, UniformBinPrice i)
    (X : Finset Pt) (hX : UnitSeparated X) :
    splitCoefficient * sizePower X.card ≤ deficit X :=
  all_cardinality_weak_from_local_prices hH hclass hBM hD
    (uniform_paid_local_of_bins hH hbins) X hX

#print axioms uniform_paid_twelve
#print axioms uniform_paid_local_of_bins
#print axioms uniform_coefficient_from_bins
#print axioms uniform_coefficient_weak_from_bins

end
end Erdos1084.PaperBUniform
