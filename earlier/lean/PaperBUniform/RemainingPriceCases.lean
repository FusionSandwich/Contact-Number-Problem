import PaperBCompletion.ActualDisconnectedElevenExclusion
import PaperBCompletion.ActualDenseFacePricesMain
import PaperBUniform.DegreeElevenWheel
import PaperBUniform.DensePrices
import PaperBUniform.SparseSevenPrice

/-! Only the two difficult seven-contact cases remain in that bin.
At degree eleven the exceptional quadrilateral–hexagon case uses the
older coarse contact-only bound and the income of a triangular wheel. -/

namespace Erdos1084.PaperBUniform

open Classical Chain3D Chain3D.PaperB PaperBCompletion
noncomputable section

def DegreeSevenElevenEdgePrice : Prop :=
  ∀ Y : Finset Pt, UnitSeparated Y → SixCore Y → ∀ y ∈ Y,
    contactDegree Y y = 7 → (contactShortGraph Y y).edgeFinset.card = 11 →
      actualContactArea Y y ≤ degreePriceBill Y y + commonContactIncome Y y

def DegreeSevenHexagonPrice : Prop :=
  ∀ (Y : Finset Pt) (hY : UnitSeparated Y), SixCore Y → ∀ y ∈ Y,
    (contactShortGraph Y y).Connected → actualDenseFacePricesRow (o:=y) hY = (7, [6]) →
      actualContactArea Y y ≤ degreePriceBill Y y + commonContactIncome Y y

theorem uniform_bin_7_from_exceptions (hInner : GeneralSphericalInnerIsoperimetry)
    (hOuter : GeneralSphericalOuterIsoperimetry) (hglobal : DegreeSevenElevenEdgePrice)
    (hmarked : DegreeSevenHexagonPrice) : UniformBinPrice 1 := by
  intro Y hY h6 y hy hd
  rw [← degreePriceBill_at_degree Y y (1 : DegreeIndex) hd]
  by_cases hs : (contactShortGraph Y y).edgeFinset.card ≤ 10
  · exact uniform_paid_sparse_seven_of_ten hInner Y hY y hd hs
  by_cases he : (contactShortGraph Y y).edgeFinset.card = 11
  · exact hglobal Y hY h6 y hy hd he
  have hdeg : contactDeg Y y = 7 := hd
  have hcard : Fintype.card (ContactStarVertex Y y) = 7 :=
    (contactStarVertex_card Y y).trans hdeg
  have hconn := actual_dense_short_graph_connected hY (o:=y) (by omega) (by omega) (by omega)
  by_cases hh : actualDenseFacePricesRow (o:=y) hY = (7, [6])
  · exact hmarked Y hY h6 y hy hconn hh
  have hr : actualDenseFacePricesRow (o:=y) hY ≠ (11, [4, 6]) := by
    intro hh'
    have hd' := congrArg Prod.fst hh'
    simp [actualDenseFacePricesRow, hcard] at hd'
  have hfull := uniform_dense_face_price (o:=y) hInner hOuter hY hconn
    (by omega) (by omega) (by rw [hcard, if_neg (by decide : (7 : ℕ) ≠ 11)]; omega) hh hr
  rw [hcard] at hfull
  rw [degreePriceBill_at_degree Y y (1 : DegreeIndex) hd]
  have hindex : (1 : DegreeIndex) = ⟨1, by decide⟩ := rfl
  have hbill : missing (1 : DegreeIndex) * price (1 : DegreeIndex) = uniformDenseTarget 7 := by
    rw [hindex]
    norm_num [missing, price, uniformDenseTarget]
  rw [hbill]
  exact hfull.trans (le_add_of_nonneg_right (uniform_commonContactIncome_nonneg Y y))

theorem uniform_bin_11 (hInner : GeneralSphericalInnerIsoperimetry)
    (hOuter : GeneralSphericalOuterIsoperimetry) : UniformBinPrice 5 := by
  intro Y hY _ y hy hd
  rw [← degreePriceBill_at_degree Y y (5 : DegreeIndex) hd]
  by_cases hs : (contactShortGraph Y y).edgeFinset.card ≤ 22
  · exact uniform_paid_sparse_11 hInner Y hY y hd hs
  have hdeg : contactDeg Y y = 11 := hd
  have hcard : Fintype.card (ContactStarVertex Y y) = 11 :=
    (contactStarVertex_card Y y).trans hdeg
  have hconn := actual_eleven_dense_short_graph_connected hOuter hY hcard (by omega)
  have hdense : 3 * Fintype.card (ContactStarVertex Y y) ≤
      (contactShortGraph Y y).edgeFinset.card +
        (if Fintype.card (ContactStarVertex Y y) = 11 then 10 else 9) := by
    rw [hcard, if_pos rfl]
    omega
  by_cases hr : actualDenseFacePricesRow (o:=y) hY = (11, [4, 6])
  · exact uniform_paid_quad_hex hInner hOuter Y hY y hy hd hconn hdense hr
  have hh : actualDenseFacePricesRow (o:=y) hY ≠ (7, [6]) := by
    intro hr'
    have hd' := congrArg Prod.fst hr'
    simp [actualDenseFacePricesRow, hcard] at hd'
  have hfull := uniform_dense_face_price (o:=y) hInner hOuter hY hconn
    (by omega) (by omega) hdense hh hr
  rw [hcard] at hfull
  rw [degreePriceBill_at_degree Y y (5 : DegreeIndex) hd]
  have hbill : missing (5 : DegreeIndex) * price (5 : DegreeIndex) = uniformDenseTarget 11 := by
    change (6 - (5 : ℝ)) * 1.8824 = uniformDenseTarget 11
    norm_num [uniformDenseTarget]
  rw [hbill]
  exact hfull.trans (le_add_of_nonneg_right (uniform_commonContactIncome_nonneg Y y))

theorem uniform_coefficient_from_local_exceptions (hH : PublishedHalesWeightedBound)
    (hclass : PublishedNativeShellClassification) (hBM : CompactBrunnMinkowski3)
    (hD : PublishedDodecahedralTruncation) (hInner : GeneralSphericalInnerIsoperimetry)
    (hOuter : GeneralSphericalOuterIsoperimetry) (h6 : UniformBinPrice 0)
    (hglobal : DegreeSevenElevenEdgePrice) (hmarked : DegreeSevenHexagonPrice)
    (X : Finset Pt) (hX : UnitSeparated X) (hXne : X.Nonempty) :
    PaperBSplitWheel.splitCoefficient * sizePower X.card < deficit X :=
  uniform_coefficient_from_remaining_prices hH hclass hBM hD hInner hOuter h6
    (uniform_bin_7_from_exceptions hInner hOuter hglobal hmarked)
    (uniform_bin_11 hInner hOuter) X hX hXne

theorem uniform_coefficient_weak_from_local_exceptions (hH : PublishedHalesWeightedBound)
    (hclass : PublishedNativeShellClassification) (hBM : CompactBrunnMinkowski3)
    (hD : PublishedDodecahedralTruncation) (hInner : GeneralSphericalInnerIsoperimetry)
    (hOuter : GeneralSphericalOuterIsoperimetry) (h6 : UniformBinPrice 0)
    (hglobal : DegreeSevenElevenEdgePrice) (hmarked : DegreeSevenHexagonPrice)
    (X : Finset Pt) (hX : UnitSeparated X) :
    PaperBSplitWheel.splitCoefficient * sizePower X.card ≤ deficit X :=
  uniform_coefficient_weak_from_remaining_prices hH hclass hBM hD hInner hOuter h6
    (uniform_bin_7_from_exceptions hInner hOuter hglobal hmarked)
    (uniform_bin_11 hInner hOuter) X hX

#print axioms uniform_bin_7_from_exceptions
#print axioms uniform_bin_11
#print axioms uniform_coefficient_from_local_exceptions
#print axioms uniform_coefficient_weak_from_local_exceptions

end
end Erdos1084.PaperBUniform
