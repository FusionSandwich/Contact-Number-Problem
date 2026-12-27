import PaperBUniform.RemainingPriceCases
import PaperBUniform.SparseIntermediatePrices
import PaperBUniform.SixSingleQuadrilateralExclusion
import PaperBUniform.MarkedWheelRemainingPrices
import PaperBUniform.SixDistortionPrices

/-! The remaining local estimate concerns six-contact stars with eight
to ten short edges and total distortion below the checked cutoffs. -/

namespace Erdos1084.PaperBUniform
open Classical Chain3D Chain3D.PaperB PaperBCompletion
noncomputable section

def DegreeSixDensePrice : Prop :=
  ∀ X : Finset Pt, UnitSeparated X → SixCore X → ∀ o ∈ X,
    contactDegree X o = 6 → 8 ≤ (contactShortGraph X o).edgeFinset.card →
      (contactShortGraph X o).edgeFinset.card ≤ 10 →
      actualContactArea X o ≤ degreePriceBill X o + commonContactIncome X o

def sixDistortionCutoff (e : ℕ) : ℝ :=
  if e=8 then 0.224 else if e=9 then 0.375 else 0.53

def DegreeSixLowDistortionPrice : Prop :=
  ∀ X : Finset Pt, UnitSeparated X → SixCore X → ∀ o ∈ X,
    contactDegree X o = 6 → 8 ≤ (contactShortGraph X o).edgeFinset.card →
      (contactShortGraph X o).edgeFinset.card ≤ 10 →
      starTotalShortDistortion X o < sixDistortionCutoff (contactShortGraph X o).edgeFinset.card →
      actualContactArea X o ≤ degreePriceBill X o + commonContactIncome X o

theorem degreeSixDensePrice_of_low_distortion (hInner : GeneralSphericalInnerIsoperimetry)
    (hLow : DegreeSixLowDistortionPrice) : DegreeSixDensePrice := by
  intro X hX hcore o ho hd he8 he10
  by_cases hDist : starTotalShortDistortion X o < sixDistortionCutoff (contactShortGraph X o).edgeFinset.card
  · exact hLow X hX hcore o ho hd he8 he10 hDist
  · have h := le_of_not_gt hDist
    have he : (contactShortGraph X o).edgeFinset.card = 8 ∨
        (contactShortGraph X o).edgeFinset.card = 9 ∨
        (contactShortGraph X o).edgeFinset.card = 10 := by omega
    rcases he with he|he|he
    · exact uniform_paid_six_eight_of_distortion hInner X hX o ho hd he.le
        (by simpa [sixDistortionCutoff,he] using h)
    · exact uniform_paid_six_nine_of_distortion hInner X hX o ho hd he.le
        (by simpa [sixDistortionCutoff,he] using h)
    · exact uniform_paid_six_ten_of_distortion hInner X hX o ho hd he.le
        (by simpa [sixDistortionCutoff,he] using h)

theorem degreeSevenHexagonPrice (hInner : GeneralSphericalInnerIsoperimetry) :
    DegreeSevenHexagonPrice := by
  intro X hX _ o ho hconn hrow
  have hc : Fintype.card (ContactStarVertex X o) = 7 := congrArg Prod.fst hrow
  have hs : actualNontriangularLengths (o:=o) hX = [6] := congrArg Prod.snd hrow
  exact uniform_paid_marked_seven_hexagon hInner hX ho hc hconn hs

theorem uniform_bin_6_from_dense (hInner : GeneralSphericalInnerIsoperimetry)
    (hOuter : GeneralSphericalOuterIsoperimetry) (hDense : DegreeSixDensePrice) : UniformBinPrice 0 := by
  intro X hX hcore o ho hd
  rw [← degreePriceBill_at_degree X o (0 : DegreeIndex) hd]
  by_cases hs : (contactShortGraph X o).edgeFinset.card ≤ 7
  · exact uniform_paid_six_of_seven hInner X hX o ho hd hs
  exact hDense X hX hcore o ho hd (by omega) (actual_six_short_edges_le_ten hOuter X hX o hd)

theorem degreeSevenElevenEdgePrice (hInner : GeneralSphericalInnerIsoperimetry) :
    DegreeSevenElevenEdgePrice := by
  intro X hX _ o ho hd he
  exact uniform_paid_seven_eleven_edges hInner X hX o ho hd he

theorem uniform_coefficient_from_six_low_distortion (hH : PublishedHalesWeightedBound)
    (hclass : PublishedNativeShellClassification) (hBM : CompactBrunnMinkowski3)
    (hD : PublishedDodecahedralTruncation) (hInner : GeneralSphericalInnerIsoperimetry)
    (hOuter : GeneralSphericalOuterIsoperimetry) (h6 : DegreeSixLowDistortionPrice)
    (X : Finset Pt) (hX : UnitSeparated X) (hXne : X.Nonempty) :
    PaperBSplitWheel.splitCoefficient * sizePower X.card < deficit X :=
  uniform_coefficient_from_local_exceptions hH hclass hBM hD hInner hOuter
    (uniform_bin_6_from_dense hInner hOuter (degreeSixDensePrice_of_low_distortion hInner h6))
    (degreeSevenElevenEdgePrice hInner) (degreeSevenHexagonPrice hInner) X hX hXne

theorem uniform_coefficient_weak_from_six_low_distortion (hH : PublishedHalesWeightedBound)
    (hclass : PublishedNativeShellClassification) (hBM : CompactBrunnMinkowski3)
    (hD : PublishedDodecahedralTruncation) (hInner : GeneralSphericalInnerIsoperimetry)
    (hOuter : GeneralSphericalOuterIsoperimetry) (h6 : DegreeSixLowDistortionPrice)
    (X : Finset Pt) (hX : UnitSeparated X) :
    PaperBSplitWheel.splitCoefficient * sizePower X.card ≤ deficit X :=
  uniform_coefficient_weak_from_local_exceptions hH hclass hBM hD hInner hOuter
    (uniform_bin_6_from_dense hInner hOuter (degreeSixDensePrice_of_low_distortion hInner h6))
    (degreeSevenElevenEdgePrice hInner) (degreeSevenHexagonPrice hInner) X hX

#print axioms degreeSevenElevenEdgePrice
#print axioms degreeSevenHexagonPrice
#print axioms uniform_bin_6_from_dense
#print axioms degreeSixDensePrice_of_low_distortion
#print axioms uniform_coefficient_from_six_low_distortion
#print axioms uniform_coefficient_weak_from_six_low_distortion

end
end Erdos1084.PaperBUniform
