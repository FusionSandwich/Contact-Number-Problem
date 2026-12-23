import PaperBUniform.UniformFromSixAndMarkedWheel
import PaperBUniform.SixEightExact

/-! Local prices for eight short edges remove that case from the final
six-contact hypothesis. The finite transfer and coefficient are unchanged. -/
namespace Erdos1084.PaperBUniform

open Chain3D Chain3D.PaperB PaperBCompletion

noncomputable section

open Classical in
def DegreeSixNineTenLowDistortionPrice : Prop :=
  ∀ X : Finset Pt, UnitSeparated X → SixCore X → ∀ o ∈ X,
    contactDegree X o = 6 → 9 ≤ (contactShortGraph X o).edgeFinset.card →
      (contactShortGraph X o).edgeFinset.card ≤ 10 →
      starTotalShortDistortion X o < sixDistortionCutoff (contactShortGraph X o).edgeFinset.card →
      actualContactArea X o ≤ degreePriceBill X o + commonContactIncome X o

theorem degreeSixLowDistortionPrice_of_nine_ten (hInner : GeneralSphericalInnerIsoperimetry)
    (h9_10 : DegreeSixNineTenLowDistortionPrice) : DegreeSixLowDistortionPrice := by
  intro X hX hcore o ho hd he8 he10 hdist
  by_cases h8 : (contactShortGraph X o).edgeFinset.card = 8
  · exact uniform_paid_six_eight hInner hX ho hd h8
  · exact h9_10 X hX hcore o ho hd (by omega) he10 hdist

theorem uniform_coefficient_from_nine_ten (hH : PublishedHalesWeightedBound)
    (hclass : PublishedNativeShellClassification) (hBM : CompactBrunnMinkowski3)
    (hD : PublishedDodecahedralTruncation) (hInner : GeneralSphericalInnerIsoperimetry)
    (hOuter : GeneralSphericalOuterIsoperimetry) (h9_10 : DegreeSixNineTenLowDistortionPrice)
    (X : Finset Pt) (hX : UnitSeparated X) (hXne : X.Nonempty) :
    PaperBSplitWheel.splitCoefficient * sizePower X.card < deficit X :=
  uniform_coefficient_from_six_low_distortion hH hclass hBM hD hInner hOuter
    (degreeSixLowDistortionPrice_of_nine_ten hInner h9_10) X hX hXne

theorem uniform_coefficient_weak_from_nine_ten (hH : PublishedHalesWeightedBound)
    (hclass : PublishedNativeShellClassification) (hBM : CompactBrunnMinkowski3)
    (hD : PublishedDodecahedralTruncation) (hInner : GeneralSphericalInnerIsoperimetry)
    (hOuter : GeneralSphericalOuterIsoperimetry) (h9_10 : DegreeSixNineTenLowDistortionPrice)
    (X : Finset Pt) (hX : UnitSeparated X) :
    PaperBSplitWheel.splitCoefficient * sizePower X.card ≤ deficit X :=
  uniform_coefficient_weak_from_six_low_distortion hH hclass hBM hD hInner hOuter
    (degreeSixLowDistortionPrice_of_nine_ten hInner h9_10) X hX

#print axioms degreeSixLowDistortionPrice_of_nine_ten
#print axioms uniform_coefficient_from_nine_ten
#print axioms uniform_coefficient_weak_from_nine_ten

end
end Erdos1084.PaperBUniform
