import PaperBUniform.UniformFromNineTen
import PaperBUniform.CompleteWheelPanelCertificate
import PaperBUniform.OpenWheelManyTransfer
import PaperBCompletion.ActualShortValence
import PaperBUniform.SixHexagonPrice
import PaperBUniform.SixQuadPentagonLowDistortion
import PaperBUniform.SixQuadPentagonFewDistortions
import PaperBUniform.SixNineIntermediatePrice

/-! The two exposure proofs reduce the remaining six-contact premise
to nine-edge stars below the checked distortion cutoff. -/
namespace Erdos1084.PaperBUniform

open Chain3D Chain3D.PaperB PaperBCompletion
open Classical

noncomputable section

def DegreeSixNineLowDistortionPrice : Prop :=
  ∀ X : Finset Pt, UnitSeparated X → SixCore X → ∀ o ∈ X,
    contactDegree X o = 6 → (contactShortGraph X o).edgeFinset.card = 9 →
      starTotalShortDistortion X o < sixDistortionCutoff 9 →
      actualContactArea X o ≤ degreePriceBill X o + commonContactIncome X o

/-- The nine-edge obligation after supplying the degree-five hub.
This premise is on the local derivation of the price. The packing in
the global theorem remains an arbitrary finite unit-separated set. -/
def DegreeSixNineRemainingPrice : Prop :=
  ∀ X : Finset Pt, UnitSeparated X → SixCore X → ∀ o ∈ X,
    contactDegree X o = 6 → (contactShortGraph X o).edgeFinset.card = 9 →
      starTotalShortDistortion X o < sixDistortionCutoff 9 →
      (∀ u : ContactStarVertex X o, Fintype.card (ActualShortNeighbor u) ≤ 4) →
      actualContactArea X o ≤ degreePriceBill X o + commonContactIncome X o

def DegreeSixNineFacePrice (lengths : List ℕ) : Prop :=
  ∀ (X : Finset Pt) (hX : UnitSeparated X), SixCore X → ∀ o ∈ X,
    contactDegree X o = 6 → (contactShortGraph X o).edgeFinset.card = 9 →
      starTotalShortDistortion X o < sixDistortionCutoff 9 →
      (∀ u : ContactStarVertex X o, Fintype.card (ActualShortNeighbor u) ≤ 4) →
      actualNontriangularLengths (o:=o) hX = lengths →
      actualContactArea X o ≤ degreePriceBill X o + commonContactIncome X o

theorem degreeSixNineRemainingPrice_of_faces (hOuter : GeneralSphericalOuterIsoperimetry)
    (hQuadPent : DegreeSixNineFacePrice [4,5]) (hHex : DegreeSixNineFacePrice [6]) :
    DegreeSixNineRemainingPrice := by
  intro X hX hcore o ho hd he hW hDegree
  have H := actual_six_dense_nontriangular_faces hOuter X hX o hd (by omega)
  dsimp only at H
  rcases H with ⟨h10,_⟩ | ⟨_,hShape | hShape⟩
  · omega
  · exact hQuadPent X hX hcore o ho hd he hW hDegree hShape
  · exact hHex X hX hcore o ho hd he hW hDegree hShape

theorem degree_six_nine_hexagon_price : DegreeSixNineFacePrice [6] := by
  intro X hX _ o ho hd he _ hMax hShape
  exact uniform_paid_six_hexagon hX ho hd he hMax hShape

theorem degree_six_nine_quad_pentagon_price_of_small_distortion (hInner : GeneralSphericalInnerIsoperimetry)
    (hSmall : ∀ (X : Finset Pt) (hX : UnitSeparated X), SixCore X → ∀ o ∈ X,
      contactDegree X o = 6 → (contactShortGraph X o).edgeFinset.card = 9 →
      starTotalShortDistortion X o < (0.35:ℝ) →
      (∀ u : ContactStarVertex X o, Fintype.card (ActualShortNeighbor u) ≤ 4) →
      actualNontriangularLengths (o:=o) hX = [4,5] →
      actualContactArea X o ≤ degreePriceBill X o+commonContactIncome X o) :
    DegreeSixNineFacePrice [4,5] := by
  intro X hX hCore o ho hd he hCut hMax hShape
  by_cases hW : starTotalShortDistortion X o < (0.35:ℝ)
  · exact hSmall X hX hCore o ho hd he hW hMax hShape
  · have hHi : starTotalShortDistortion X o ≤ (3/8:ℝ) := by
      have H : starTotalShortDistortion X o < (0.375:ℝ) := by
        simpa [sixDistortionCutoff] using hCut
      linarith only [H]
    exact uniform_paid_six_nine_of_medium_distortion hInner X o hX ho hd he (le_of_not_gt hW) hHi

theorem degreeSixNineRemainingPrice_of_quad_pentagon (hOuter : GeneralSphericalOuterIsoperimetry)
    (hQuadPent : DegreeSixNineFacePrice [4,5]) : DegreeSixNineRemainingPrice :=
  degreeSixNineRemainingPrice_of_faces hOuter hQuadPent degree_six_nine_hexagon_price

/-- Exactly two distorted pairs remain in the intermediate-cap branch.
Their individual upper bound gives the endpoint at one third. -/
theorem degree_six_nine_quad_pentagon_price
    (hOuter : GeneralSphericalOuterIsoperimetry) (hInner : GeneralSphericalInnerIsoperimetry) :
    DegreeSixNineFacePrice [4,5] := by
  apply degree_six_nine_quad_pentagon_price_of_small_distortion hInner
  intro X hX _ o ho hd he hW hMax hShape
  obtain ⟨v,hEdge,_,_,_,_,_,_,_,_,hTurn⟩ :=
    six_quad_pentagon_orbit_darts hX hd he hMax hShape
  have hTwo := actual_quad_pentagon_at_least_two_distortions hX v hEdge hTurn
  by_cases hThree : 3 ≤ (starDistortedShortPairs X o).card
  · exact uniform_paid_six_nine_quad_pentagon_of_low_distortion hOuter hInner hX ho hd he
      hMax hShape (Or.inr ⟨hThree,hW.le⟩)
  by_cases hLow : starTotalShortDistortion X o ≤ (0.185:ℝ)
  · exact uniform_paid_six_nine_quad_pentagon_of_low_distortion hOuter hInner hX ho hd he
      hMax hShape (Or.inl ⟨hTwo,hLow⟩)
  have hCount : (starDistortedShortPairs X o).card = 2 := by omega
  have hHi := star_total_short_distortion_le hX (o:=o)
  rw [hCount] at hHi
  apply uniform_paid_six_nine_two_of_intermediate hInner hX ho hd he hTwo (le_of_not_ge hLow)
  linarith only [hHi]

theorem degreeSixNineLowDistortionPrice_of_remaining
    (hRest : DegreeSixNineRemainingPrice) : DegreeSixNineLowDistortionPrice := by
  classical
  intro X hX hcore o ho hd he hW
  by_cases hWheel : ∃ u : ContactStarVertex X o, Fintype.card (ActualShortNeighbor u) = 5
  · obtain ⟨u,hu⟩ := hWheel
    exact uniform_paid_open_wheel hX ho hd he u hu
  · apply hRest X hX hcore o ho hd he hW
    intro u
    have hu := actual_short_valence_le_five hX u
    have hn : Fintype.card (ActualShortNeighbor u) ≠ 5 := fun hu5 => hWheel ⟨u,hu5⟩
    omega

theorem degreeSixNineTenLowDistortionPrice_of_nine (hOuter : GeneralSphericalOuterIsoperimetry)
    (h9 : DegreeSixNineLowDistortionPrice) : DegreeSixNineTenLowDistortionPrice := by
  intro X hX hcore o ho hd he9 he10 hdist
  by_cases H : (contactShortGraph X o).edgeFinset.card = 9
  · exact h9 X hX hcore o ho hd H (by simpa only [H] using hdist)
  · exact uniform_paid_six_ten hOuter hX ho hd (by omega)

theorem uniform_coefficient_from_nine (hH : PublishedHalesWeightedBound)
    (hclass : PublishedNativeShellClassification) (hBM : CompactBrunnMinkowski3)
    (hD : PublishedDodecahedralTruncation) (hInner : GeneralSphericalInnerIsoperimetry)
    (hOuter : GeneralSphericalOuterIsoperimetry) (h9 : DegreeSixNineLowDistortionPrice)
    (X : Finset Pt) (hX : UnitSeparated X) (hXne : X.Nonempty) :
    PaperBSplitWheel.splitCoefficient * sizePower X.card < deficit X :=
  uniform_coefficient_from_nine_ten hH hclass hBM hD hInner hOuter
    (degreeSixNineTenLowDistortionPrice_of_nine hOuter h9) X hX hXne

theorem uniform_coefficient_weak_from_nine (hH : PublishedHalesWeightedBound)
    (hclass : PublishedNativeShellClassification) (hBM : CompactBrunnMinkowski3)
    (hD : PublishedDodecahedralTruncation) (hInner : GeneralSphericalInnerIsoperimetry)
    (hOuter : GeneralSphericalOuterIsoperimetry) (h9 : DegreeSixNineLowDistortionPrice)
    (X : Finset Pt) (hX : UnitSeparated X) :
    PaperBSplitWheel.splitCoefficient * sizePower X.card ≤ deficit X :=
  uniform_coefficient_weak_from_nine_ten hH hclass hBM hD hInner hOuter
    (degreeSixNineTenLowDistortionPrice_of_nine hOuter h9) X hX

theorem uniform_coefficient_from_nine_remaining (hH : PublishedHalesWeightedBound)
    (hclass : PublishedNativeShellClassification) (hBM : CompactBrunnMinkowski3)
    (hD : PublishedDodecahedralTruncation) (hInner : GeneralSphericalInnerIsoperimetry)
    (hOuter : GeneralSphericalOuterIsoperimetry) (hRest : DegreeSixNineRemainingPrice)
    (X : Finset Pt) (hX : UnitSeparated X) (hXne : X.Nonempty) :
    PaperBSplitWheel.splitCoefficient * sizePower X.card < deficit X :=
  uniform_coefficient_from_nine hH hclass hBM hD hInner hOuter
    (degreeSixNineLowDistortionPrice_of_remaining hRest) X hX hXne

theorem uniform_coefficient_weak_from_nine_remaining (hH : PublishedHalesWeightedBound)
    (hclass : PublishedNativeShellClassification) (hBM : CompactBrunnMinkowski3)
    (hD : PublishedDodecahedralTruncation) (hInner : GeneralSphericalInnerIsoperimetry)
    (hOuter : GeneralSphericalOuterIsoperimetry) (hRest : DegreeSixNineRemainingPrice)
    (X : Finset Pt) (hX : UnitSeparated X) :
    PaperBSplitWheel.splitCoefficient * sizePower X.card ≤ deficit X :=
  uniform_coefficient_weak_from_nine hH hclass hBM hD hInner hOuter
    (degreeSixNineLowDistortionPrice_of_remaining hRest) X hX

/-- The remaining local estimate is the quadrilateral–pentagon price.
The packing has arbitrary finite cardinality and arbitrary geometry. -/
theorem uniform_coefficient_from_quad_pentagon (hH : PublishedHalesWeightedBound)
    (hclass : PublishedNativeShellClassification) (hBM : CompactBrunnMinkowski3)
    (hD : PublishedDodecahedralTruncation) (hInner : GeneralSphericalInnerIsoperimetry)
    (hOuter : GeneralSphericalOuterIsoperimetry) (hQuadPent : DegreeSixNineFacePrice [4,5])
    (X : Finset Pt) (hX : UnitSeparated X) (hXne : X.Nonempty) :
    PaperBSplitWheel.splitCoefficient * sizePower X.card < deficit X :=
  uniform_coefficient_from_nine_remaining hH hclass hBM hD hInner hOuter
    (degreeSixNineRemainingPrice_of_quad_pentagon hOuter hQuadPent) X hX hXne

theorem uniform_coefficient_weak_from_quad_pentagon (hH : PublishedHalesWeightedBound)
    (hclass : PublishedNativeShellClassification) (hBM : CompactBrunnMinkowski3)
    (hD : PublishedDodecahedralTruncation) (hInner : GeneralSphericalInnerIsoperimetry)
    (hOuter : GeneralSphericalOuterIsoperimetry) (hQuadPent : DegreeSixNineFacePrice [4,5])
    (X : Finset Pt) (hX : UnitSeparated X) :
    PaperBSplitWheel.splitCoefficient * sizePower X.card ≤ deficit X :=
  uniform_coefficient_weak_from_nine_remaining hH hclass hBM hD hInner hOuter
    (degreeSixNineRemainingPrice_of_quad_pentagon hOuter hQuadPent) X hX

/-- Every nonempty finite unit-separated packing in three dimensions
satisfies the strict deficit bound with the Paper B coefficient. -/
theorem uniform_coefficient (hH : PublishedHalesWeightedBound)
    (hclass : PublishedNativeShellClassification) (hBM : CompactBrunnMinkowski3)
    (hD : PublishedDodecahedralTruncation) (hInner : GeneralSphericalInnerIsoperimetry)
    (hOuter : GeneralSphericalOuterIsoperimetry)
    (X : Finset Pt) (hX : UnitSeparated X) (hXne : X.Nonempty) :
    PaperBSplitWheel.splitCoefficient * sizePower X.card < deficit X :=
  uniform_coefficient_from_quad_pentagon hH hclass hBM hD hInner hOuter
    (degree_six_nine_quad_pentagon_price hOuter hInner) X hX hXne

/-- The weak form also includes the empty packing. -/
theorem uniform_coefficient_weak (hH : PublishedHalesWeightedBound)
    (hclass : PublishedNativeShellClassification) (hBM : CompactBrunnMinkowski3)
    (hD : PublishedDodecahedralTruncation) (hInner : GeneralSphericalInnerIsoperimetry)
    (hOuter : GeneralSphericalOuterIsoperimetry)
    (X : Finset Pt) (hX : UnitSeparated X) :
    PaperBSplitWheel.splitCoefficient * sizePower X.card ≤ deficit X :=
  uniform_coefficient_weak_from_quad_pentagon hH hclass hBM hD hInner hOuter
    (degree_six_nine_quad_pentagon_price hOuter hInner) X hX

#print axioms uniform_coefficient_from_nine
#print axioms uniform_coefficient_weak_from_nine
#print axioms uniform_coefficient_from_nine_remaining
#print axioms uniform_coefficient_weak_from_nine_remaining
#print axioms uniform_coefficient_from_quad_pentagon
#print axioms uniform_coefficient_weak_from_quad_pentagon
#print axioms degree_six_nine_quad_pentagon_price
#print axioms uniform_coefficient
#print axioms uniform_coefficient_weak

end
end Erdos1084.PaperBUniform
