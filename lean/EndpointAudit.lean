import PaperBUniform.UniformFromNine

open Erdos1084 Erdos1084.Chain3D Erdos1084.Chain3D.PaperB
  Erdos1084.PaperBCompletion Erdos1084.PaperBUniform

section
variable (hH : PublishedHalesWeightedBound) (hClass : PublishedNativeShellClassification)
  (hBM : CompactBrunnMinkowski3) (hD : PublishedDodecahedralTruncation)
  (hInner : GeneralSphericalInnerIsoperimetry) (hOuter : GeneralSphericalOuterIsoperimetry)
  (X : Finset (EuclideanSpace ℝ (Fin 3))) (hX : UnitSeparated X)

example (hNe : X.Nonempty) :
    PaperBSplitWheel.splitCoefficient * sizePower X.card < deficit X :=
  uniform_coefficient hH hClass hBM hD hInner hOuter X hX hNe

example : PaperBSplitWheel.splitCoefficient * sizePower X.card ≤ deficit X :=
  uniform_coefficient_weak hH hClass hBM hD hInner hOuter X hX

example : (4.06095864295503585391 : ℝ) < PaperBSplitWheel.splitCoefficient :=
  PaperBSplitWheel.split_coefficient_lower
end

#print axioms Erdos1084.PaperBUniform.uniform_ballUnion_isoperimetric
#print axioms Erdos1084.PaperBUniform.uniform_coefficient
#print axioms Erdos1084.PaperBUniform.uniform_coefficient_weak
