import PaperBCompletion.ActualRegionCapShortPairs
import PaperBCompletion.ActualLensRegionAssignment

/-! The measured lens sum of every genuine region, with exactly one copy
of each original unordered short edge and both original dart-side payments.
The two side indicators are retained even when the right regions coincide. -/
namespace Erdos1084.PaperBCompletion
open Erdos1084.Chain3D Erdos1084.Chain3D.PaperB Set MeasureTheory Classical
open scoped BigOperators RealInnerProductSpace
noncomputable section

def actualRShortPairDart {X : Finset Pt} {o : Pt}
    (p : ActualRCapIndex X o × ActualRCapIndex X o) (hp : p∈actualRShortPairs X o) :
    ActualStarDart X o :=
  ⟨(actualRCapEnumeration X o p.1,actualRCapEnumeration X o p.2),
    (Finset.mem_filter.mp hp).2.2⟩

def actualRShortPairRegionIncome {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (F : ActualComplementaryFace X o) (p : ActualRCapIndex X o × ActualRCapIndex X o) : ℝ :=
  if hp : p∈actualRShortPairs X o then
    (lensClosed ⟪contactStarRay (actualRCapEnumeration X o p.1),
      contactStarRay (actualRCapEnumeration X o p.2)⟫/2)*
    ((if F=actualDartRightRegion hX (actualRShortPairDart p hp) then (1:ℝ) else 0)+
      (if F=actualDartRightRegion hX (actualRShortPairDart p hp).symm then (1:ℝ) else 0))
  else 0

def actualRegionRShortSideIncome {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (F : ActualComplementaryFace X o) : ℝ :=
  ∑ p∈actualRShortPairs X o,actualRShortPairRegionIncome hX F p

theorem actual_region_short_pair_half_account {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (F : ActualComplementaryFace X o)
    (p : ActualRCapIndex X o × ActualRCapIndex X o) (hp : p∈actualRShortPairs X o) :
    solidAngle.real (F.val∩actualRCap (actualRCapEnumeration X o p.1)∩
      actualRCap (actualRCapEnumeration X o p.2))=actualRShortPairRegionIncome hX F p := by
  rw [actualRShortPairRegionIncome,dif_pos hp]
  have H := actual_region_lens_half_account hX (actualRShortPairDart p hp) F
  change solidAngle.real (F.val∩(actualRCap (actualRCapEnumeration X o p.1)∩
      actualRCap (actualRCapEnumeration X o p.2)))=_ at H
  rw [←Set.inter_assoc] at H
  exact H

theorem actual_region_R_pair_sum_side_income {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (F : ActualComplementaryFace X o) :
    actualRegionRCapPairLensSum F=actualRegionRShortSideIncome hX F := by
  rw [actual_region_R_pair_sum_short_edges]
  unfold actualRegionRShortSideIncome
  apply Finset.sum_congr rfl
  intro p hp
  exact actual_region_short_pair_half_account hX F p hp

/-- Exact original-contact cap subtraction and original-short-edge side
income. No sector bound, Euler count or distinct-side condition is assumed. -/
theorem actual_region_R_free_side_identity {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (F : ActualComplementaryFace X o) :
    solidAngle.real (F.val∩actualRFree X o)=solidAngle.real F.val-
      (∑ i:ActualRCapIndex X o,
        solidAngle.real (F.val∩actualRCap (actualRCapEnumeration X o i)))+
      actualRegionRShortSideIncome hX F := by
  rw [actual_region_R_free_exact_account hX,actual_region_R_pair_sum_side_income hX F]

#print axioms actual_region_short_pair_half_account
#print axioms actual_region_R_pair_sum_side_income
#print axioms actual_region_R_free_side_identity
end
end Erdos1084.PaperBCompletion
