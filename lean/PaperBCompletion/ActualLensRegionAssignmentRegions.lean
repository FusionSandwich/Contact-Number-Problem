import PaperBCompletion.ActualLensRegionAssignmentWitness

/-! Actual strict half lenses belong to the actual two dart-side regions.
A bridge may have the SAME region on both sides; no distinctness premise. -/
namespace Erdos1084.PaperBCompletion
open Set Erdos1084.Chain3D Erdos1084.Chain3D.PaperB
open scoped RealInnerProductSpace
noncomputable section

theorem actualDartLensStrictNeg_subset_rightRegion {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (d : ActualStarDart X o) :
    actualDartLensStrictNeg d⊆(actualDartRightRegion hX d).val := by
  obtain ⟨p,hp,hpR⟩ := assignment_negative_lens_region_witness hX d
  have H := (actualRLensStrictNeg_isPreconnected (contactStarRay d.fst) (contactStarRay d.snd)
    (actualDartLensNormal d)).subset_connectedComponentIn hp
      (actualDartLensStrictNeg_subset_complement hX d)
  rw [actualComplementaryFace_eq_region (actualDartRightRegion hX d) hpR]
  exact H

theorem actualDartLensStrictPos_eq_reverse_neg {X : Finset Pt} {o : Pt}
    (d : ActualStarDart X o) : actualDartLensStrictPos d=actualDartLensStrictNeg d.symm := by
  change actualRLensStrictPos (contactStarRay d.fst) (contactStarRay d.snd)
      (rightTransportCross (contactStarRay d.fst) (contactStarRay d.snd))=
    actualRLensStrictNeg (contactStarRay d.snd) (contactStarRay d.fst)
      (rightTransportCross (contactStarRay d.snd) (contactStarRay d.fst))
  rw [rightCross_antisymm (contactStarRay d.snd) (contactStarRay d.fst)]
  ext p
  change ((Real.sqrt (2/3)≤⟪(p:Pt),contactStarRay d.fst⟫ ∧
      Real.sqrt (2/3)≤⟪(p:Pt),contactStarRay d.snd⟫) ∧
      0<⟪(p:Pt),rightTransportCross (contactStarRay d.fst) (contactStarRay d.snd)⟫) ↔
    ((Real.sqrt (2/3)≤⟪(p:Pt),contactStarRay d.snd⟫ ∧
      Real.sqrt (2/3)≤⟪(p:Pt),contactStarRay d.fst⟫) ∧
      ⟪(p:Pt),-(rightTransportCross (contactStarRay d.fst) (contactStarRay d.snd))⟫<0)
  rw [inner_neg_right,neg_lt_zero]
  tauto

theorem actualDartLensStrictPos_subset_reverse_rightRegion {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (d : ActualStarDart X o) :
    actualDartLensStrictPos d⊆(actualDartRightRegion hX d.symm).val := by
  rw [actualDartLensStrictPos_eq_reverse_neg]
  exact actualDartLensStrictNeg_subset_rightRegion hX d.symm

#print axioms actualDartLensStrictNeg_subset_rightRegion
#print axioms actualDartLensStrictPos_eq_reverse_neg
#print axioms actualDartLensStrictPos_subset_reverse_rightRegion
end
end Erdos1084.PaperBCompletion
