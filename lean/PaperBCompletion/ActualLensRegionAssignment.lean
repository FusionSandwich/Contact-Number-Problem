import PaperBCompletion.ActualLensRegionAssignmentRegions

/-! Exact actual per-region lens assignment. Both indicators are retained,
even when a bridge has the SAME genuine region on both sides. -/
namespace Erdos1084.PaperBCompletion
open Set MeasureTheory Erdos1084.Chain3D Erdos1084.Chain3D.PaperB Classical
open scoped RealInnerProductSpace
noncomputable section

def actualDartLensHalfPos {X : Finset Pt} {o : Pt} (d : ActualStarDart X o) : Set UnitDirections :=
  actualRLensHalfPos (contactStarRay d.fst) (contactStarRay d.snd) (actualDartLensNormal d)

def actualDartLensHalfNeg {X : Finset Pt} {o : Pt} (d : ActualStarDart X o) : Set UnitDirections :=
  actualRLensHalfNeg (contactStarRay d.fst) (contactStarRay d.snd) (actualDartLensNormal d)

private theorem assignment_restrict_region {X : Finset Pt} {o : Pt}
    (F R : ActualComplementaryFace X o) (A S E : Set UnitDirections)
    (hcover : A⊆S∪E) (hplace : S⊆R.val) (hE : solidAngle E=0) :
    solidAngle.real (F.val∩A)=if F=R then solidAngle.real A else 0 := by
  by_cases hFR : F=R
  · rw [if_pos hFR]
    subst F
    have hd : solidAngle (A\R.val)=0 := by
      apply measure_mono_null _ hE
      rintro p ⟨hpA,hpR⟩
      rcases hcover hpA with hs|he
      · exact False.elim (hpR (hplace hs))
      · exact he
    have H := measure_inter_add_diff (μ:=solidAngle) A (actualComplementaryFace_isOpen R).measurableSet
    rw [hd,add_zero,Set.inter_comm A R.val] at H
    exact congrArg ENNReal.toReal H
  · rw [if_neg hFR]
    have hz : solidAngle (F.val∩A)=0 := by
      apply measure_mono_null _ hE
      intro p hp
      rcases hcover hp.2 with hs|he
      · exact False.elim (Set.disjoint_left.mp (actualComplementaryFace_pairwiseDisjoint X o hFR)
          hp.1 (hplace hs))
      · exact he
    rw [Measure.real,hz,ENNReal.toReal_zero]

theorem actualDartLensHalf_real_areas {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (d : ActualStarDart X o) :
    solidAngle.real (actualDartLensHalfPos d)=lensClosed ⟪contactStarRay d.fst,contactStarRay d.snd⟫/2 ∧
      solidAngle.real (actualDartLensHalfNeg d)=lensClosed ⟪contactStarRay d.fst,contactStarRay d.snd⟫/2 := by
  exact actual_R_lens_half_real_area _ _ _ (contactStarRay_norm d.fst) (contactStarRay_norm d.snd)
    d.adj.2.le (contactStarRay_inner_le_half hX d.fst d.snd d.adj.1)
    (actualDartLensNormal_ne_zero hX d)
    (by rw [real_inner_comm];exact rightTransportCross_orthogonal_left _ _)
    (by rw [real_inner_comm];exact rightTransportCross_orthogonal_right _ _)

theorem actual_region_negative_lens_area {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (d : ActualStarDart X o) (F : ActualComplementaryFace X o) :
    solidAngle.real (F.val∩actualDartLensHalfNeg d)=
      if F=actualDartRightRegion hX d then
        lensClosed ⟪contactStarRay d.fst,contactStarRay d.snd⟫/2 else 0 := by
  have hcover : actualDartLensHalfNeg d⊆actualDartLensStrictNeg d∪triangleEquator (actualDartLensNormal d) := by
    intro p hp
    by_cases hs : ⟪(p:Pt),actualDartLensNormal d⟫<0
    · exact Or.inl ⟨hp.1,hs⟩
    · right
      change ⟪(p:Pt),actualDartLensNormal d⟫=0
      exact le_antisymm hp.2 (le_of_not_gt hs)
  have H := assignment_restrict_region F (actualDartRightRegion hX d) _ _ _ hcover
    (actualDartLensStrictNeg_subset_rightRegion hX d)
    (solidAngle_equator_zero _ (actualDartLensNormal_ne_zero hX d))
  rwa [(actualDartLensHalf_real_areas hX d).2] at H

theorem actual_region_positive_lens_area {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (d : ActualStarDart X o) (F : ActualComplementaryFace X o) :
    solidAngle.real (F.val∩actualDartLensHalfPos d)=
      if F=actualDartRightRegion hX d.symm then
        lensClosed ⟪contactStarRay d.fst,contactStarRay d.snd⟫/2 else 0 := by
  have hcover : actualDartLensHalfPos d⊆actualDartLensStrictPos d∪triangleEquator (actualDartLensNormal d) := by
    intro p hp
    by_cases hs : 0<⟪(p:Pt),actualDartLensNormal d⟫
    · exact Or.inl ⟨hp.1,hs⟩
    · right
      change ⟪(p:Pt),actualDartLensNormal d⟫=0
      exact le_antisymm (le_of_not_gt hs) hp.2
  have H := assignment_restrict_region F (actualDartRightRegion hX d.symm) _ _ _ hcover
    (actualDartLensStrictPos_subset_reverse_rightRegion hX d)
    (solidAngle_equator_zero _ (actualDartLensNormal_ne_zero hX d))
  rwa [(actualDartLensHalf_real_areas hX d).1] at H

/-- EXACT actual full-lens area assigned to a genuine face, with both dart
sides retained. If both regions equal F, the indicator sum is TWO. -/
theorem actual_region_lens_half_account {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (d : ActualStarDart X o) (F : ActualComplementaryFace X o) :
    solidAngle.real (F.val∩unitLens (contactStarRay d.fst) (contactStarRay d.snd) (Real.sqrt (2/3)))=
      (lensClosed ⟪contactStarRay d.fst,contactStarRay d.snd⟫/2)*
        ((if F=actualDartRightRegion hX d then (1:ℝ) else 0)+
          (if F=actualDartRightRegion hX d.symm then (1:ℝ) else 0)) := by
  have hF := (actualComplementaryFace_isOpen F).measurableSet
  have H := measure_union_add_inter (μ:=solidAngle) (F.val∩actualDartLensHalfPos d)
    (hF.inter (actualRLensHalfNeg_measurable (contactStarRay d.fst)
      (contactStarRay d.snd) (actualDartLensNormal d)))
  change solidAngle ((F.val∩actualDartLensHalfPos d)∪(F.val∩actualDartLensHalfNeg d))+
    solidAngle ((F.val∩actualDartLensHalfPos d)∩(F.val∩actualDartLensHalfNeg d))=
      solidAngle (F.val∩actualDartLensHalfPos d)+solidAngle (F.val∩actualDartLensHalfNeg d) at H
  have hu : (F.val∩actualDartLensHalfPos d)∪(F.val∩actualDartLensHalfNeg d)=
      F.val∩unitLens (contactStarRay d.fst) (contactStarRay d.snd) (Real.sqrt (2/3)) := by
    rw [←Set.inter_union_distrib_left]
    congr 1
    exact actualRLensHalf_union _ _ _
  have hi : solidAngle ((F.val∩actualDartLensHalfPos d)∩(F.val∩actualDartLensHalfNeg d))=0 := by
    apply measure_mono_null _ (actualRLensHalf_seam_null (contactStarRay d.fst) (contactStarRay d.snd)
      (actualDartLensNormal d) (actualDartLensNormal_ne_zero hX d))
    intro p hp
    exact ⟨hp.1.2,hp.2.2⟩
  rw [hu,hi,add_zero] at H
  have h := congrArg ENNReal.toReal H
  rw [ENNReal.toReal_add (measure_ne_top solidAngle _) (measure_ne_top solidAngle _)] at h
  change solidAngle.real (F.val∩unitLens (contactStarRay d.fst) (contactStarRay d.snd) (Real.sqrt (2/3)))=
    solidAngle.real (F.val∩actualDartLensHalfPos d)+solidAngle.real (F.val∩actualDartLensHalfNeg d) at h
  rw [h,actual_region_positive_lens_area hX d F,actual_region_negative_lens_area hX d F]
  by_cases h1 : F=actualDartRightRegion hX d
  · by_cases h2 : F=actualDartRightRegion hX d.symm
    · simp only [if_pos h1,if_pos h2] <;> ring
    · simp only [if_pos h1,if_neg h2] <;> ring
  · by_cases h2 : F=actualDartRightRegion hX d.symm
    · simp only [if_neg h1,if_pos h2] <;> ring
    · simp only [if_neg h1,if_neg h2] <;> ring

#print axioms actualDartLensHalf_real_areas
#print axioms actual_region_negative_lens_area
#print axioms actual_region_positive_lens_area
#print axioms actual_region_lens_half_account
end
end Erdos1084.PaperBCompletion
