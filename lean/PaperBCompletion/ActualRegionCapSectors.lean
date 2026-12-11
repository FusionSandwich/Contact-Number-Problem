import PaperBCompletion.ActualRegionCapSectorsPlacement

/-! Actual per-region cap-sector LOWER bound. The sum is over ORIGINAL gap
indices, retaining multiple sectors of the SAME actual region. No converse
cap coverage, supplied sector area or favorable placement is assumed. -/
namespace Erdos1084.PaperBCompletion
open Set MeasureTheory Erdos1084.Chain3D Erdos1084.Chain3D.PaperB Classical
open scoped BigOperators
noncomputable section

/-- The desired bound also holds at valence zero as the empty sum. -/
theorem actual_region_R_cap_sector_lower_bound {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (u : ContactStarVertex X o) (F : ActualComplementaryFace X o) :
    (1-Real.sqrt (2/3))*(∑ i : DartAngleIndex u,
      (dartCyclicSectorEnd u i-dartAngleIndexValue u i)*
        (if actualCyclicSectorRegion hX u i=F then (1:ℝ) else 0))≤
      solidAngle.real (F.val∩actualRCap u) := by
  classical
  let I : Finset (DartAngleIndex u) := Finset.univ.filter (fun i=>actualCyclicSectorRegion hX u i=F)
  have hd : Set.PairwiseDisjoint (↑I) (actualRegionCapSector u) := by
    intro i hi j hj hij
    exact actualRegionCapSector_pairwiseDisjoint u hij
  have Hsum := measureReal_biUnion_finset (μ:=solidAngle) (s:=I) (f:=actualRegionCapSector u) hd
    (fun i _=>actualRegionCapSector_measurable u i) (fun i _=>measure_ne_top solidAngle _)
  have hsub : (⋃i∈I,actualRegionCapSector u i)⊆F.val∩actualRCap u := by
    intro p hp
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hp
    obtain ⟨hiI,hpS⟩ := Set.mem_iUnion.mp hi
    have H := actualRegionCapSector_subset_region_cap hX u i hpS
    have heq : actualCyclicSectorRegion hX u i=F := (Finset.mem_filter.mp hiI).2
    rwa [heq] at H
  have H : solidAngle.real (⋃i∈I,actualRegionCapSector u i)≤solidAngle.real (F.val∩actualRCap u) :=
    measureReal_mono hsub
  rw [Hsum] at H
  have heq : (∑ i∈I,solidAngle.real (actualRegionCapSector u i))=
      (1-Real.sqrt (2/3))*(∑ i : DartAngleIndex u,
        (dartCyclicSectorEnd u i-dartAngleIndexValue u i)*
          (if actualCyclicSectorRegion hX u i=F then (1:ℝ) else 0)) := by
    simp_rw [actualRegionCapSector_real_area]
    rw [←Finset.mul_sum]
    congr 1
    change (∑ i∈Finset.univ.filter (fun i=>actualCyclicSectorRegion hX u i=F),
      (dartCyclicSectorEnd u i-dartAngleIndexValue u i))=_
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : actualCyclicSectorRegion hX u i=F
    · simp only [if_pos hi,mul_one]
    · simp only [if_neg hi,mul_zero]
  rw [heq] at H
  exact H

#print axioms actual_region_R_cap_sector_lower_bound
end
end Erdos1084.PaperBCompletion
