import PaperBCompletion.ActualSmallCapSectorCoverage

/-! EXACT per-original-vertex genuine-region corner bank, in every small
closed cap. Every cyclic occurrence is retained, including repeated region
labels and degree-one full turns. No favorable sector coverage is assumed. -/
namespace Erdos1084.PaperBCompletion
open Erdos1084.Chain3D Erdos1084.Chain3D.PaperB Set MeasureTheory Classical
open scoped BigOperators RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 600000

theorem actual_small_cap_region_corner_bank {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (u : ContactStarVertex X o) (v0 : ActualShortNeighbor u)
    (F : ActualComplementaryFace X o) (c : ℝ)
    (hc : Real.sqrt (2/3)≤c) (hc1 : c≤1) :
    solidAngle.real (F.val∩unitCap (contactStarRay u) c)=
      (1-c)*(∑i : DartAngleIndex u,(dartCyclicSectorEnd u i-dartAngleIndexValue u i)*
        (if actualCyclicSectorRegion hX u i=F then (1:ℝ) else 0)) := by
  classical
  have hc0 : 0<c := (Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<2/3)).trans_le hc
  let I : Finset (DartAngleIndex u) := Finset.univ.filter (fun i=>actualCyclicSectorRegion hX u i=F)
  let S : Set UnitDirections := ⋃i∈I,actualSmallCapSector u c i
  let A : Set UnitDirections := F.val∩unitCap (contactStarRay u) c
  let M : Set UnitDirections := {p | ((orientedTangentFrame (contactStarRay u)).symm (p:Pt)) 2=0}
  have hS : S⊆A := by
    intro p hp
    obtain ⟨i,hp⟩ := Set.mem_iUnion.mp hp
    obtain ⟨hi,hp⟩ := Set.mem_iUnion.mp hp
    have H := actualSmallCapSector_subset_region_cap hX u c hc i hp
    have he := (Finset.mem_filter.mp hi).2
    rwa [he] at H
  have hcover : A \ S⊆M := by
    rintro p ⟨⟨hpF,hpc⟩,hpS⟩
    by_contra hpm
    have hpcomp : p∈actualComplement X o := by
      obtain ⟨q,hq,he⟩ := F.property
      rw [he] at hpF
      exact actualComplementaryRegion_subset X o q hpF
    obtain ⟨i,hpi⟩ := actualSmallCapSector_coverage hX u v0 c hc p hpcomp hpc hpm
    have hpR := (actualSmallCapSector_subset_region_cap hX u c hc i hpi).1
    have he : actualCyclicSectorRegion hX u i=F := by
      by_contra hn
      exact Set.disjoint_left.mp (actualComplementaryFace_pairwiseDisjoint X o hn) hpR hpF
    exact hpS (Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩,hpi⟩⟩)
  have hn : solidAngle (A \ S)=0 := measure_mono_null hcover (actualCapSector_meridian_null _)
  have heSet : A \ (A \ S)=S := by
    ext p
    constructor
    · rintro ⟨hp,hn⟩
      by_contra hs
      exact hn ⟨hp,hs⟩
    · intro hp
      exact ⟨hS hp,fun h=>h.2 hp⟩
  have heMeasure : solidAngle S=solidAngle A := by
    have H : solidAngle (A \ (A \ S))=solidAngle A := measure_diff_null hn
    rwa [heSet] at H
  have hd : Set.PairwiseDisjoint (↑I) (actualSmallCapSector u c) := by
    intro i hi j hj hij
    exact actualSmallCapSector_pairwiseDisjoint u c hij
  have Hsum := measureReal_biUnion_finset (μ:=solidAngle) (s:=I) (f:=actualSmallCapSector u c) hd
    (fun i _=>actualSmallCapSector_measurable u c i) (fun i _=>measure_ne_top solidAngle _)
  have Hreal : solidAngle.real A=solidAngle.real S := congrArg ENNReal.toReal heMeasure.symm
  change solidAngle.real A=_
  rw [Hreal]
  change solidAngle.real (⋃i∈I,actualSmallCapSector u c i)=_
  rw [Hsum]
  simp_rw [actualSmallCapSector_real_area u c hc0 hc1]
  rw [←Finset.mul_sum]
  congr 1
  change (∑i∈Finset.univ.filter (fun i=>actualCyclicSectorRegion hX u i=F),
    (dartCyclicSectorEnd u i-dartAngleIndexValue u i))=_
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : actualCyclicSectorRegion hX u i=F
  · simp only [if_pos hi,mul_one]
  · simp only [if_neg hi,mul_zero]

#print axioms actual_small_cap_region_corner_bank
end
end Erdos1084.PaperBCompletion
