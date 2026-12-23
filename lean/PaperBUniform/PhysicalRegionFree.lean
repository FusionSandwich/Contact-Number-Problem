import PaperBUniform.CapBonferroni
import PaperBUniform.FinitePairRelabel
import PaperBUniform.PhysicalCapSectors
import PaperBUniform.PhysicalContactFree
import PaperBCompletion.ActualWholeWalkGaussBonnet

/-! The physical free area in a genuine region uses one sector
subtraction per original corner and one term per unordered cap pair. -/
namespace Erdos1084.PaperBUniform

open Classical Set MeasureTheory Chain3D Chain3D.PaperB PaperBCompletion
open scoped BigOperators RealInnerProductSpace

noncomputable section

local notation "c₀" => (100000/158731:ℝ)

def actualRegionPhysicalLensSum {X : Finset Pt} {o : Pt}
    (F : ActualComplementaryFace X o) : ℝ :=
  ∑ i : ActualRCapIndex X o, ∑ j : ActualRCapIndex X o, if i < j then
    solidAngle.real (F.val ∩ unitLens (contactStarRay (actualRCapEnumeration X o i))
      (contactStarRay (actualRCapEnumeration X o j)) c₀) else 0

theorem actual_region_physical_lens_sum_relabel {X : Finset Pt} {o : Pt} {n : ℕ}
    (F : ActualComplementaryFace X o) (v : Fin n ≃ ContactStarVertex X o) :
    actualRegionPhysicalLensSum F =
      ∑ i : Fin n, ∑ j : Fin n, if i < j then
        solidAngle.real (F.val ∩ unitLens (contactStarRay (v i)) (contactStarRay (v j)) c₀)
      else 0 := by
  let e := v.trans (actualRCapEnumeration X o).symm
  let L (i j : ActualRCapIndex X o) := solidAngle.real
    (F.val ∩ unitLens (contactStarRay (actualRCapEnumeration X o i))
      (contactStarRay (actualRCapEnumeration X o j)) c₀)
  have hL (i j : ActualRCapIndex X o) : L i j = L j i := by
    unfold L unitLens
    rw [Set.inter_comm (unitCap (contactStarRay (actualRCapEnumeration X o i)) c₀)]
  unfold actualRegionPhysicalLensSum
  symm
  simpa only [L,e,Equiv.trans_apply,Equiv.apply_symm_apply] using finite_pair_sum_relabel e L hL

theorem actual_region_physical_free_le {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (F : ActualComplementaryFace X o) :
    solidAngle.real (F.val ∩ contactFreeUnitDirections X o) ≤
      solidAngle.real F.val-(1-c₀)*actualRegionCornerAngleSum hX F+
        actualRegionPhysicalLensSum F := by
  let C (i : ActualRCapIndex X o) := unitCap (contactStarRay (actualRCapEnumeration X o i)) c₀
  let A (i : ActualRCapIndex X o) := F.val ∩ C i
  have hF : MeasurableSet F.val := (actualComplementaryFace_isOpen F).measurableSet
  have hC (i : ActualRCapIndex X o) : MeasurableSet (C i) := (unitCap_isClosed _ _).measurableSet
  have hUnion := finite_cap_union_bonferroni solidAngle _ A (fun i => hF.inter (hC i))
  have hSplit := measureReal_inter_add_sdiff (μ := solidAngle) (s := F.val)
    (MeasurableSet.iUnion hC) (measure_ne_top solidAngle F.val)
  change solidAngle.real (F.val ∩ (⋃ i, C i)) +
    solidAngle.real (F.val ∩ (⋃ i, C i)ᶜ) = solidAngle.real F.val at hSplit
  rw [Set.inter_iUnion] at hSplit
  change solidAngle.real (⋃ i, A i) + _ = _ at hSplit
  have hPairs : finiteCapPairSum solidAngle A = actualRegionPhysicalLensSum F := by
    unfold finiteCapPairSum actualRegionPhysicalLensSum
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    have hSet : A i ∩ A j = F.val ∩
        unitLens (contactStarRay (actualRCapEnumeration X o i))
          (contactStarRay (actualRCapEnumeration X o j)) c₀ := by
      ext p
      simp only [A,C,unitLens,Set.mem_inter_iff]
      tauto
    simp only [hSet,Measure.real]
  rw [hPairs] at hUnion
  have hCorners : (1-c₀)*actualRegionCornerAngleSum hX F ≤ ∑ i, solidAngle.real (A i) := by
    unfold actualRegionCornerAngleSum
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ =>
      actual_region_physical_cap_sector_lower hX (actualRCapEnumeration X o i) F)
  have hFree := actual_region_contact_free_le_closed_cap_complement
    (actualRCapEnumeration X o) F.val
  change solidAngle.real (F.val ∩ contactFreeUnitDirections X o) ≤
    solidAngle.real (F.val ∩ (⋃ i, C i)ᶜ) at hFree
  linarith only [hUnion,hSplit,hCorners,hFree]

theorem actual_whole_walk_physical_free_le {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) [Nontrivial (ContactStarVertex X o)]
    (hconn : (contactShortGraph X o).Connected) (F : ActualComplementaryFace X o) :
    solidAngle.real (F.val ∩ contactFreeUnitDirections X o) ≤
      c₀*solidAngle.real F.val-((actualWholeWalkLength hX F:ℝ)-2)*Real.pi*(1-c₀)+
        actualRegionPhysicalLensSum F := by
  have hGB := actualWholeWalk_gaussBonnet_orbit hX hconn F
  rw [←actualWholeWalkLength_eq_orbitLength hX hconn F] at hGB
  have hAngle : actualRegionCornerAngleSum hX F = solidAngle.real F.val+
      ((actualWholeWalkLength hX F:ℝ)-2)*Real.pi := by linarith only [hGB]
  have H := actual_region_physical_free_le hX F
  rw [hAngle] at H
  calc
    _ ≤ solidAngle.real F.val-
        (1-c₀)*(solidAngle.real F.val+((actualWholeWalkLength hX F:ℝ)-2)*Real.pi)+
        actualRegionPhysicalLensSum F := H
    _ = _ := by ring

#print axioms actual_region_physical_free_le
#print axioms actual_whole_walk_physical_free_le

end
end Erdos1084.PaperBUniform
