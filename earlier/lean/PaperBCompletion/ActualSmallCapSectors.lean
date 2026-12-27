import PaperBCompletion.ActualRegionCapSectors

/-! The original actual cyclic sectors in ARBITRARILY SMALL closed caps.
Only their null axis is removed; area and genuine region placement are
derived from the already qualified actual arbitrary-azimuth cap formula. -/
namespace Erdos1084.PaperBCompletion
open Erdos1084.Chain3D Erdos1084.Chain3D.PaperB Set MeasureTheory Classical
open scoped BigOperators RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 400000

def actualSmallCapSector {X : Finset Pt} {o : Pt}
    (u : ContactStarVertex X o) (c : ℝ) (i : DartAngleIndex u) : Set UnitDirections :=
  regionCapFramed (contactStarRay u) c (regionCyclicAzimuth u i) \ regionCapAxis (contactStarRay u)

theorem actualSmallCapSector_measurable {X : Finset Pt} {o : Pt}
    (u : ContactStarVertex X o) (c : ℝ) (i : DartAngleIndex u) :
    MeasurableSet (actualSmallCapSector u c i) :=
  ((regionAzimuthUnit_measurable c _ (regionCyclicAzimuth_measurable u i)).preimage
    (triangleSphereMap_continuous _).measurable).diff (regionCapAxis_measurable _)

theorem actualSmallCapSector_real_area {X : Finset Pt} {o : Pt}
    (u : ContactStarVertex X o) (c : ℝ) (hc0 : 0<c) (hc1 : c≤1) (i : DartAngleIndex u) :
    solidAngle.real (actualSmallCapSector u c i)=
      (1-c)*(dartCyclicSectorEnd u i-dartAngleIndexValue u i) := by
  change (solidAngle (regionCapFramed (contactStarRay u) c (regionCyclicAzimuth u i) \
    regionCapAxis (contactStarRay u))).toReal=_
  rw [measure_diff_null (regionCapAxis_null _)]
  change solidAngle.real (regionCapFramed (contactStarRay u) c (regionCyclicAzimuth u i))=_
  rw [regionCapFramed_real_area _ (contactStarRay_norm u) c hc0 hc1 _
      (regionCyclicAzimuth_measurable u i) (regionCyclicAzimuth_subset_chart u i),
    regionCyclicAzimuth_real_length]

theorem actualSmallCapSector_subset_R_sector {X : Finset Pt} {o : Pt}
    (u : ContactStarVertex X o) (c : ℝ) (hc : Real.sqrt (2/3)≤c) (i : DartAngleIndex u) :
    actualSmallCapSector u c i⊆actualRegionCapSector u i := by
  intro p hp
  have H := (regionCapFramed_mem_iff _ (contactStarRay_norm u) c _ p).mp hp.1
  refine ⟨?_,hp.2⟩
  exact (regionCapFramed_mem_iff _ (contactStarRay_norm u) _ _ p).mpr ⟨hc.trans H.1,H.2⟩

theorem actualSmallCapSector_subset_region_cap {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (u : ContactStarVertex X o) (c : ℝ)
    (hc : Real.sqrt (2/3)≤c) (i : DartAngleIndex u) :
    actualSmallCapSector u c i⊆(actualCyclicSectorRegion hX u i).val∩unitCap (contactStarRay u) c := by
  intro p hp
  have H := actualRegionCapSector_subset_region_cap hX u i
    (actualSmallCapSector_subset_R_sector u c hc i hp)
  exact ⟨H.1,((regionCapFramed_mem_iff _ (contactStarRay_norm u) c _ p).mp hp.1).1⟩

theorem actualSmallCapSector_pairwiseDisjoint {X : Finset Pt} {o : Pt}
    (u : ContactStarVertex X o) (c : ℝ) :
    Pairwise (fun i j : DartAngleIndex u=>Disjoint (actualSmallCapSector u c i) (actualSmallCapSector u c j)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro p hp hq
  have hi := ((regionCapFramed_mem_iff _ (contactStarRay_norm u) c _ p).mp hp.1).2
  have hj := ((regionCapFramed_mem_iff _ (contactStarRay_norm u) c _ p).mp hq.1).2
  exact Set.disjoint_left.mp (regionCyclicAzimuth_pairwiseDisjoint u hij) hi hj

#print axioms actualSmallCapSector_measurable
#print axioms actualSmallCapSector_real_area
#print axioms actualSmallCapSector_subset_R_sector
#print axioms actualSmallCapSector_subset_region_cap
#print axioms actualSmallCapSector_pairwiseDisjoint
end
end Erdos1084.PaperBCompletion
