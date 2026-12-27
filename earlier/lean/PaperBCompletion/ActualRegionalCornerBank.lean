import PaperBCompletion.FiniteProperMeshUniformCornerCaps
import PaperBCompletion.ActualRegionalMeasure
import PaperBCompletion.ActualSmallCapCornerBank

/-! The literal regional mesh corner bank at an ORIGINAL vertex equals
the full original cyclic-gap bank. Actual small-cap measures derive this
registration; repeated occurrences and a full-turn gap are retained. -/
namespace Erdos1084.PaperBCompletion
open Erdos1084.Chain3D Erdos1084.Chain3D.PaperB Set MeasureTheory Classical
open scoped BigOperators RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 4096

theorem actualRegional_original_corner_bank {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) [Nontrivial (ContactStarVertex X o)]
    (hconn : (contactShortGraph X o).Connected)
    (u : ContactStarVertex X o) (v0 : ActualShortNeighbor u)
    (F : ActualComplementaryFace X o) :
    (∑i : ActualRegionalMeshFacet hX (actualComplementaryFaceAuxLabel hX F),
      finiteMeshIncidentAngle (contactStarRay u)
        (actualRegionalMeshTriple hX (actualComplementaryFaceAuxLabel hX F) i))=
    ∑i : DartAngleIndex u,(dartCyclicSectorEnd u i-dartAngleIndexValue u i)*
      (if actualCyclicSectorRegion hX u i=F then (1:ℝ) else 0) := by
  classical
  let C := actualOriginalPlaneMesh (o:=o) hX
  let T := actualMeshFacetTriple C
  letI : Fintype (ActualOriginalMeshFacet (o:=o) hX) := Fintype.ofFinite _
  have hu : ∃i : ActualOriginalMeshFacet (o:=o) hX,
      contactStarRay u∈finiteMeshTripleVertices (T i) :=
    (finiteMesh_vertexFinset_mem T _).mp (actualMesh_original_contact_zero_anchor hX u).1
  obtain ⟨c0,hc0,hc1,H⟩ := finiteProperMesh_uniform_corner_cap_area T
    (actualMeshFacetTriple_proper C) (actualMeshFacetTriple_conforming C) (contactStarRay u) hu
  have hγ : Real.sqrt (2/3)<1 := by
    have Hsq := Real.sq_sqrt (by norm_num : (0:ℝ)≤2/3)
    have Hpos := Real.sqrt_nonneg (2/3:ℝ)
    nlinarith only [Hsq,Hpos]
  let c : ℝ := (1+max c0 (Real.sqrt (2/3)))/2
  have hmax : max c0 (Real.sqrt (2/3))<1 := max_lt hc1 hγ
  have hc : c<1 := by dsimp only [c];linarith only [hmax]
  have hmaxc : max c0 (Real.sqrt (2/3))≤c := by dsimp only [c];linarith only [hmax]
  have hc0c : c0≤c := (le_max_left _ _).trans hmaxc
  have hγc : Real.sqrt (2/3)≤c := (le_max_right _ _).trans hmaxc
  have HA := actualRegional_real_inter_genuineFace hX hconn F
    (unitCap (contactStarRay u) c) (unitCap_isClosed _ _).measurableSet
  have HB := actual_small_cap_region_corner_bank hX u v0 F c hγc hc.le
  rw [Set.inter_comm] at HB
  have HE :
      (1-c)*(∑i : ActualRegionalMeshFacet hX (actualComplementaryFaceAuxLabel hX F),
        finiteMeshIncidentAngle (contactStarRay u)
          (actualRegionalMeshTriple hX (actualComplementaryFaceAuxLabel hX F) i))=
      (1-c)*(∑i : DartAngleIndex u,(dartCyclicSectorEnd u i-dartAngleIndexValue u i)*
        (if actualCyclicSectorRegion hX u i=F then (1:ℝ) else 0)) := by
    calc
      _=∑i : ActualRegionalMeshFacet hX (actualComplementaryFaceAuxLabel hX F),
        (1-c)*finiteMeshIncidentAngle (contactStarRay u)
          (actualRegionalMeshTriple hX (actualComplementaryFaceAuxLabel hX F) i) :=
        Finset.mul_sum _ _ _
      _=∑i : ActualRegionalMeshFacet hX (actualComplementaryFaceAuxLabel hX F),
        solidAngle.real (unitCap (contactStarRay u) c∩
          sphericalMinorTriangle (actualRegionalMeshTriple hX (actualComplementaryFaceAuxLabel hX F) i).1
            (actualRegionalMeshTriple hX (actualComplementaryFaceAuxLabel hX F) i).2.1
            (actualRegionalMeshTriple hX (actualComplementaryFaceAuxLabel hX F) i).2.2) :=
        Finset.sum_congr rfl (fun i _=>(H c hc0c hc.le i.val).symm)
      _=solidAngle.real (unitCap (contactStarRay u) c∩F.val) := HA.symm
      _=_ := HB
  exact mul_left_cancel₀ (sub_pos.mpr hc).ne' HE

/-- Connected nontrivial original geometry supplies its own genuine
neighbor, so the final registration has no additional neighbor premise. -/
theorem actualRegional_original_corner_bank_of_connected {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) [Nontrivial (ContactStarVertex X o)]
    (hconn : (contactShortGraph X o).Connected)
    (u : ContactStarVertex X o) (F : ActualComplementaryFace X o) :
    (∑i : ActualRegionalMeshFacet hX (actualComplementaryFaceAuxLabel hX F),
      finiteMeshIncidentAngle (contactStarRay u)
        (actualRegionalMeshTriple hX (actualComplementaryFaceAuxLabel hX F) i))=
    ∑i : DartAngleIndex u,(dartCyclicSectorEnd u i-dartAngleIndexValue u i)*
      (if actualCyclicSectorRegion hX u i=F then (1:ℝ) else 0) := by
  classical
  obtain ⟨v,hvu⟩ := exists_ne u
  obtain ⟨p⟩ := hconn u v
  cases p with
  | nil=>exact False.elim (hvu rfl)
  | cons h p=>exact actualRegional_original_corner_bank hX hconn u ⟨_,h⟩ F

#print axioms actualRegional_original_corner_bank
#print axioms actualRegional_original_corner_bank_of_connected
end
end Erdos1084.PaperBCompletion
