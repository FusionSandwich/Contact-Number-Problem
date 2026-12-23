import PaperBCompletion.ActualWholeWalkWeights
import PaperBCompletion.ActualRegionalGirardAngles
import PaperBCompletion.ActualRegionalAuxiliaryCornerBank
import PaperBCompletion.ActualStrictArcSideLabelsMain

/-! Weighted subdivision of the ACTUAL original trace angle bank. Every
original contact is retained once; each strict inserted original-arc vertex
contributes pi for each of the two actual original dart sides at the region. -/
namespace Erdos1084.PaperBCompletion
open Set Erdos1084.Chain3D Erdos1084.Chain3D.PaperB Classical
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
variable {X : Finset Pt} {o : Pt}

theorem actualWholeWalk_trace_vertex_sum (hX : UnitSeparated X) (g : Pt→ℝ) :
    (∑q∈actualTraceMeshVertices (o:=o) hX,g q)=
      (∑u : ContactStarVertex X o,g (contactStarRay u))+
      ∑e : ActualSubdivisionOriginalEdge X o,
        ∑q∈actualArcStrictMeshVertices hX (actualSubdivisionOriginalDart e),g q := by
  rw [actualTraceMeshVertices_parts,Finset.sum_union]
  · rw [Finset.sum_biUnion]
    · congr 1
      exact Finset.sum_image (fun a _ b _ h=>contactStarRay_injective X o h)
    · intro e _ f _ hne
      exact actualSubdivisionStrictParts_disjoint hX e f hne
  · apply Finset.disjoint_left.mpr
    intro p hp hq
    obtain ⟨e,_,he⟩ := Finset.mem_biUnion.mp hq
    exact Finset.disjoint_left.mp (actualSubdivisionOriginal_strict_disjoint hX
      (actualSubdivisionOriginalDart e)) hp he

theorem actualWholeWalk_strict_vertex_bank (hX : UnitSeparated X)
    [Fintype (ActualOriginalMeshFacet (o:=o) hX)] [Nontrivial (ContactStarVertex X o)]
    (hconn : (contactShortGraph X o).Connected) (F : ActualComplementaryFace X o)
    (e : ActualSubdivisionOriginalEdge X o) (q : Pt)
    (hq : q∈actualArcStrictMeshVertices hX (actualSubdivisionOriginalDart e)) :
    (∑i : ActualRegionalMeshFacet hX (actualComplementaryFaceAuxLabel hX F),
      finiteMeshIncidentAngle q (actualRegionalMeshTriple hX (actualComplementaryFaceAuxLabel hX F) i))=
      Real.pi*(actualWholeWalkEdgeWeight hX e F:ℝ) := by
  obtain ⟨hqV,hqArc,hq0,hq1⟩ := (actualArcStrictMeshVertices_mem_iff hX _ q).mp hq
  let p : UnitDirections := ⟨q,by simpa only [Metric.mem_sphere,dist_zero_right] using
    actualTraceSubdivision_vertex_norm hX q hqV⟩
  have hqGlobal : q∈finiteMeshVertexFinset (actualMeshFacetTriple (actualOriginalPlaneMesh (o:=o) hX)) := by
    rw [←actualSubdivisionMeshVertices_eq hX]
    exact hqV
  obtain ⟨c0,Fp,Fn,hc0,hc1,hpos,hneg,Hbank⟩ := actualRegional_auxiliary_corner_bank hX hconn
    (actualSubdivisionOriginalDart e) p hqArc hq0 hq1 hqGlobal
  have Hside := actual_strict_arc_cap_side_indicators hX (actualSubdivisionOriginalDart e) p
    hqArc hq0 hq1 c0 hc0 hc1 Fp Fn hpos hneg F
  calc
    _=Real.pi*((if F=Fp then (1:ℝ) else 0)+(if F=Fn then (1:ℝ) else 0)) := Hbank F
    _=Real.pi*(actualWholeWalkEdgeWeight hX e F:ℝ) := by
      rw [Hside,actualWholeWalkEdgeWeight_cast]

theorem actualWholeWalk_original_vertex_bank (hX : UnitSeparated X)
    [Fintype (ActualOriginalMeshFacet (o:=o) hX)] [Nontrivial (ContactStarVertex X o)]
    (hconn : (contactShortGraph X o).Connected) (F : ActualComplementaryFace X o) :
    (∑u : ContactStarVertex X o,
      ∑i : ActualRegionalMeshFacet hX (actualComplementaryFaceAuxLabel hX F),
        finiteMeshIncidentAngle (contactStarRay u)
          (actualRegionalMeshTriple hX (actualComplementaryFaceAuxLabel hX F) i))=
      actualRegionCornerAngleSum hX F := by
  have H := (actualRCapEnumeration X o).sum_comp (fun u : ContactStarVertex X o=>
    ∑i : ActualRegionalMeshFacet hX (actualComplementaryFaceAuxLabel hX F),
      finiteMeshIncidentAngle (contactStarRay u)
        (actualRegionalMeshTriple hX (actualComplementaryFaceAuxLabel hX F) i))
  rw [←H]
  exact Finset.sum_congr rfl (fun k _=>actualRegional_original_corner_bank_of_connected hX hconn _ F)

theorem actualRegional_weighted_subdivision_corner_bank (hX : UnitSeparated X)
    [Fintype (ActualOriginalMeshFacet (o:=o) hX)] [Nontrivial (ContactStarVertex X o)]
    (hconn : (contactShortGraph X o).Connected) (F : ActualComplementaryFace X o) :
    actualRegionalTraceCornerBank hX (actualComplementaryFaceAuxLabel hX F)=
      actualRegionCornerAngleSum hX F+Real.pi*
        ∑e : ActualSubdivisionOriginalEdge X o,
          (actualWholeWalkInsertedCount hX e:ℝ)*(actualWholeWalkEdgeWeight hX e F:ℝ) := by
  let D := actualComplementaryFaceAuxLabel hX F
  let g := fun q=>∑i : ActualRegionalMeshFacet hX D,
    finiteMeshIncidentAngle q (actualRegionalMeshTriple hX D i)
  have Htrace : actualRegionalTraceCornerBank hX D=∑q∈actualTraceMeshVertices (o:=o) hX,g q := by
    unfold actualRegionalTraceCornerBank actualTraceMeshVertices
    rw [actualSubdivisionMeshVertices_eq hX]
  rw [Htrace,actualWholeWalk_trace_vertex_sum hX g]
  change (∑u : ContactStarVertex X o,g (contactStarRay u))+
    (∑e : ActualSubdivisionOriginalEdge X o,∑q∈actualArcStrictMeshVertices hX (actualSubdivisionOriginalDart e),g q)=_
  rw [actualWholeWalk_original_vertex_bank hX hconn F]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  calc
    _=∑q∈actualArcStrictMeshVertices hX (actualSubdivisionOriginalDart e),
      Real.pi*(actualWholeWalkEdgeWeight hX e F:ℝ) :=
      Finset.sum_congr rfl (fun q hq=>actualWholeWalk_strict_vertex_bank hX hconn F e q hq)
    _=_ := by simp only [Finset.sum_const,nsmul_eq_mul,actualWholeWalkInsertedCount];ring

#print axioms actualWholeWalk_trace_vertex_sum
#print axioms actualWholeWalk_strict_vertex_bank
#print axioms actualRegional_weighted_subdivision_corner_bank
end
end Erdos1084.PaperBCompletion
