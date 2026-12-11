import PaperBCompletion.ActualStrictArcSideLabelsMain
import PaperBCompletion.ActualWholeWalkWeights
import PaperBCompletion.ActualDartRegionSurjective

/-! Actual original vertices on a genuine frontier lie on an ORIGINAL
dart arc whose actual right region is that genuine region. -/
namespace Erdos1084.PaperBCompletion
open Set Erdos1084.Chain3D Erdos1084.Chain3D.PaperB Classical
open scoped RealInnerProductSpace
noncomputable section

theorem originalFrontier_face_subset_complement {X : Finset Pt} {o : Pt}
    (F : ActualComplementaryFace X o) : F.val⊆actualComplement X o := by
  obtain ⟨p,_,hF⟩ := F.property
  rw [hF]
  exact actualComplementaryRegion_subset X o p

theorem originalFrontier_region_eq_of_mem {X : Finset Pt} {o : Pt}
    (F G : ActualComplementaryFace X o) (p : UnitDirections) (hpF : p∈F.val) (hpG : p∈G.val) : F=G := by
  by_contra hn
  exact Set.disjoint_left.mp (actualComplementaryFace_pairwiseDisjoint X o hn) hpF hpG

theorem originalFrontier_connected_neighbor {X : Finset Pt} {o : Pt}
    [Nontrivial (ContactStarVertex X o)] (hconn : (contactShortGraph X o).Connected)
    (u : ContactStarVertex X o) : ∃v : ContactStarVertex X o,(contactShortGraph X o).Adj u v := by
  obtain ⟨v,hvu⟩ := exists_ne u
  obtain ⟨p⟩ := hconn u v
  cases p with
  | nil => exact False.elim (hvu rfl)
  | cons h p => exact ⟨_,h⟩

theorem actual_original_vertex_frontier_dart {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    [Nontrivial (ContactStarVertex X o)] (hconn : (contactShortGraph X o).Connected)
    (F : ActualComplementaryFace X o) (u : ContactStarVertex X o)
    (hu : complementaryVertexDirection u∈frontier F.val) :
    ∃d : ActualWholeWalkFaceDart hX F,
      complementaryVertexDirection u∈sphericalMinorArc (contactStarRay d.val.fst) (contactStarRay d.val.snd) := by
  let U : Set UnitDirections := {q|(4/5:ℝ)<⟪contactStarRay u,(q:Pt)⟫}
  have hU : IsOpen U := isOpen_lt continuous_const (continuous_const.inner continuous_subtype_val)
  have huU : complementaryVertexDirection u∈U := by
    change (4/5:ℝ)<⟪contactStarRay u,contactStarRay u⟫
    rw [real_inner_self_eq_norm_sq,contactStarRay_norm]
    norm_num
  obtain ⟨q,hqU,hqF⟩ := mem_closure_iff.mp (frontier_subset_closure hu) U hU huU
  obtain ⟨v,huv⟩ := originalFrontier_connected_neighbor hconn u
  obtain ⟨i,hqi⟩ := rightSurjective_point_in_cyclicSector hX u ⟨v,huv⟩ q
    (originalFrontier_face_subset_complement F hqF) hqU
  have hFi : F=actualCyclicSectorRegion hX u i := originalFrontier_region_eq_of_mem F _ q hqF hqi
  let w : ActualShortNeighbor u := (actualNeighborIndexEquiv hX u).symm i
  let d : ActualStarDart X o := ⟨(w.val,u),(contactShortGraph X o).adj_symm w.property⟩
  have hdR : actualDartRightRegion hX d=actualCyclicSectorRegion hX u i := by
    change actualCyclicSectorRegion hX u (actualNeighborIndexEquiv hX u
      ((actualNeighborIndexEquiv hX u).symm i))=actualCyclicSectorRegion hX u i
    rw [Equiv.apply_symm_apply]
  refine ⟨⟨d,hFi.trans hdR.symm⟩,?_⟩
  refine ⟨0,1,by norm_num,by norm_num,by norm_num,?_⟩
  simp [d,rayPoint,contactStarRay_norm,complementaryVertexDirection]

#print axioms originalFrontier_face_subset_complement
#print axioms originalFrontier_region_eq_of_mem
#print axioms originalFrontier_connected_neighbor
#print axioms actual_original_vertex_frontier_dart
end
end Erdos1084.PaperBCompletion
