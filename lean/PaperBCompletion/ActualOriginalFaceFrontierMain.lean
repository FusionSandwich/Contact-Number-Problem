import PaperBCompletion.ActualOriginalFaceFrontierStrict

/-! The ACTUAL intrinsic frontier is covered by ALL original dart arcs
whose actual right region is F. Repeated endpoints and bridge sides remain. -/
namespace Erdos1084.PaperBCompletion
open Set Erdos1084.Chain3D Erdos1084.Chain3D.PaperB Classical
noncomputable section

def actualOriginalFaceArcUnion {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (F : ActualComplementaryFace X o) : Set UnitDirections :=
  ⋃d : ActualWholeWalkFaceDart hX F,sphericalMinorArc (contactStarRay d.val.fst) (contactStarRay d.val.snd)

theorem actual_original_face_frontier_cover {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    [Nontrivial (ContactStarVertex X o)] (hconn : (contactShortGraph X o).Connected)
    (F : ActualComplementaryFace X o) : frontier F.val⊆actualOriginalFaceArcUnion hX F := by
  intro p hpF
  have hpTrace := actualRegion_frontier_subset_trace F hpF
  have hVertex (u : ContactStarVertex X o) (he : p=complementaryVertexDirection u) :
      p∈actualOriginalFaceArcUnion hX F := by
    have huF : complementaryVertexDirection u∈frontier F.val := by rwa [he] at hpF
    obtain ⟨d,hd⟩ := actual_original_vertex_frontier_dart hX hconn F u huF
    exact Set.mem_iUnion.mpr ⟨d,by rwa [he]⟩
  rcases hpTrace with hV|hA
  · obtain ⟨u,hu⟩ := hV
    exact hVertex u hu.symm
  · obtain ⟨d,hd⟩ := Set.mem_iUnion.mp hA
    by_cases hp0 : p.val=contactStarRay d.fst
    · exact hVertex d.fst (Subtype.ext hp0)
    by_cases hp1 : p.val=contactStarRay d.snd
    · exact hVertex d.snd (Subtype.ext hp1)
    obtain ⟨e,he⟩ := actual_original_strict_arc_frontier_dart hX F p hpF d hd hp0 hp1
    exact Set.mem_iUnion.mpr ⟨e,he⟩

theorem actual_whole_walk_face_dart_nonempty {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    [Nontrivial (ContactStarVertex X o)] (hconn : (contactShortGraph X o).Connected)
    (F : ActualComplementaryFace X o) : Nonempty (ActualWholeWalkFaceDart hX F) := by
  let u : ContactStarVertex X o := Classical.choice hconn.nonempty
  obtain ⟨p,hp⟩ := actualRegion_frontier_nonempty F u
  obtain ⟨d,_⟩ := Set.mem_iUnion.mp (actual_original_face_frontier_cover hX hconn F hp)
  exact ⟨d⟩

#print axioms actual_original_face_frontier_cover
#print axioms actual_whole_walk_face_dart_nonempty
end
end Erdos1084.PaperBCompletion
