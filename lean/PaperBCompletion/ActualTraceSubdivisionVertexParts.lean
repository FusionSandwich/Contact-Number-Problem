import PaperBCompletion.ActualTraceSubdivisionOriginalEdges

/-! Disjoint original-vertex and strict-original-arc vertex parts of the
ACTUAL trace subcomplex. Isolated original vertices are retained. -/
namespace Erdos1084.PaperBCompletion
open Set Erdos1084.Chain3D Erdos1084.Chain3D.PaperB Classical
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 600000

def actualSubdivisionOriginalRays (X : Finset Pt) (o : Pt) : Finset Pt :=
  Finset.univ.image (contactStarRay (X:=X) (o:=o))

def actualTraceMeshVertices {X : Finset Pt} {o : Pt} (hX : UnitSeparated X) : Finset Pt :=
  (actualSubdivisionMeshVertices (o:=o) hX).filter (fun p=>p∈Subtype.val '' actualSphericalTrace X o)

theorem actualSubdivisionOriginalRays_card (X : Finset Pt) (o : Pt) :
    (actualSubdivisionOriginalRays X o).card=Fintype.card (ContactStarVertex X o) := by
  rw [actualSubdivisionOriginalRays,Finset.card_image_of_injective _ (contactStarRay_injective X o)]
  simp

theorem actualSubdivisionStrictParts_disjoint {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (e f : ActualSubdivisionOriginalEdge X o) (hef : e≠f) :
    Disjoint (actualArcStrictMeshVertices hX (actualSubdivisionOriginalDart e))
      (actualArcStrictMeshVertices hX (actualSubdivisionOriginalDart f)) := by
  apply Finset.disjoint_left.mpr
  intro p hp hq
  obtain ⟨_,hpA,hp0,hp1⟩ := (actualArcStrictMeshVertices_mem_iff hX _ p).mp hp
  obtain ⟨_,hqA,_,_⟩ := (actualArcStrictMeshVertices_mem_iff hX _ p).mp hq
  exact hef (actualSubdivisionOriginalDart_unique f e
    (actualTraceSubdivision_strict_arc_unique hX _ _ p hpA hqA hp0 hp1)).symm

theorem actualSubdivisionOriginal_strict_disjoint {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (d : ActualStarDart X o) :
    Disjoint (actualSubdivisionOriginalRays X o) (actualArcStrictMeshVertices hX d) := by
  apply Finset.disjoint_left.mpr
  intro p hp hq
  obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨_,hqA,hq0,hq1⟩ := (actualArcStrictMeshVertices_mem_iff hX d _).mp hq
  rcases actualTraceSubdivision_original_vertex_on_arc hX d u hqA with H|H
  · exact hq0 (congrArg contactStarRay H)
  · exact hq1 (congrArg contactStarRay H)

theorem actualTraceMeshVertices_parts {X : Finset Pt} {o : Pt} (hX : UnitSeparated X) :
    actualTraceMeshVertices (o:=o) hX = actualSubdivisionOriginalRays X o ∪
      Finset.univ.biUnion (fun e : ActualSubdivisionOriginalEdge X o=>
        actualArcStrictMeshVertices hX (actualSubdivisionOriginalDart e)) := by
  ext p
  constructor
  · intro hp
    obtain ⟨hpV,pu,hpu,hpueq⟩ := Finset.mem_filter.mp hp
    have hpuval : (pu:Pt)=p := hpueq
    rcases hpu with hOrig|hArc
    · apply Finset.mem_union.mpr
      apply Or.inl
      obtain ⟨u,hu⟩ := hOrig
      exact Finset.mem_image.mpr ⟨u,Finset.mem_univ _,(congrArg Subtype.val hu).trans hpuval⟩
    · obtain ⟨d,hd⟩ := Set.mem_iUnion.mp hArc
      have hpA : p∈contactShortArc d.fst d.snd := by
        change (pu:Pt)∈contactShortArc d.fst d.snd at hd
        rwa [hpuval] at hd
      by_cases hp0 : p=contactStarRay d.fst
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨d.fst,Finset.mem_univ _,hp0.symm⟩))
      by_cases hp1 : p=contactStarRay d.snd
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨d.snd,Finset.mem_univ _,hp1.symm⟩))
      obtain ⟨e,he⟩ := actualSubdivisionOriginalDart_covers d
      apply Finset.mem_union.mpr
      apply Or.inr
      apply Finset.mem_biUnion.mpr
      refine ⟨e,Finset.mem_univ _,(actualArcStrictMeshVertices_mem_iff hX _ p).mpr ?_⟩
      rcases he with ⟨h0,h1⟩|⟨h0,h1⟩
      · rw [h0,h1];exact ⟨hpV,hpA,hp0,hp1⟩
      · rw [h0,h1,actualTraceSubdivision_arc_comm d.snd d.fst]
        exact ⟨hpV,hpA,hp1,hp0⟩
  · intro hp
    rcases Finset.mem_union.mp hp with hp|hp
    · obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hp
      apply Finset.mem_filter.mpr
      refine ⟨actualTraceSubdivision_original_vertex hX u,?_⟩
      let pu : UnitDirections := ⟨contactStarRay u,by simpa only [Metric.mem_sphere,dist_zero_right] using contactStarRay_norm u⟩
      exact ⟨pu,Or.inl ⟨u,rfl⟩,rfl⟩
    · obtain ⟨e,_,hp⟩ := Finset.mem_biUnion.mp hp
      obtain ⟨hpV,hpA,_,_⟩ := (actualArcStrictMeshVertices_mem_iff hX _ p).mp hp
      apply Finset.mem_filter.mpr
      refine ⟨hpV,?_⟩
      let pu : UnitDirections := ⟨p,by simpa only [Metric.mem_sphere,dist_zero_right] using actualTraceSubdivision_vertex_norm hX p hpV⟩
      exact ⟨pu,Or.inr (Set.mem_iUnion.mpr ⟨actualSubdivisionOriginalDart e,hpA⟩),rfl⟩

theorem actualTraceMeshVertices_card {X : Finset Pt} {o : Pt} (hX : UnitSeparated X) :
    (actualTraceMeshVertices (o:=o) hX).card=Fintype.card (ContactStarVertex X o)+
      ∑e : ActualSubdivisionOriginalEdge X o,(actualArcStrictMeshVertices hX (actualSubdivisionOriginalDart e)).card := by
  rw [actualTraceMeshVertices_parts]
  rw [Finset.card_union_of_disjoint]
  · rw [actualSubdivisionOriginalRays_card,Finset.card_biUnion]
    intro e _ f _ hef
    exact actualSubdivisionStrictParts_disjoint hX e f hef
  · apply Finset.disjoint_left.mpr
    intro p hp hq
    obtain ⟨e,_,he⟩ := Finset.mem_biUnion.mp hq
    exact Finset.disjoint_left.mp (actualSubdivisionOriginal_strict_disjoint hX (actualSubdivisionOriginalDart e)) hp he

#print axioms actualSubdivisionOriginalRays_card
#print axioms actualSubdivisionStrictParts_disjoint
#print axioms actualSubdivisionOriginal_strict_disjoint
#print axioms actualTraceMeshVertices_parts
#print axioms actualTraceMeshVertices_card
end
end Erdos1084.PaperBCompletion
