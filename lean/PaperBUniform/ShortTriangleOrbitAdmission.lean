import PaperBUniform.SixHexagonTriangleCensus
import PaperBCompletion.ActualFourDartRotation

/-! Every actual short clique gives a three-dart orbit on the bounded
side. The right-region label is preserved by the original successor.
Starting with the bounded corner at one vertex then determines both
remaining turns of the orbit. -/
namespace Erdos1084.PaperBUniform

open Classical Chain3D Chain3D.PaperB PaperBCompletion
open scoped RealInnerProductSpace

noncomputable section

private theorem short_triangle_successor_of_right_region {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (t : ActualShortTriangle X o)
    (h : actualDartRightRegion hX (⟨(t.c,t.a),t.ac.symm⟩ : ActualStarDart X o) =
      actualShortTriangleFace hX t) :
    actualFaceSuccessor hX (⟨(t.c,t.a),t.ac.symm⟩ : ActualStarDart X o) =
      ⟨(t.a,t.b),t.ab⟩ := by
  let d : ActualStarDart X o := ⟨(t.c,t.a),t.ac.symm⟩
  let e := actualNeighborIndexEquiv hX t.a
  let j := e ⟨t.c,t.ac⟩
  have hRegion : actualCyclicSectorRegion hX t.a j = actualShortTriangleFace hX t := h
  have hStart : (shortTriangleIndexNeighbor hX t j).val = t.c := by
    change (e.symm (e ⟨t.c,t.ac⟩)).val = t.c
    rw [e.symm_apply_apply]
  have H := actualShortTriangle_gap_endpoint_pair hX t j hRegion
  have hEnd := (H.resolve_left (fun r => t.bc.ne (r.1.symm.trans hStart))).2
  have hNext := congrArg Subtype.val (threeDart_index_rotation hX t.a j)
  change (actualNeighborRotation hX t.a (e.symm j)).val = (e.symm (dartNextAngleIndex j)).val at hNext
  rw [show e.symm j = ⟨t.c,t.ac⟩ from e.symm_apply_apply _] at hNext
  have hTransition := congrArg Subtype.val (threeDart_actual_transition hX d)
  apply SimpleGraph.Dart.ext
  exact Prod.ext rfl (hTransition.symm.trans (hNext.trans hEnd))

/-- Starting on the bounded side determines the three literal successor
steps of the triangle. -/
theorem short_triangle_dart_transitions {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (t : ActualShortTriangle X o)
    (h : actualDartRightRegion hX (⟨(t.c,t.a),t.ac.symm⟩ : ActualStarDart X o) =
      actualShortTriangleFace hX t) :
    let a : ActualStarDart X o := ⟨(t.c,t.a),t.ac.symm⟩
    let b : ActualStarDart X o := ⟨(t.a,t.b),t.ab⟩
    let c : ActualStarDart X o := ⟨(t.b,t.c),t.bc⟩
    actualFaceSuccessor hX a = b ∧ actualFaceSuccessor hX b = c ∧ actualFaceSuccessor hX c = a := by
  let a : ActualStarDart X o := ⟨(t.c,t.a),t.ac.symm⟩
  let b : ActualStarDart X o := ⟨(t.a,t.b),t.ab⟩
  let c : ActualStarDart X o := ⟨(t.b,t.c),t.bc⟩
  have hAB : actualFaceSuccessor hX a = b := short_triangle_successor_of_right_region hX t h
  have hB : actualDartRightRegion hX b = actualShortTriangleFace hX t.rotate := by
    rw [←hAB,rightRegion_successor,actualShortTriangleFace_rotate]
    exact h
  have hBC : actualFaceSuccessor hX b = c := short_triangle_successor_of_right_region hX t.rotate hB
  have hC : actualDartRightRegion hX c = actualShortTriangleFace hX t.rotate.rotate := by
    rw [←hBC,rightRegion_successor,actualShortTriangleFace_rotate]
    exact hB
  have hCA : actualFaceSuccessor hX c = a :=
    short_triangle_successor_of_right_region hX t.rotate.rotate hC
  exact ⟨hAB,hBC,hCA⟩

theorem short_triangle_face_is_one_edge_side {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (t : ActualShortTriangle X o) :
    let d : ActualStarDart X o := ⟨(t.a,t.c),t.ac⟩
    actualDartRightRegion hX d = actualShortTriangleFace hX t ∨
      actualDartRightRegion hX d.symm = actualShortTriangleFace hX t := by
  rcases threeDart_bounded_corner_transition hX t with ⟨_,hB⟩ | ⟨_,hC⟩
  · let s : ActualShortTriangle X o := ⟨t.a,t.c,t.b,t.ac,t.ab,t.bc.symm⟩
    have hFace : actualShortTriangleFace hX s = actualShortTriangleFace hX t := by
      apply triangle_face_eq_of_vertices_eq
      ext z
      simp only [s,triangleVertices,Finset.mem_insert,Finset.mem_singleton]
      tauto
    have hR : actualDartRightRegion hX (⟨(s.c,s.a),s.ac.symm⟩ : ActualStarDart X o) =
        actualShortTriangleFace hX s := by
      rw [hFace]
      exact hB
    have hNext := (short_triangle_dart_transitions hX s hR).1
    left
    change actualDartRightRegion hX (⟨(s.a,s.b),s.ab⟩ : ActualStarDart X o) = _
    rw [←hNext,rightRegion_successor]
    exact hB
  · exact Or.inr hC

private theorem short_triangle_walk_of_right_region {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (t : ActualShortTriangle X o)
    (h : actualDartRightRegion hX (⟨(t.c,t.a),t.ac.symm⟩ : ActualStarDart X o) =
      actualShortTriangleFace hX t) :
    ∃ a b c : ActualStarDart X o,
      actualFaceSuccessor hX a = b ∧ actualFaceSuccessor hX b = c ∧
      actualFaceSuccessor hX c = a ∧
      ({a.fst,b.fst,c.fst} : Finset (ContactStarVertex X o)) = triangleVertices t ∧
      actualDartRightRegion hX a = actualShortTriangleFace hX t := by
  let a : ActualStarDart X o := ⟨(t.c,t.a),t.ac.symm⟩
  let b : ActualStarDart X o := ⟨(t.a,t.b),t.ab⟩
  let c : ActualStarDart X o := ⟨(t.b,t.c),t.bc⟩
  obtain ⟨hAB,hBC,hCA⟩ := short_triangle_dart_transitions hX t h
  refine ⟨a,b,c,hAB,hBC,hCA,?_,h⟩
  ext z
  change z ∈ ({t.c,t.a,t.b} : Finset (ContactStarVertex X o)) ↔ z ∈ triangleVertices t
  simp only [triangleVertices,Finset.mem_insert,Finset.mem_singleton]
  tauto

private theorem short_triangle_closed_dart_walk {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (t : ActualShortTriangle X o) :
    ∃ a b c : ActualStarDart X o,
      actualFaceSuccessor hX a = b ∧ actualFaceSuccessor hX b = c ∧
      actualFaceSuccessor hX c = a ∧
      ({a.fst,b.fst,c.fst} : Finset (ContactStarVertex X o)) = triangleVertices t ∧
      actualDartRightRegion hX a = actualShortTriangleFace hX t := by
  rcases threeDart_bounded_corner_transition hX t with ⟨_,hB⟩ | ⟨_,hC⟩
  · let s : ActualShortTriangle X o := ⟨t.a,t.c,t.b,t.ac,t.ab,t.bc.symm⟩
    have hVertices : triangleVertices s = triangleVertices t := by
      ext z
      simp only [s,triangleVertices,Finset.mem_insert,Finset.mem_singleton]
      tauto
    have hFace := triangle_face_eq_of_vertices_eq hX s t hVertices
    rw [←hVertices,←hFace]
    apply short_triangle_walk_of_right_region hX s
    rw [hFace]
    exact hB
  · exact short_triangle_walk_of_right_region hX t hC

def orbitFirstVertices {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (f : ActualDartOrbit (o:=o) hX) : Finset (ContactStarVertex X o) :=
  Finset.univ.image (fun d : ActualOrbitDart hX f => d.val.fst)

/-- The bounded region and its vertices belong to the same original orbit. -/
theorem short_triangle_orbit_first_vertices {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (t : ActualShortTriangle X o) :
    ∃ f ∈ actualDenseTriangleOrbits (o:=o) hX,
      orbitFirstVertices hX f = triangleVertices t ∧
      actualDartOrbitRegion hX f = actualShortTriangleFace hX t := by
  classical
  obtain ⟨a,b,c,hab,hbc,hca,hV,hRegion⟩ := short_triangle_closed_dart_walk hX t
  let f := actualDartOrbitClass hX a
  let S : Finset (ActualStarDart X o) := {a,b,c}
  let T : Finset (ActualStarDart X o) :=
    Finset.univ.image (Subtype.val : ActualOrbitDart hX f → ActualStarDart X o)
  have bMem : actualDartOrbitClass hX b = f := by rw [←hab,actualDartOrbitClass_successor]
  have cMem : actualDartOrbitClass hX c = f := by rw [←hbc,actualDartOrbitClass_successor,bMem]
  have hClose (q : ActualStarDart X o) (hq : q ∈ S) : actualFaceSuccessor hX q ∈ S := by
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl <;> simp [S,hab,hbc,hca]
  have hTS : T = S := by
    ext q
    have hmem : q ∈ T ↔ actualDartOrbitClass hX q = f := by
      constructor
      · intro h
        obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp h
        exact z.property
      · intro h
        exact Finset.mem_image.mpr ⟨⟨q,h⟩,Finset.mem_univ _,rfl⟩
    rw [hmem]
    constructor
    · intro h
      exact fourDart_sameCycle_mem_closed _ S a (by simp [S]) hClose q
        (Quotient.exact h.symm)
    · intro hq
      simp only [S,Finset.mem_insert,Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl
      · rfl
      · exact bMem
      · exact cMem
  have hVCard : (triangleVertices t).card = 3 := by
    unfold triangleVertices
    exact Finset.card_eq_three.mpr ⟨t.a,t.b,t.c,t.ab.ne,t.ac.ne,t.bc.ne,rfl⟩
  have hSV : S.image (fun q : ActualStarDart X o => q.fst) = triangleVertices t := by
    simpa [S] using hV
  have hSCard : 3 ≤ S.card := by
    have H := Finset.card_image_le (s := S) (f := fun q : ActualStarDart X o => q.fst)
    rwa [hSV,hVCard] at H
  have hSUpper : S.card ≤ 3 := by
    unfold S
    exact (Finset.card_insert_le _ _).trans (by
      have H := Finset.card_insert_le b ({c} : Finset (ActualStarDart X o))
      simp only [Finset.card_singleton] at H
      omega)
  have hLength : actualDartOrbitLength hX f = 3 := by
    have H : T.card = actualDartOrbitLength hX f := by
      unfold T actualDartOrbitLength
      rw [Finset.card_image_of_injective _ Subtype.val_injective,Finset.card_univ]
    rw [hTS] at H
    omega
  refine ⟨f,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hLength⟩,?_,?_⟩
  · unfold orbitFirstVertices
    rw [show Finset.univ.image (fun d : ActualOrbitDart hX f => d.val.fst) =
      T.image (fun d : ActualStarDart X o => d.fst) by simp [T,Finset.image_image,Function.comp_apply] <;> rfl,
      hTS]
    simpa [S] using hV
  · exact (actualDartOrbitRegion_class hX a).trans hRegion

/-- Every short clique is represented in the original three-dart account. -/
theorem clique_count_le_dense_triangle_orbits {X : Finset Pt} {o : Pt} (hX : UnitSeparated X) :
    ((contactShortGraph X o).cliqueFinset 3).card ≤ (actualDenseTriangleOrbits (o:=o) hX).card := by
  classical
  let K := (contactShortGraph X o).cliqueFinset 3
  let O := actualDenseTriangleOrbits (o:=o) hX
  have hCover : K ⊆ O.image (orbitFirstVertices hX) := by
    intro s hs
    have hClique := SimpleGraph.mem_cliqueFinset_iff.mp hs
    obtain ⟨a,b,c,_,_,_,hs'⟩ := Finset.card_eq_three.mp hClique.card_eq
    rw [hs'] at hClique
    obtain ⟨hab,hac,hbc⟩ := SimpleGraph.is3Clique_triple_iff.mp hClique
    let t : ActualShortTriangle X o := ⟨a,b,c,hab,hac,hbc⟩
    obtain ⟨f,hf,hV,_⟩ := short_triangle_orbit_first_vertices hX t
    have he : triangleVertices t = s := hs'.symm
    exact Finset.mem_image.mpr ⟨f,hf,hV.trans he⟩
  exact (Finset.card_le_card hCover).trans Finset.card_image_le

#print axioms clique_count_le_dense_triangle_orbits
#print axioms short_triangle_orbit_first_vertices

end
end Erdos1084.PaperBUniform
