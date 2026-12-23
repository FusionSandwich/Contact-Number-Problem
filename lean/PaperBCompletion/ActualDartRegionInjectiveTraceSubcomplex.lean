import PaperBCompletion.ActualDartRegionInjectiveOriginalArcSubcomplex

/-! A strict refinement-edge point is never a hanging original vertex.
Together with the actual three-plane arc characterization, this proves that
the FULL original trace either misses a strict mesh edge or contains its
entire closed minor arc. Isolated original vertices remain in the trace. -/
namespace Erdos1084.PaperBCompletion
open Set Erdos1084.Chain3D Erdos1084.Chain3D.PaperB
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 4096

theorem independent_positive_edge_not_vertex {ι : Type*} (v : ι→Pt)
    (h : LinearIndependent ℝ v) (i j k : ι) (hij : i≠j)
    (A B : ℝ) (hA : 0<A) (hB : 0<B) : v k≠A • v i+B • v j := by
  classical
  intro he
  by_cases hki : k=i
  · obtain ⟨F,hF⟩ := faceSupport_coordinate v h j
    have H := congrArg F he
    simp [map_add,map_smul,smul_eq_mul,hF,hki,hij,Ne.symm hij] at H
    linarith
  · obtain ⟨F,hF⟩ := faceSupport_coordinate v h i
    have H := congrArg F he
    simp [map_add,map_smul,smul_eq_mul,hF,hki,hij,Ne.symm hij] at H
    linarith

theorem meshVertex_in_facet (C : ActualFiniteProperConformingCover) (S T : Set Pt)
    (hS : S∈C.facets) (hT : T∈C.facets) (q : Pt) (hqT : q∈T)
    (hqS : q∈actualFacetCone S) : q∈S := by
  have hrepS := actualFacetRepresentative_spec S (C.proper S hS)
  have hrepT := actualFacetRepresentative_spec T (C.proper T hT)
  obtain ⟨M,hMn,hMv,hMf⟩ := faceSupport_common_face_exposed (actualFacetRepresentative T).1
    (actualFacetRepresentative T).2.1 (actualFacetRepresentative T).2.2
    (actualFacetRepresentative S).1 (actualFacetRepresentative S).2.1
    (actualFacetRepresentative S).2.2 hrepT.1.independent
  have hcommon : q∈coneCommonFace (actualFacetRepresentative T).1 (actualFacetRepresentative T).2.1
      (actualFacetRepresentative T).2.2 (actualFacetRepresentative S).1
      (actualFacetRepresentative S).2.1 (actualFacetRepresentative S).2.2 := by
    rw [←C.conforming T hT S hS]
    exact ⟨meshFacet_vertex_mem_cone C T hT q hqT,hqS⟩
  have hMq : M q=0 := ((Set.ext_iff.mp hMf q).mp hcommon).2
  have hqT' : q∈actualFacetVertices (actualFacetRepresentative T) := by rw [hrepT.2];exact hqT
  have hqS' := (hMv q hqT').mp hMq
  rw [show ({(actualFacetRepresentative S).1,(actualFacetRepresentative S).2.1,
    (actualFacetRepresentative S).2.2}:Set Pt)=S from hrepS.2] at hqS'
  exact hqS'

theorem meshStrictEdge_no_vertex (C : ActualFiniteProperConformingCover) (S T : Set Pt)
    (hS : S∈C.facets) (hT : T∈C.facets) (a b p : Pt)
    (ha : a∈S) (hb : b∈S) (hab : a≠b) (hpT : p∈T)
    (A B : ℝ) (hA : 0<A) (hB : 0<B) (hp : p=A • a+B • b) : False := by
  have haC := meshFacet_vertex_mem_cone C S hS a ha
  have hbC := meshFacet_vertex_mem_cone C S hS b hb
  have hpC : p∈actualFacetCone S := by
    rw [hp]
    have h := faceSupport_cone_combination _ _ _ a b 0 haC hbC
      (nonnegativeThreeCone_zero _ _ _) A B 0 hA.le hB.le le_rfl
    simp only [zero_smul,add_zero] at h
    exact h
  have hpS := meshVertex_in_facet C S T hS hT p hpT hpC
  have hrep := actualFacetRepresentative_spec S (C.proper S hS)
  let v : Fin 3→Pt := ![(actualFacetRepresentative S).1,(actualFacetRepresentative S).2.1,
    (actualFacetRepresentative S).2.2]
  have hrange (q : Pt) (hq : q∈S) : q∈Set.range v := by
    rw [←hrep.2] at hq
    rcases hq with rfl|rfl|rfl
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
  obtain ⟨i,hi⟩ := hrange a ha
  obtain ⟨j,hj⟩ := hrange b hb
  obtain ⟨k,hk⟩ := hrange p hpS
  have hij : i≠j := by
    intro H
    exact hab (hi.symm.trans ((congrArg v H).trans hj))
  apply independent_positive_edge_not_vertex v hrep.1.independent i j k hij A B hA hB
  simpa only [hi,hj,hk] using hp

theorem actualTrace_mesh_edge_full {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (S : Set Pt) (hS : S∈(actualOriginalPlaneMesh (o:=o) hX).facets)
    (a b : Pt) (ha : a∈S) (hb : b∈S) (hab : a≠b) (p : UnitDirections)
    (A B : ℝ) (hA : 0<A) (hB : 0<B) (hp : (p:Pt)=A • a+B • b)
    (htrace : p∈actualSphericalTrace X o) : sphericalMinorArc a b⊆actualSphericalTrace X o := by
  rcases htrace with hv|he
  · obtain ⟨u,hu⟩ := hv
    obtain ⟨T,hT,huT⟩ := actualOriginalVertex_constructedMesh_vertex hX u
    have hpT : (p:Pt)∈T := by
      have H : contactStarRay u=(p:Pt) := congrArg Subtype.val hu
      simpa only [H] using huT
    exact (meshStrictEdge_no_vertex _ S T hS hT a b (p:Pt) ha hb hab hpT A B hA hB hp).elim
  · obtain ⟨d,hd⟩ := Set.mem_iUnion.mp he
    have H := actualOriginalArc_mesh_edge_full hX d S hS a b ha hb p A B hA hB hp hd
    intro q hq
    exact Or.inr (Set.mem_iUnion.mpr ⟨d,H hq⟩)

#print axioms meshVertex_in_facet
#print axioms meshStrictEdge_no_vertex
#print axioms actualTrace_mesh_edge_full
end
end Erdos1084.PaperBCompletion
