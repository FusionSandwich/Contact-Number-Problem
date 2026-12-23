import PaperBCompletion.ActualTraceSubdivisionOrder
import PaperBCompletion.ActualTraceSubdivisionIncidence
import PaperBCompletion.ActualMeshAuxEdges

/-! Every ORIGINAL arc point off all literal mesh vertices lies strictly
inside one actual mesh edge, and the WHOLE edge lies in that SAME arc. -/
namespace Erdos1084.PaperBCompletion
open Set Erdos1084.Chain3D Erdos1084.Chain3D.PaperB Classical
open scoped RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 600000

theorem actualSubdivisionMeshVertices_mem_iff {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (p : Pt) : p∈actualSubdivisionMeshVertices (o:=o) hX ↔
      ∃S∈(actualOriginalPlaneMesh (o:=o) hX).facets,p∈S := by
  classical
  let C := actualOriginalPlaneMesh (o:=o) hX
  letI : Fintype (ActualMeshFacet C) := Fintype.ofFinite _
  change p∈finiteMeshVertexFinset (actualMeshFacetTriple C) ↔ _
  rw [finiteMesh_vertexFinset_mem]
  constructor
  · rintro ⟨i,hi⟩
    have H := (actualFacetRepresentative_spec i.val (C.proper i.val i.property)).2
    change p∈actualFacetVertices (actualFacetRepresentative i.val) at hi
    rw [H] at hi
    exact ⟨i.val,i.property,hi⟩
  · rintro ⟨S,hS,hp⟩
    refine ⟨⟨S,hS⟩,?_⟩
    change p∈actualFacetVertices (actualFacetRepresentative S)
    rw [(actualFacetRepresentative_spec S (C.proper S hS)).2]
    exact hp

theorem actualArcMeshParameters_mem_iff {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (d : ActualStarDart X o) (t : ComplementaryArcInterval) :
    t∈actualArcMeshParameters hX d ↔ complementaryArcPoint (contactStarRay d.fst) (contactStarRay d.snd) t∈
      actualSubdivisionMeshVertices (o:=o) hX := by
  constructor
  · intro ht
    obtain ⟨p,hp,he⟩ := Finset.mem_image.mp ht
    unfold actualArcMeshVertices at hp
    have hpA := (Finset.mem_filter.mp hp).2
    have H := actualOriginalArcParameter_point hX d p hpA
    rw [he] at H
    rw [H]
    exact (Finset.mem_filter.mp hp).1
  · intro hp
    apply Finset.mem_image.mpr
    refine ⟨complementaryArcPoint (contactStarRay d.fst) (contactStarRay d.snd) t,?_,actualOriginalArcParameter_left_inverse hX d t⟩
    unfold actualArcMeshVertices
    apply Finset.mem_filter.mpr
    exact ⟨hp,(complementaryArcPoint_range _ _).subset ⟨t,rfl⟩⟩

theorem actualTraceSubdivision_edge_positive_coefficients (a b : Pt)
    (ha : ‖a‖=1) (hb : ‖b‖=1) (hab : 0≤⟪a,b⟫)
    (p : UnitDirections) (hp : (p:Pt)∈minorArc a b) (hp0 : (p:Pt)≠a) (hp1 : (p:Pt)≠b) :
    ∃A B : ℝ,0<A ∧ 0<B ∧ (p:Pt)=A • a+B • b := by
  obtain ⟨A,B,hA,hB,hs,he⟩ := hp
  have hAp : 0<A := by
    by_contra hn
    have hA0 : A=0 := le_antisymm (le_of_not_gt hn) hA
    have hBp : 0<B := by linarith only [hs,hA0]
    apply hp1
    rw [hA0,zero_smul,zero_add,rayPoint_pos_smul B hBp] at he
    simpa only [rayPoint,hb,inv_one,one_smul] using he
  have hBp : 0<B := by
    by_contra hn
    have hB0 : B=0 := le_antisymm (le_of_not_gt hn) hB
    apply hp0
    rw [hB0,zero_smul,add_zero,rayPoint_pos_smul A hAp] at he
    simpa only [rayPoint,ha,inv_one,one_smul] using he
  have hn := plane_two_nonnegative_norm_pos a b ha hb hab A B hA hB hs
  refine ⟨‖A • a+B • b‖⁻¹*A,‖A • a+B • b‖⁻¹*B,
    mul_pos (inv_pos.mpr hn) hAp,mul_pos (inv_pos.mpr hn) hBp,?_⟩
  rw [he,rayPoint,smul_add,smul_smul,smul_smul]

theorem actualTraceSubdivision_strict_mesh_edge_at {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (d : ActualStarDart X o) (r : ComplementaryArcInterval)
    (hr : r∉actualArcMeshParameters hX d) :
    ∃S∈(actualOriginalPlaneMesh (o:=o) hX).facets,∃a b : Pt,
      a∈S ∧ b∈S ∧ a≠b ∧ ∃A B : ℝ,0<A ∧ 0<B ∧
      complementaryArcPoint (contactStarRay d.fst) (contactStarRay d.snd) r=A • a+B • b ∧
      sphericalMinorArc a b⊆sphericalMinorArc (contactStarRay d.fst) (contactStarRay d.snd) := by
  let C := actualOriginalPlaneMesh (o:=o) hX
  let p : UnitDirections := complementarySphereArcPoint (contactStarRay d.fst) (contactStarRay d.snd)
    (contactStarRay_norm d.fst) (contactStarRay_norm d.snd) d.adj.2.le r
  have hpA : (p:Pt)∈contactShortArc d.fst d.snd := (complementaryArcPoint_range _ _).subset ⟨r,rfl⟩
  have hpNot : (p:Pt)∉actualSubdivisionMeshVertices (o:=o) hX := fun h=>hr ((actualArcMeshParameters_mem_iff hX d r).mpr h)
  have hpTrace : p∈actualSphericalTrace X o := Or.inr (Set.mem_iUnion.mpr ⟨d,hpA⟩)
  have hpSkel := actualTrace_subset_constructedMeshSkeleton hX hpTrace
  obtain ⟨S,hpS⟩ := Set.mem_iUnion.mp hpSkel
  obtain ⟨hS,hpB⟩ := Set.mem_iUnion.mp hpS
  have hrep := actualFacetRepresentative_spec S (C.proper S hS)
  have hproper := hrep.1
  have H (a b : Pt) (ha : a∈S) (hb : b∈S) (hab : a≠b) (hp : (p:Pt)∈minorArc a b) :
      ∃a b : Pt,a∈S ∧ b∈S ∧ a≠b ∧ ∃A B : ℝ,0<A ∧ 0<B ∧
      (p:Pt)=A • a+B • b ∧ sphericalMinorArc a b⊆sphericalMinorArc (contactStarRay d.fst) (contactStarRay d.snd) := by
    have hp0 : (p:Pt)≠a := by
      intro he
      apply hpNot
      rw [he]
      exact (actualSubdivisionMeshVertices_mem_iff (o:=o) hX a).mpr ⟨S,hS,ha⟩
    have hp1 : (p:Pt)≠b := by
      intro he
      apply hpNot
      rw [he]
      exact (actualSubdivisionMeshVertices_mem_iff (o:=o) hX b).mpr ⟨S,hS,hb⟩
    obtain ⟨A,B,hA,hB,hep⟩ := actualTraceSubdivision_edge_positive_coefficients a b
      (meshFacetVertex_norm C S hS a ha) (meshFacetVertex_norm C S hS b hb)
      (meshFacetVertices_inner_nonneg C S hS a b ha hb) p hp hp0 hp1
    exact ⟨a,b,ha,hb,hab,A,B,hA,hB,hep,
      actualOriginalArc_mesh_edge_full hX d S hS a b ha hb p A B hA hB hep hpA⟩
  have hg (q : Pt) (hq : q∈actualFacetVertices (actualFacetRepresentative S)) : q∈S := by
    rwa [hrep.2] at hq
  obtain ⟨hab,hac,hbc⟩ := properSplit_literal_distinct _ _ _ hproper.independent
  refine ⟨S,hS,?_⟩
  rcases hpB with hp|hp|hp
  · exact H _ _ (hg _ (by simp [actualFacetVertices])) (hg _ (by simp [actualFacetVertices])) hab hp
  · exact H _ _ (hg _ (by simp [actualFacetVertices])) (hg _ (by simp [actualFacetVertices])) hac hp
  · exact H _ _ (hg _ (by simp [actualFacetVertices])) (hg _ (by simp [actualFacetVertices])) hbc hp

#print axioms actualSubdivisionMeshVertices_mem_iff
#print axioms actualArcMeshParameters_mem_iff
#print axioms actualTraceSubdivision_edge_positive_coefficients
#print axioms actualTraceSubdivision_strict_mesh_edge_at
end
end Erdos1084.PaperBCompletion
