import PaperBCompletion.FiniteProperMeshEdgeUniquenessCore

/-! Reordering a literal edge preserves the actual cone and literal
common-face conformance. No independent diagonal choices are compared. -/
namespace Erdos1084.PaperBCompletion
open Erdos1084.Chain3D Erdos1084.Chain3D.PaperB Set Classical
noncomputable section
set_option maxHeartbeats 500000
set_option maxRecDepth 4096

theorem finiteMesh_cone_vertex_set_congr (t u : Pt×Pt×Pt)
    (he : finiteMeshTripleVertices t=finiteMeshTripleVertices u) :
    coneClipTripleCone t=coneClipTripleCone u := by
  have H (t u : Pt×Pt×Pt) (he : finiteMeshTripleVertices t=finiteMeshTripleVertices u) :
      coneClipTripleCone t⊆coneClipTripleCone u := by
    rintro p ⟨A,B,C,hA,hB,hC,hp⟩
    have hg (q : Pt) (hq : q∈finiteMeshTripleVertices t) : q∈coneClipTripleCone u :=
      faceSupport_generator_mem u.1 u.2.1 u.2.2 q (Or.inr (by change q∈finiteMeshTripleVertices u;rw [←he];exact hq))
    rw [hp]
    exact faceSupport_cone_combination _ _ _ _ _ _ (hg t.1 (by simp [finiteMeshTripleVertices]))
      (hg t.2.1 (by simp [finiteMeshTripleVertices])) (hg t.2.2 (by simp [finiteMeshTripleVertices]))
      A B C hA hB hC
  exact Set.Subset.antisymm (H t u he) (H u t he.symm)

theorem finiteMesh_common_face_vertex_set_congr (t u t' u' : Pt×Pt×Pt)
    (ht : finiteMeshTripleVertices t=finiteMeshTripleVertices t')
    (hu : finiteMeshTripleVertices u=finiteMeshTripleVertices u') :
    coneCommonFace t.1 t.2.1 t.2.2 u.1 u.2.1 u.2.2=
      coneCommonFace t'.1 t'.2.1 t'.2.2 u'.1 u'.2.1 u'.2.2 := by
  have H (t u t' u' : Pt×Pt×Pt)
      (ht : finiteMeshTripleVertices t=finiteMeshTripleVertices t')
      (hu : finiteMeshTripleVertices u=finiteMeshTripleVertices u') :
      coneCommonFace t.1 t.2.1 t.2.2 u.1 u.2.1 u.2.2⊆
        coneCommonFace t'.1 t'.2.1 t'.2.2 u'.1 u'.2.1 u'.2.2 := by
    rintro p ⟨A,B,C,hA,hB,hC,hp⟩
    have hg (q : Pt) (hq : q∈finiteMeshTripleVertices t) :
        (if q∈({u.1,u.2.1,u.2.2}:Set Pt) then q else 0)∈
          coneCommonFace t'.1 t'.2.1 t'.2.2 u'.1 u'.2.1 u'.2.2 := by
      split_ifs with hm
      · exact properSplit_commonFace_generator _ _ _ _ _ _ q (by change q∈finiteMeshTripleVertices t';rw [←ht];exact hq)
          (by change q∈finiteMeshTripleVertices u';rw [←hu];exact hm)
      · exact nonnegativeThreeCone_zero _ _ _
    rw [hp]
    convert faceSupport_cone_combination _ _ _ _ _ _ (hg t.1 (by simp [finiteMeshTripleVertices]))
      (hg t.2.1 (by simp [finiteMeshTripleVertices])) (hg t.2.2 (by simp [finiteMeshTripleVertices]))
      A B C hA hB hC
    unfold coneCommonFace
    congr!
  exact Set.Subset.antisymm (H t u t' u' ht hu) (H t' u' t u ht.symm hu.symm)

theorem finiteMesh_conforming_vertex_set_congr (t u t' u' : Pt×Pt×Pt)
    (ht : finiteMeshTripleVertices t=finiteMeshTripleVertices t')
    (hu : finiteMeshTripleVertices u=finiteMeshTripleVertices u')
    (hc : ConeTrianglesConforming t.1 t.2.1 t.2.2 u.1 u.2.1 u.2.2) :
    ConeTrianglesConforming t'.1 t'.2.1 t'.2.2 u'.1 u'.2.1 u'.2.2 := by
  change coneClipTripleCone t'∩coneClipTripleCone u'=_
  rw [←finiteMesh_cone_vertex_set_congr t t' ht,←finiteMesh_cone_vertex_set_congr u u' hu,
    ←finiteMesh_common_face_vertex_set_congr t u t' u' ht hu]
  exact hc

/-- Any two distinct literal vertices can be the first two vertices of a
proper representative of the EXACT same unordered facet. -/
theorem finiteMesh_reorder_literal_edge (t : Pt×Pt×Pt)
    (h : ActualProperConeTriangle t.1 t.2.1 t.2.2) (u v : Pt)
    (hu : u∈finiteMeshTripleVertices t) (hv : v∈finiteMeshTripleVertices t) (hne : u≠v) :
    ∃w : Pt,ActualProperConeTriangle u v w ∧
      finiteMeshTripleVertices t=({u,v,w}:Set Pt) := by
  rcases t with ⟨a,b,c⟩
  change u∈({a,b,c}:Set Pt) at hu
  change v∈({a,b,c}:Set Pt) at hv
  rcases hu with hu|hu|hu <;> rcases hv with hv|hv|hv <;> subst u <;> subst v
  · exact (hne rfl).elim
  · exact ⟨c,h,rfl⟩
  · refine ⟨b,properSplit_triangle_swap_last h,?_⟩
    ext p
    simp only [finiteMeshTripleVertices,Set.mem_insert_iff,Set.mem_singleton_iff]
    tauto
  · refine ⟨c,properSplit_triangle_swap_first h,?_⟩
    ext p
    simp only [finiteMeshTripleVertices,Set.mem_insert_iff,Set.mem_singleton_iff]
    tauto
  · exact (hne rfl).elim
  · refine ⟨a,properSplit_triangle_swap_last (properSplit_triangle_swap_first h),?_⟩
    ext p
    simp only [finiteMeshTripleVertices,Set.mem_insert_iff,Set.mem_singleton_iff]
    tauto
  · refine ⟨b,properSplit_triangle_swap_first (properSplit_triangle_swap_last h),?_⟩
    ext p
    simp only [finiteMeshTripleVertices,Set.mem_insert_iff,Set.mem_singleton_iff]
    tauto
  · refine ⟨a,properSplit_triangle_swap_first
      (properSplit_triangle_swap_last (properSplit_triangle_swap_first h)),?_⟩
    ext p
    simp only [finiteMeshTripleVertices,Set.mem_insert_iff,Set.mem_singleton_iff]
    tauto
  · exact (hne rfl).elim

#print axioms finiteMesh_conforming_vertex_set_congr
#print axioms finiteMesh_reorder_literal_edge
end
end Erdos1084.PaperBCompletion
