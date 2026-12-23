import PaperBCompletion.FiniteProperMeshEdgeUniquenessReorder
import PaperBCompletion.FiniteProperMeshAnglesNullity
import PaperBCompletion.ActualProperConeSplitSphericalFaces

/-! A unit point in two DISTINCT actual conforming facets is on an actual
literal common vertex or minor edge, not merely their supporting plane. -/
namespace Erdos1084.PaperBCompletion
open Erdos1084.Chain3D Erdos1084.Chain3D.PaperB Set Classical
noncomputable section
set_option maxHeartbeats 500000

def FiniteMeshPointCommonFace (S T : Set Pt) (p : UnitDirections) : Prop :=
  (∃u,u∈S ∧ u∈T ∧ (p:Pt)=u) ∨
  ∃u v,u≠v ∧ u∈S ∧ u∈T ∧ v∈S ∧ v∈T ∧ (p:Pt)∈minorArc u v

private theorem finiteMesh_common_missing_first (a b c d e f : Pt)
    (h : ActualProperConeTriangle a b c) (ha : a∉({d,e,f}:Set Pt))
    (p : UnitDirections) (hp : (p:Pt)∈coneCommonFace a b c d e f) :
    FiniteMeshPointCommonFace ({a,b,c}:Set Pt) {d,e,f} p := by
  classical
  replace hp : (p:Pt)∈nonnegativeThreeCone (if a∈({d,e,f}:Set Pt) then a else 0)
    (if b∈({d,e,f}:Set Pt) then b else 0) (if c∈({d,e,f}:Set Pt) then c else 0) := by
    unfold coneCommonFace at hp
    convert hp
  rw [if_neg ha] at hp
  by_cases hb : b∈({d,e,f}:Set Pt)
  · rw [if_pos hb] at hp
    by_cases hc : c∈({d,e,f}:Set Pt)
    · rw [if_pos hc] at hp
      have hp' : p∈sphericalMinorTriangle b c 0 := by
        change (p:Pt)∈nonnegativeThreeCone b c 0
        rw [nonnegativeThreeCone_rotate b c 0]
        exact hp
      have he : (p:Pt)∈minorArc b c := by rwa [sphericalMinorTriangle_zero_edge] at hp'
      exact Or.inr ⟨b,c,(properSplit_literal_distinct a b c h.independent).2.2,
        by simp,hb,by simp,hc,he⟩
    · rw [if_neg hc] at hp
      have hp' : p∈sphericalMinorTriangle b 0 0 := by
        change (p:Pt)∈nonnegativeThreeCone b 0 0
        rw [nonnegativeThreeCone_rotate b 0 0]
        exact hp
      have he : (p:Pt)=b := by rwa [sphericalMinorTriangle_zero_vertex b h.norm_b] at hp'
      exact Or.inl ⟨b,by simp,hb,he⟩
  · rw [if_neg hb] at hp
    by_cases hc : c∈({d,e,f}:Set Pt)
    · rw [if_pos hc] at hp
      have hp' : p∈sphericalMinorTriangle c 0 0 := by
        change (p:Pt)∈nonnegativeThreeCone c 0 0
        rw [nonnegativeThreeCone_rotate c 0 0,nonnegativeThreeCone_rotate 0 c 0]
        exact hp
      have he : (p:Pt)=c := by rwa [sphericalMinorTriangle_zero_vertex c h.norm_c] at hp'
      exact Or.inl ⟨c,by simp,hc,he⟩
    · rw [if_neg hc] at hp
      obtain ⟨A,B,C,hA,hB,hC,he⟩ := hp
      have hp0 : (p:Pt)=0 := by simpa only [smul_zero,add_zero] using he
      have hn : ‖(p:Pt)‖=1 := by simpa only [Metric.mem_sphere,dist_zero_right] using p.property
      rw [hp0,norm_zero] at hn
      norm_num at hn

theorem finiteProperMesh_distinct_common_point (a b c d e f : Pt)
    (h1 : ActualProperConeTriangle a b c) (h2 : ActualProperConeTriangle d e f)
    (hne : ({a,b,c}:Set Pt)≠{d,e,f}) (hc : ConeTrianglesConforming a b c d e f)
    (p : UnitDirections) (hp1 : p∈sphericalMinorTriangle a b c)
    (hp2 : p∈sphericalMinorTriangle d e f) :
    FiniteMeshPointCommonFace ({a,b,c}:Set Pt) {d,e,f} p := by
  obtain ⟨k,hk⟩ := finiteMesh_distinct_sets_missing a b c d e f h1.independent h2.independent hne
  have hp : (p:Pt)∈coneCommonFace a b c d e f := by rw [←hc];exact ⟨hp1,hp2⟩
  fin_cases k
  · exact finiteMesh_common_missing_first a b c d e f h1 (by simpa using hk) p hp
  · have hs : ({a,b,c}:Set Pt)={b,a,c} := by ext q;simp only [Set.mem_insert_iff,Set.mem_singleton_iff];tauto
    have hc' := finiteMesh_conforming_vertex_set_congr (a,b,c) (d,e,f) (b,a,c) (d,e,f) hs rfl hc
    have hp' : (p:Pt)∈coneCommonFace b a c d e f := by
      rw [←hc']
      exact ⟨by change (p:Pt)∈nonnegativeThreeCone b a c;rw [nonnegativeThreeCone_swap_first b a c];exact hp1,hp2⟩
    have H := finiteMesh_common_missing_first b a c d e f (properSplit_triangle_swap_first h1)
      (by simpa using hk) p hp'
    rwa [←hs] at H
  · have hs : ({a,b,c}:Set Pt)={c,a,b} := by ext q;simp only [Set.mem_insert_iff,Set.mem_singleton_iff];tauto
    have hc' := finiteMesh_conforming_vertex_set_congr (a,b,c) (d,e,f) (c,a,b) (d,e,f) hs rfl hc
    have hp' : (p:Pt)∈coneCommonFace c a b d e f := by
      rw [←hc']
      exact ⟨by change (p:Pt)∈nonnegativeThreeCone c a b;rw [←nonnegativeThreeCone_rotate a b c];exact hp1,hp2⟩
    have H := finiteMesh_common_missing_first c a b d e f
      (properSplit_triangle_swap_first (properSplit_triangle_swap_last h1))
      (by simpa using hk) p hp'
    rwa [←hs] at H

#print axioms finiteProperMesh_distinct_common_point
end
end Erdos1084.PaperBCompletion
