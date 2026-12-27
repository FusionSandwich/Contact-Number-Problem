import PaperBCompletion.ActualProperConeSplitConforming

/-! A finite proper-only bilateral split packet. All weak-sign parents stay
once; mixed parents give two or three independent normalized children. -/
namespace Erdos1084.PaperBCompletion
open Erdos1084.Chain3D Erdos1084.Chain3D.PaperB Set
open scoped RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 700000
set_option maxRecDepth 4096

theorem properSplit_two_pos_vertex_sets_distinct (L : Pt →ₗ[ℝ] ℝ) (a b c : Pt)
    (h : ActualProperConeTriangle a b c) (ha : 0<L a) (hb : 0<L b) (hc : L c<0) :
    let x := planeEdgeCutPoint L a c
    let y := planeEdgeCutPoint L b c
    ([(a,b,x),(b,x,y),(c,x,y)] : List (Pt×Pt×Pt)).Pairwise
      (fun t u=>({t.1,t.2.1,t.2.2}:Set Pt)≠{u.1,u.2.1,u.2.2}) := by
  let x := planeEdgeCutPoint L a c
  let y := planeEdgeCutPoint L b c
  obtain ⟨h1,h2,_⟩ := properSplit_two_pos_children L a b c h ha hb hc
  obtain ⟨hab,hac,hbc⟩ := properSplit_literal_distinct a b c h.independent
  obtain ⟨_,hax,hbx⟩ := properSplit_literal_distinct a b x h1.independent
  obtain ⟨_,hby,_⟩ := properSplit_literal_distinct b x y h2.independent
  have hay : a≠y := by
    intro he
    have H := planeEdgeCutPoint_on_plane L b c hb hc
    change L y=0 at H
    rw [←he] at H
    linarith
  have H12 : ({a,b,x}:Set Pt)≠{b,x,y} := by
    intro he
    have H : a∈({a,b,x}:Set Pt) := by simp
    rw [he] at H
    simpa [hab,hax,hay] using H
  have H13 : ({a,b,x}:Set Pt)≠{c,x,y} := by
    intro he
    have H : a∈({a,b,x}:Set Pt) := by simp
    rw [he] at H
    simpa [hac,hax,hay] using H
  have H23 : ({b,x,y}:Set Pt)≠{c,x,y} := by
    intro he
    have H : b∈({b,x,y}:Set Pt) := by simp
    rw [he] at H
    simpa [hbc,hbx,hby] using H
  simp [List.pairwise_cons]
  exact ⟨⟨H12,H13⟩,H23⟩

theorem properSplit_zero_vertex_sets_distinct (L : Pt →ₗ[ℝ] ℝ) (a b c : Pt)
    (h : ActualProperConeTriangle a b c) (ha : 0<L a) (hb : L b=0) (hc : L c<0) :
    let x := planeEdgeCutPoint L a c
    ([(a,b,x),(c,b,x)] : List (Pt×Pt×Pt)).Pairwise
      (fun t u=>({t.1,t.2.1,t.2.2}:Set Pt)≠{u.1,u.2.1,u.2.2}) := by
  let x := planeEdgeCutPoint L a c
  obtain ⟨h1,_⟩ := properSplit_zero_children L a b c h ha hb hc
  obtain ⟨hab,hac,_⟩ := properSplit_literal_distinct a b c h.independent
  obtain ⟨_,hax,_⟩ := properSplit_literal_distinct a b x h1.independent
  have H12 : ({a,b,x}:Set Pt)≠{c,b,x} := by
    intro he
    have H : a∈({a,b,x}:Set Pt) := by simp
    rw [he] at H
    simpa [hac,hab,hax] using H
  simpa [List.pairwise_cons,H12]

def ProperConeDistinctConformingSplitPacket (L : Pt →ₗ[ℝ] ℝ) (a b c : Pt) : Prop :=
  ∃ts : List (Pt×Pt×Pt),ts.length≤3 ∧
    (∀t∈ts,ActualProperConeTriangle t.1 t.2.1 t.2.2) ∧
    coneClipEmittedUnion ts=nonnegativeThreeCone a b c ∧
    (∀t∈ts,coneClipTripleCone t⊆{p | 0≤L p} ∨ coneClipTripleCone t⊆{p | L p≤0}) ∧
    (∀t∈ts,t.1∈properConeAllowedSignedVertices L {a,b,c} ∧
      t.2.1∈properConeAllowedSignedVertices L {a,b,c} ∧ t.2.2∈properConeAllowedSignedVertices L {a,b,c}) ∧
    (∀t∈ts,∀u∈ts,ConeTrianglesConforming t.1 t.2.1 t.2.2 u.1 u.2.1 u.2.2) ∧
    ts.Pairwise (fun t u=>({t.1,t.2.1,t.2.2}:Set Pt)≠{u.1,u.2.1,u.2.2})

theorem properSplit_distinct_conforming_packet_reorder (L : Pt →ₗ[ℝ] ℝ) (a b c d e f : Pt)
    (he : nonnegativeThreeCone a b c=nonnegativeThreeCone d e f)
    (hv : ({a,b,c}:Set Pt)={d,e,f})
    (h : ProperConeDistinctConformingSplitPacket L d e f) : ProperConeDistinctConformingSplitPacket L a b c := by
  simpa only [ProperConeDistinctConformingSplitPacket,he,hv] using h

theorem properSplit_distinct_conforming_packet_neg (L : Pt →ₗ[ℝ] ℝ) (a b c : Pt)
    (h : ProperConeDistinctConformingSplitPacket (-L) a b c) : ProperConeDistinctConformingSplitPacket L a b c := by
  obtain ⟨ts,hlen,hproper,hcover,hside,hvertices,hconform,hdistinct⟩ := h
  refine ⟨ts,hlen,hproper,hcover,?_,?_,hconform,hdistinct⟩
  · intro t ht
    rcases hside t ht with H|H
    · right
      simpa only [LinearMap.neg_apply,neg_nonneg] using H
    · left
      simpa only [LinearMap.neg_apply,neg_nonpos] using H
  · simpa only [properSplit_signed_allowed_neg] using hvertices

theorem properSplit_distinct_conforming_packet_nonneg (L : Pt →ₗ[ℝ] ℝ) (a b c : Pt)
    (h : ActualProperConeTriangle a b c) (ha : 0≤L a) (hb : 0≤L b) (hc : 0≤L c) :
    ProperConeDistinctConformingSplitPacket L a b c := by
  refine ⟨[(a,b,c)],by norm_num,?_,?_,?_,?_,?_,by simp⟩
  · intro t ht
    have ht : t=(a,b,c) := by simpa using ht
    subst t
    exact h
  · simp only [coneClipEmittedUnion,coneClipTripleCone,union_empty]
  · intro t ht
    have ht : t=(a,b,c) := by simpa using ht
    subst t
    left
    exact Set.inter_eq_left.mp (nonnegativeThreeCone_clip_nonneg L a b c ha hb hc)
  · intro t ht
    have ht : t=(a,b,c) := by simpa using ht
    subst t
    exact ⟨Or.inl (by simp),Or.inl (by simp),Or.inl (by simp)⟩
  · intro t ht u hu
    have ht : t=(a,b,c) := by simpa using ht
    have hu : u=(a,b,c) := by simpa using hu
    subst t
    subst u
    exact properSplit_conforming_refl a b c

theorem properSplit_distinct_conforming_packet_nonpos (L : Pt →ₗ[ℝ] ℝ) (a b c : Pt)
    (h : ActualProperConeTriangle a b c) (ha : L a≤0) (hb : L b≤0) (hc : L c≤0) :
    ProperConeDistinctConformingSplitPacket L a b c :=
  properSplit_distinct_conforming_packet_neg L a b c (properSplit_distinct_conforming_packet_nonneg (-L) a b c h
    (by simpa using neg_nonneg.mpr ha) (by simpa using neg_nonneg.mpr hb)
    (by simpa using neg_nonneg.mpr hc))

theorem properSplit_distinct_conforming_packet_two_pos (L : Pt →ₗ[ℝ] ℝ) (a b c : Pt)
    (h : ActualProperConeTriangle a b c) (ha : 0<L a) (hb : 0<L b) (hc : L c<0) :
    ProperConeDistinctConformingSplitPacket L a b c := by
  let x := planeEdgeCutPoint L a c
  let y := planeEdgeCutPoint L b c
  obtain ⟨h1,h2,h3⟩ := properSplit_two_pos_children L a b c h ha hb hc
  obtain ⟨hp,hn⟩ := properSplit_two_pos_halfspaces L a b c h ha hb hc
  refine ⟨[(a,b,x),(b,x,y),(c,x,y)],by norm_num,?_,?_,?_,?_,?_,
    properSplit_two_pos_vertex_sets_distinct L a b c h ha hb hc⟩
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl
    · exact h1
    · exact h2
    · exact h3
  · simpa only [coneClipEmittedUnion,coneClipTripleCone,union_empty,union_assoc] using
      (properSplit_two_pos_cover L a b c h ha hb hc).symm
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl
    · left
      intro p hmem
      exact ((congrArg (fun s : Set Pt=>p∈s) hp).mpr (Or.inl hmem)).2
    · left
      intro p hmem
      exact ((congrArg (fun s : Set Pt=>p∈s) hp).mpr (Or.inr hmem)).2
    · right
      intro p hmem
      exact ((congrArg (fun s : Set Pt=>p∈s) hn).mpr hmem).2

  · intro t ht
    have hA : a∈properConeAllowedSignedVertices L {a,b,c} := Or.inl (by simp)
    have hB : b∈properConeAllowedSignedVertices L {a,b,c} := Or.inl (by simp)
    have hC : c∈properConeAllowedSignedVertices L {a,b,c} := Or.inl (by simp)
    have hX : x∈properConeAllowedSignedVertices L {a,b,c} := properSplit_signed_allowed_cut L _ a c (by simp) (by simp) (mul_neg_of_pos_of_neg ha hc)
    have hY : y∈properConeAllowedSignedVertices L {a,b,c} := properSplit_signed_allowed_cut L _ b c (by simp) (by simp) (mul_neg_of_pos_of_neg hb hc)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl
    · exact ⟨hA,hB,hX⟩
    · exact ⟨hB,hX,hY⟩
    · exact ⟨hC,hX,hY⟩

  · intro t ht u hu
    obtain ⟨H1,H2,H3⟩ := properSplit_literal_two_pos_conforming L a b c h ha hb hc
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht hu
    rcases ht with rfl|rfl|rfl <;> rcases hu with rfl|rfl|rfl
    · exact properSplit_conforming_refl _ _ _
    · exact H1
    · exact H2
    · exact properSplit_conforming_symm _ _ _ _ _ _ H1
    · exact properSplit_conforming_refl _ _ _
    · exact H3
    · exact properSplit_conforming_symm _ _ _ _ _ _ H2
    · exact properSplit_conforming_symm _ _ _ _ _ _ H3
    · exact properSplit_conforming_refl _ _ _

theorem properSplit_distinct_conforming_packet_zero (L : Pt →ₗ[ℝ] ℝ) (a b c : Pt)
    (h : ActualProperConeTriangle a b c) (ha : 0<L a) (hb : L b=0) (hc : L c<0) :
    ProperConeDistinctConformingSplitPacket L a b c := by
  let x := planeEdgeCutPoint L a c
  obtain ⟨h1,h2⟩ := properSplit_zero_children L a b c h ha hb hc
  obtain ⟨hp,hn⟩ := properSplit_zero_halfspaces L a b c h ha hb hc
  refine ⟨[(a,b,x),(c,b,x)],by norm_num,?_,?_,?_,?_,?_,
    properSplit_zero_vertex_sets_distinct L a b c h ha hb hc⟩
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl
    · exact h1
    · exact h2
  · simpa only [coneClipEmittedUnion,coneClipTripleCone,union_empty] using
      (properSplit_zero_cover L a b c h ha hb hc).symm
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl
    · left
      intro p hmem
      exact ((congrArg (fun s : Set Pt=>p∈s) hp).mpr hmem).2
    · right
      intro p hmem
      exact ((congrArg (fun s : Set Pt=>p∈s) hn).mpr hmem).2

  · intro t ht
    have hA : a∈properConeAllowedSignedVertices L {a,b,c} := Or.inl (by simp)
    have hB : b∈properConeAllowedSignedVertices L {a,b,c} := Or.inl (by simp)
    have hC : c∈properConeAllowedSignedVertices L {a,b,c} := Or.inl (by simp)
    have hX : x∈properConeAllowedSignedVertices L {a,b,c} := properSplit_signed_allowed_cut L _ a c (by simp) (by simp) (mul_neg_of_pos_of_neg ha hc)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl
    · exact ⟨hA,hB,hX⟩
    · exact ⟨hC,hB,hX⟩

  · intro t ht u hu
    have H := properSplit_literal_zero_conforming L a b c h ha hb hc
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht hu
    rcases ht with rfl|rfl <;> rcases hu with rfl|rfl
    · exact properSplit_conforming_refl _ _ _
    · exact H
    · exact properSplit_conforming_symm _ _ _ _ _ _ H
    · exact properSplit_conforming_refl _ _ _

/-- Every actual proper parent admits a proper finite bilateral split.
This is an exact local cone cover, not a supplied conforming mesh. -/
theorem properSplit_distinct_conforming_packet_all_signs (L : Pt →ₗ[ℝ] ℝ) (a b c : Pt)
    (h : ActualProperConeTriangle a b c) : ProperConeDistinctConformingSplitPacket L a b c := by
  have habc := h
  have hbac := properSplit_triangle_swap_first h
  have hacb := properSplit_triangle_swap_last h
  have hcab := properSplit_triangle_swap_first hacb
  have hbca := properSplit_triangle_swap_last hbac
  have hcba := properSplit_triangle_swap_first hbca
  have hABC := properSplit_distinct_conforming_packet_reorder L a b c a b c rfl rfl
  have hBAC := properSplit_distinct_conforming_packet_reorder L a b c b a c (nonnegativeThreeCone_swap_first a b c)
    (by ext p;simp only [Set.mem_insert_iff,Set.mem_singleton_iff];tauto)
  have hACB := properSplit_distinct_conforming_packet_reorder L a b c a c b (nonnegativeThreeCone_swap_last a b c)
    (by ext p;simp only [Set.mem_insert_iff,Set.mem_singleton_iff];tauto)
  have hCAB := properSplit_distinct_conforming_packet_reorder L a b c c a b (nonnegativeThreeCone_rotate a b c)
    (by ext p;simp only [Set.mem_insert_iff,Set.mem_singleton_iff];tauto)
  have hBCA := properSplit_distinct_conforming_packet_reorder L a b c b c a
    ((nonnegativeThreeCone_rotate b c a).symm)
    (by ext p;simp only [Set.mem_insert_iff,Set.mem_singleton_iff];tauto)
  have hCBA := properSplit_distinct_conforming_packet_reorder L a b c c b a (nonnegativeThreeCone_swap_outer a b c)
    (by ext p;simp only [Set.mem_insert_iff,Set.mem_singleton_iff];tauto)
  rcases lt_trichotomy (L a) 0 with ha|ha|ha <;>
    rcases lt_trichotomy (L b) 0 with hb|hb|hb <;>
    rcases lt_trichotomy (L c) 0 with hc|hc|hc
  all_goals first
    | exact properSplit_distinct_conforming_packet_nonneg L a b c h (by linarith) (by linarith) (by linarith)
    | exact properSplit_distinct_conforming_packet_nonpos L a b c h (by linarith) (by linarith) (by linarith)
    | exact hABC (properSplit_distinct_conforming_packet_two_pos L a b c habc (by linarith) (by linarith) (by linarith))
    | exact hACB (properSplit_distinct_conforming_packet_two_pos L a c b hacb (by linarith) (by linarith) (by linarith))
    | exact hBCA (properSplit_distinct_conforming_packet_two_pos L b c a hbca (by linarith) (by linarith) (by linarith))
    | exact properSplit_distinct_conforming_packet_neg L a b c (properSplit_distinct_conforming_packet_two_pos (-L) a b c habc
        (by simpa using neg_pos.mpr ha) (by simpa using neg_pos.mpr hb) (by simpa using neg_neg_of_pos hc))
    | exact hACB (properSplit_distinct_conforming_packet_neg L a c b (properSplit_distinct_conforming_packet_two_pos (-L) a c b hacb
        (by simpa using neg_pos.mpr ha) (by simpa using neg_pos.mpr hc) (by simpa using neg_neg_of_pos hb)))
    | exact hBCA (properSplit_distinct_conforming_packet_neg L b c a (properSplit_distinct_conforming_packet_two_pos (-L) b c a hbca
        (by simpa using neg_pos.mpr hb) (by simpa using neg_pos.mpr hc) (by simpa using neg_neg_of_pos ha)))
    | exact hABC (properSplit_distinct_conforming_packet_zero L a b c habc (by linarith) (by linarith) (by linarith))
    | exact hBAC (properSplit_distinct_conforming_packet_zero L b a c hbac (by linarith) (by linarith) (by linarith))
    | exact hACB (properSplit_distinct_conforming_packet_zero L a c b hacb (by linarith) (by linarith) (by linarith))
    | exact hCAB (properSplit_distinct_conforming_packet_zero L c a b hcab (by linarith) (by linarith) (by linarith))
    | exact hBCA (properSplit_distinct_conforming_packet_zero L b c a hbca (by linarith) (by linarith) (by linarith))
    | exact hCBA (properSplit_distinct_conforming_packet_zero L c b a hcba (by linarith) (by linarith) (by linarith))

#print axioms properSplit_two_pos_vertex_sets_distinct
#print axioms properSplit_distinct_conforming_packet_two_pos
#print axioms properSplit_distinct_conforming_packet_zero
#print axioms properSplit_distinct_conforming_packet_all_signs
end
end Erdos1084.PaperBCompletion
