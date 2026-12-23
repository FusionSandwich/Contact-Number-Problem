import PaperBCompletion.ActualProperConeSplit
import PaperBCompletion.ActualConeClipEmitterCore

/-! A finite proper-only bilateral split packet. All weak-sign parents stay
once; mixed parents give two or three independent normalized children. -/
namespace Erdos1084.PaperBCompletion
open Erdos1084.Chain3D Erdos1084.Chain3D.PaperB Set
open scoped RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 700000
set_option maxRecDepth 4096

def ProperConeSplitPacket (L : Pt →ₗ[ℝ] ℝ) (a b c : Pt) : Prop :=
  ∃ts : List (Pt×Pt×Pt),ts.length≤3 ∧
    (∀t∈ts,ActualProperConeTriangle t.1 t.2.1 t.2.2) ∧
    coneClipEmittedUnion ts=nonnegativeThreeCone a b c ∧
    (∀t∈ts,coneClipTripleCone t⊆{p | 0≤L p} ∨ coneClipTripleCone t⊆{p | L p≤0})

theorem properSplit_triangle_swap_first {a b c : Pt} (h : ActualProperConeTriangle a b c) :
    ActualProperConeTriangle b a c :=
  ⟨h.norm_b,h.norm_a,h.norm_c,properSplit_li_swap_first a b c h.independent,
    by simpa only [real_inner_comm b a] using h.inner_ab,h.inner_bc,h.inner_ac⟩

theorem properSplit_triangle_swap_last {a b c : Pt} (h : ActualProperConeTriangle a b c) :
    ActualProperConeTriangle a c b :=
  ⟨h.norm_a,h.norm_c,h.norm_b,properSplit_li_swap_last a b c h.independent,
    h.inner_ac,h.inner_ab,by simpa only [real_inner_comm c b] using h.inner_bc⟩

theorem properSplit_packet_reorder (L : Pt →ₗ[ℝ] ℝ) (a b c d e f : Pt)
    (he : nonnegativeThreeCone a b c=nonnegativeThreeCone d e f)
    (h : ProperConeSplitPacket L d e f) : ProperConeSplitPacket L a b c := by
  simpa only [ProperConeSplitPacket,he] using h

theorem properSplit_packet_neg (L : Pt →ₗ[ℝ] ℝ) (a b c : Pt)
    (h : ProperConeSplitPacket (-L) a b c) : ProperConeSplitPacket L a b c := by
  obtain ⟨ts,hlen,hproper,hcover,hside⟩ := h
  refine ⟨ts,hlen,hproper,hcover,?_⟩
  intro t ht
  rcases hside t ht with H|H
  · right
    simpa only [LinearMap.neg_apply,neg_nonneg] using H
  · left
    simpa only [LinearMap.neg_apply,neg_nonpos] using H

theorem properSplit_packet_nonneg (L : Pt →ₗ[ℝ] ℝ) (a b c : Pt)
    (h : ActualProperConeTriangle a b c) (ha : 0≤L a) (hb : 0≤L b) (hc : 0≤L c) :
    ProperConeSplitPacket L a b c := by
  refine ⟨[(a,b,c)],by norm_num,?_,?_,?_⟩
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

theorem properSplit_packet_nonpos (L : Pt →ₗ[ℝ] ℝ) (a b c : Pt)
    (h : ActualProperConeTriangle a b c) (ha : L a≤0) (hb : L b≤0) (hc : L c≤0) :
    ProperConeSplitPacket L a b c :=
  properSplit_packet_neg L a b c (properSplit_packet_nonneg (-L) a b c h
    (by simpa using neg_nonneg.mpr ha) (by simpa using neg_nonneg.mpr hb)
    (by simpa using neg_nonneg.mpr hc))

theorem properSplit_packet_two_pos (L : Pt →ₗ[ℝ] ℝ) (a b c : Pt)
    (h : ActualProperConeTriangle a b c) (ha : 0<L a) (hb : 0<L b) (hc : L c<0) :
    ProperConeSplitPacket L a b c := by
  let x := planeEdgeCutPoint L a c
  let y := planeEdgeCutPoint L b c
  obtain ⟨h1,h2,h3⟩ := properSplit_two_pos_children L a b c h ha hb hc
  obtain ⟨hp,hn⟩ := properSplit_two_pos_halfspaces L a b c h ha hb hc
  refine ⟨[(a,b,x),(b,x,y),(c,x,y)],by norm_num,?_,?_,?_⟩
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

theorem properSplit_packet_zero (L : Pt →ₗ[ℝ] ℝ) (a b c : Pt)
    (h : ActualProperConeTriangle a b c) (ha : 0<L a) (hb : L b=0) (hc : L c<0) :
    ProperConeSplitPacket L a b c := by
  let x := planeEdgeCutPoint L a c
  obtain ⟨h1,h2⟩ := properSplit_zero_children L a b c h ha hb hc
  obtain ⟨hp,hn⟩ := properSplit_zero_halfspaces L a b c h ha hb hc
  refine ⟨[(a,b,x),(c,b,x)],by norm_num,?_,?_,?_⟩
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

/-- Every actual proper parent admits a proper finite bilateral split.
This is an exact local cone cover, not a supplied conforming mesh. -/
theorem properSplit_packet_all_signs (L : Pt →ₗ[ℝ] ℝ) (a b c : Pt)
    (h : ActualProperConeTriangle a b c) : ProperConeSplitPacket L a b c := by
  have habc := h
  have hbac := properSplit_triangle_swap_first h
  have hacb := properSplit_triangle_swap_last h
  have hcab := properSplit_triangle_swap_first hacb
  have hbca := properSplit_triangle_swap_last hbac
  have hcba := properSplit_triangle_swap_first hbca
  have hABC := properSplit_packet_reorder L a b c a b c rfl
  have hBAC := properSplit_packet_reorder L a b c b a c (nonnegativeThreeCone_swap_first a b c)
  have hACB := properSplit_packet_reorder L a b c a c b (nonnegativeThreeCone_swap_last a b c)
  have hCAB := properSplit_packet_reorder L a b c c a b (nonnegativeThreeCone_rotate a b c)
  have hBCA := properSplit_packet_reorder L a b c b c a
    ((nonnegativeThreeCone_rotate b c a).symm)
  have hCBA := properSplit_packet_reorder L a b c c b a (nonnegativeThreeCone_swap_outer a b c)
  rcases lt_trichotomy (L a) 0 with ha|ha|ha <;>
    rcases lt_trichotomy (L b) 0 with hb|hb|hb <;>
    rcases lt_trichotomy (L c) 0 with hc|hc|hc
  all_goals first
    | exact properSplit_packet_nonneg L a b c h (by linarith) (by linarith) (by linarith)
    | exact properSplit_packet_nonpos L a b c h (by linarith) (by linarith) (by linarith)
    | exact hABC (properSplit_packet_two_pos L a b c habc (by linarith) (by linarith) (by linarith))
    | exact hACB (properSplit_packet_two_pos L a c b hacb (by linarith) (by linarith) (by linarith))
    | exact hBCA (properSplit_packet_two_pos L b c a hbca (by linarith) (by linarith) (by linarith))
    | exact properSplit_packet_neg L a b c (properSplit_packet_two_pos (-L) a b c habc
        (by simpa using neg_pos.mpr ha) (by simpa using neg_pos.mpr hb) (by simpa using neg_neg_of_pos hc))
    | exact hACB (properSplit_packet_neg L a c b (properSplit_packet_two_pos (-L) a c b hacb
        (by simpa using neg_pos.mpr ha) (by simpa using neg_pos.mpr hc) (by simpa using neg_neg_of_pos hb)))
    | exact hBCA (properSplit_packet_neg L b c a (properSplit_packet_two_pos (-L) b c a hbca
        (by simpa using neg_pos.mpr hb) (by simpa using neg_pos.mpr hc) (by simpa using neg_neg_of_pos ha)))
    | exact hABC (properSplit_packet_zero L a b c habc (by linarith) (by linarith) (by linarith))
    | exact hBAC (properSplit_packet_zero L b a c hbac (by linarith) (by linarith) (by linarith))
    | exact hACB (properSplit_packet_zero L a c b hacb (by linarith) (by linarith) (by linarith))
    | exact hCAB (properSplit_packet_zero L c a b hcab (by linarith) (by linarith) (by linarith))
    | exact hBCA (properSplit_packet_zero L b c a hbca (by linarith) (by linarith) (by linarith))
    | exact hCBA (properSplit_packet_zero L c b a hcba (by linarith) (by linarith) (by linarith))

#print axioms properSplit_packet_two_pos
#print axioms properSplit_packet_zero
#print axioms properSplit_packet_all_signs
end
end Erdos1084.PaperBCompletion
