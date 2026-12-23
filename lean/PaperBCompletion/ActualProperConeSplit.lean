import PaperBCompletion.ActualProperConeSplitGeometry

/-! Bilateral proper cuts with actual symmetric normalized cutting points.
Closed halfspaces include their common edge. No conformance or Euler premise. -/
namespace Erdos1084.PaperBCompletion
open Erdos1084.Chain3D Erdos1084.Chain3D.PaperB Set
open scoped RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 400000
set_option maxRecDepth 4096

theorem properSplit_crossing_rayPoint (L : Pt →ₗ[ℝ] ℝ) (a c : Pt)
    (ha : 0<L a) (hc : L c<0) :
    rayPoint (coneClipCrossing L a c)=planeEdgeCutPoint L a c := by
  rw [planeEdgeCutPoint,planeEdgeCutVector_pos_neg L a c ha hc]
  rfl

theorem properSplit_parent_generators (a b c : Pt) :
    a∈nonnegativeThreeCone a b c ∧ b∈nonnegativeThreeCone a b c ∧
      c∈nonnegativeThreeCone a b c := by
  refine ⟨⟨1,0,0,by norm_num,by norm_num,by norm_num,by simp⟩,
    ⟨0,1,0,by norm_num,by norm_num,by norm_num,by simp⟩,
    ⟨0,0,1,by norm_num,by norm_num,by norm_num,by simp⟩⟩

theorem properSplit_crossings_parent (L : Pt →ₗ[ℝ] ℝ) (a b c : Pt)
    (ha : 0<L a) (hb : 0<L b) (hc : L c<0) :
    coneClipCrossing L a c∈nonnegativeThreeCone a b c ∧
      coneClipCrossing L b c∈nonnegativeThreeCone a b c := by
  exact ⟨⟨-L c,0,L a,(neg_pos.mpr hc).le,le_rfl,ha.le,by simp [coneClipCrossing]⟩,
    ⟨0,-L c,L b,le_rfl,(neg_pos.mpr hc).le,hb.le,by simp [coneClipCrossing]⟩⟩

theorem properSplit_two_pos_children (L : Pt →ₗ[ℝ] ℝ) (a b c : Pt)
    (h : ActualProperConeTriangle a b c) (ha : 0<L a) (hb : 0<L b) (hc : L c<0) :
    ActualProperConeTriangle a b (planeEdgeCutPoint L a c) ∧
    ActualProperConeTriangle b (planeEdgeCutPoint L a c) (planeEdgeCutPoint L b c) ∧
    ActualProperConeTriangle c (planeEdgeCutPoint L a c) (planeEdgeCutPoint L b c) := by
  obtain ⟨hpa,hpb,hpc⟩ := properSplit_parent_generators a b c
  obtain ⟨hpx,hpy⟩ := properSplit_crossings_parent L a b c ha hb hc
  have h1 := properSplit_normalized_child a b c a b (coneClipCrossing L a c) h
    hpa hpb hpx (properSplit_li_abx a b c h.independent (-L c) (L a) ha.ne')
  have h2 := properSplit_normalized_child a b c b (coneClipCrossing L a c)
    (coneClipCrossing L b c) h hpb hpx hpy
    (properSplit_li_bxy a b c h.independent (-L c) (L a) (L b) (neg_pos.mpr hc).ne' hb.ne')
  have h3 := properSplit_normalized_child a b c c (coneClipCrossing L a c)
    (coneClipCrossing L b c) h hpc hpx hpy
    (properSplit_li_cxy a b c h.independent (-L c) (L a) (L b) (neg_pos.mpr hc).ne')
  simp only [properSplit_rayPoint_unit a h.norm_a,properSplit_rayPoint_unit b h.norm_b,
    properSplit_rayPoint_unit c h.norm_c,properSplit_crossing_rayPoint L a c ha hc,
    properSplit_crossing_rayPoint L b c hb hc] at h1 h2 h3
  exact ⟨h1,h2,h3⟩

theorem properSplit_two_pos_halfspaces (L : Pt →ₗ[ℝ] ℝ) (a b c : Pt)
    (h : ActualProperConeTriangle a b c) (ha : 0<L a) (hb : 0<L b) (hc : L c<0) :
    (nonnegativeThreeCone a b c ∩ {p | 0≤L p}=
      nonnegativeThreeCone a b (planeEdgeCutPoint L a c) ∪
      nonnegativeThreeCone b (planeEdgeCutPoint L a c) (planeEdgeCutPoint L b c)) ∧
    (nonnegativeThreeCone a b c ∩ {p | L p≤0}=
      nonnegativeThreeCone c (planeEdgeCutPoint L a c) (planeEdgeCutPoint L b c)) := by
  let x := coneClipCrossing L a c
  let y := coneClipCrossing L b c
  have hli1 := properSplit_li_abx a b c h.independent (-L c) (L a) ha.ne'
  have hli2 := properSplit_li_bxy a b c h.independent (-L c) (L a) (L b)
    (neg_pos.mpr hc).ne' hb.ne'
  have hli3 := properSplit_li_cxy a b c h.independent (-L c) (L a) (L b)
    (neg_pos.mpr hc).ne'
  have hn1 := properSplit_normalized_cone a b x hli1
  have hn2 := properSplit_normalized_cone b x y hli2
  have hn3 := properSplit_normalized_cone c x y hli3
  dsimp only [x,y] at hn1 hn2 hn3
  simp only [properSplit_rayPoint_unit a h.norm_a,properSplit_rayPoint_unit b h.norm_b,
    properSplit_rayPoint_unit c h.norm_c,properSplit_crossing_rayPoint L a c ha hc,
    properSplit_crossing_rayPoint L b c hb hc] at hn1 hn2 hn3
  refine ⟨?_,?_⟩
  · rw [nonnegativeThreeCone_clip_two_pos L a b c ha hb hc,hn1,hn2]
  · have H := nonnegativeThreeCone_clip_one_pos (-L) c a b
      (by simpa using neg_pos.mpr hc) (by simpa using neg_neg_of_pos ha)
      (by simpa using neg_neg_of_pos hb)
    rw [←nonnegativeThreeCone_rotate a b c,coneClipCrossing_neg_reverse L a c,
      coneClipCrossing_neg_reverse L b c] at H
    simpa only [LinearMap.neg_apply,neg_nonneg,hn3] using H

theorem properSplit_two_pos_cover (L : Pt →ₗ[ℝ] ℝ) (a b c : Pt)
    (h : ActualProperConeTriangle a b c) (ha : 0<L a) (hb : 0<L b) (hc : L c<0) :
    nonnegativeThreeCone a b c=
      (nonnegativeThreeCone a b (planeEdgeCutPoint L a c) ∪
       nonnegativeThreeCone b (planeEdgeCutPoint L a c) (planeEdgeCutPoint L b c)) ∪
       nonnegativeThreeCone c (planeEdgeCutPoint L a c) (planeEdgeCutPoint L b c) := by
  obtain ⟨hp,hn⟩ := properSplit_two_pos_halfspaces L a b c h ha hb hc
  rw [←hp,←hn]
  ext p
  simp only [mem_union,mem_inter_iff,mem_setOf_eq]
  constructor
  · intro hmem
    rcases le_total 0 (L p) with H|H
    · exact Or.inl ⟨hmem,H⟩
    · exact Or.inr ⟨hmem,H⟩
  · rintro (⟨H,_⟩|⟨H,_⟩) <;> exact H

theorem properSplit_zero_children (L : Pt →ₗ[ℝ] ℝ) (a b c : Pt)
    (h : ActualProperConeTriangle a b c) (ha : 0<L a) (hb : L b=0) (hc : L c<0) :
    ActualProperConeTriangle a b (planeEdgeCutPoint L a c) ∧
    ActualProperConeTriangle c b (planeEdgeCutPoint L a c) := by
  obtain ⟨hpa,hpb,hpc⟩ := properSplit_parent_generators a b c
  have hpx : coneClipCrossing L a c∈nonnegativeThreeCone a b c :=
    ⟨-L c,0,L a,(neg_pos.mpr hc).le,le_rfl,ha.le,by simp [coneClipCrossing]⟩
  have h1 := properSplit_normalized_child a b c a b (coneClipCrossing L a c) h
    hpa hpb hpx (properSplit_li_abx a b c h.independent (-L c) (L a) ha.ne')
  have h2 := properSplit_normalized_child a b c c b (coneClipCrossing L a c) h
    hpc hpb hpx (properSplit_li_cbx a b c h.independent (-L c) (L a) (neg_pos.mpr hc).ne')
  simp only [properSplit_rayPoint_unit a h.norm_a,properSplit_rayPoint_unit b h.norm_b,
    properSplit_rayPoint_unit c h.norm_c,properSplit_crossing_rayPoint L a c ha hc] at h1 h2
  exact ⟨h1,h2⟩

theorem properSplit_zero_halfspaces (L : Pt →ₗ[ℝ] ℝ) (a b c : Pt)
    (h : ActualProperConeTriangle a b c) (ha : 0<L a) (hb : L b=0) (hc : L c<0) :
    (nonnegativeThreeCone a b c ∩ {p | 0≤L p}=
      nonnegativeThreeCone a b (planeEdgeCutPoint L a c)) ∧
    (nonnegativeThreeCone a b c ∩ {p | L p≤0}=
      nonnegativeThreeCone c b (planeEdgeCutPoint L a c)) := by
  have hn1 := properSplit_normalized_cone a b (coneClipCrossing L a c)
    (properSplit_li_abx a b c h.independent (-L c) (L a) ha.ne')
  have hn2 := properSplit_normalized_cone c b (coneClipCrossing L a c)
    (properSplit_li_cbx a b c h.independent (-L c) (L a) (neg_pos.mpr hc).ne')
  simp only [properSplit_rayPoint_unit a h.norm_a,properSplit_rayPoint_unit b h.norm_b,
    properSplit_rayPoint_unit c h.norm_c,properSplit_crossing_rayPoint L a c ha hc] at hn1 hn2
  exact ⟨(nonnegativeThreeCone_clip_pos_zero_neg L a b c ha hb hc).trans hn1.symm,
    (nonnegativeThreeCone_clip_neg_zero_pos L a b c ha hb hc).trans hn2.symm⟩

theorem properSplit_zero_cover (L : Pt →ₗ[ℝ] ℝ) (a b c : Pt)
    (h : ActualProperConeTriangle a b c) (ha : 0<L a) (hb : L b=0) (hc : L c<0) :
    nonnegativeThreeCone a b c=
      nonnegativeThreeCone a b (planeEdgeCutPoint L a c) ∪
      nonnegativeThreeCone c b (planeEdgeCutPoint L a c) := by
  obtain ⟨hp,hn⟩ := properSplit_zero_halfspaces L a b c h ha hb hc
  rw [←hp,←hn]
  ext p
  simp only [mem_union,mem_inter_iff,mem_setOf_eq]
  constructor
  · intro hmem
    rcases le_total 0 (L p) with H|H
    · exact Or.inl ⟨hmem,H⟩
    · exact Or.inr ⟨hmem,H⟩
  · rintro (⟨H,_⟩|⟨H,_⟩) <;> exact H

#print axioms properSplit_two_pos_children
#print axioms properSplit_two_pos_halfspaces
#print axioms properSplit_two_pos_cover
#print axioms properSplit_zero_children
#print axioms properSplit_zero_cover
end
end Erdos1084.PaperBCompletion
