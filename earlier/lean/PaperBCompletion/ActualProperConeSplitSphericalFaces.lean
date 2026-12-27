import PaperBCompletion.ActualProperConeSplitIntersections

/-! Exact actual spherical sibling faces: literal minor arcs and vertices,
not only equality of supporting planes or null overlaps. -/
namespace Erdos1084.PaperBCompletion
open Erdos1084.Chain3D Erdos1084.Chain3D.PaperB Set
noncomputable section

theorem sphericalMinorTriangle_zero_edge (u v : Pt) :
    sphericalMinorTriangle u v 0={p:UnitDirections|(p:Pt)∈minorArc u v} := by
  ext p
  constructor
  · rintro ⟨A,B,C,hA,hB,hC,hp⟩
    have he : (p:Pt)=A • u+B • v := by simpa only [smul_zero,add_zero] using hp
    have hn : ‖(p:Pt)‖=1 := by simpa only [Metric.mem_sphere,dist_zero_right] using p.property
    have hs : 0<A+B := by
      by_contra h
      have hle := le_of_not_gt h
      have hA0 : A=0 := by linarith only [hA,hB,hle]
      have hB0 : B=0 := by linarith only [hA,hB,hle]
      rw [hA0,hB0,zero_smul,zero_smul,zero_add] at he
      rw [he,norm_zero] at hn
      norm_num at hn
    refine ⟨A,B,hA,hB,hs,?_⟩
    rw [←he,rayPoint,hn,inv_one,one_smul]
  · rintro ⟨A,B,hA,hB,hs,hp⟩
    change (p:Pt)∈nonnegativeThreeCone u v 0
    rw [hp]
    apply properSplit_rayPoint_cone u v 0
    exact ⟨A,B,0,hA,hB,le_rfl,by simp⟩

theorem sphericalMinorTriangle_zero_vertex (u : Pt) (hu : ‖u‖=1) :
    sphericalMinorTriangle u 0 0={p:UnitDirections|(p:Pt)=u} := by
  ext p
  constructor
  · rintro ⟨A,B,C,hA,hB,hC,hp⟩
    have he : (p:Pt)=A • u := by simpa only [smul_zero,add_zero] using hp
    have hn : ‖(p:Pt)‖=1 := by simpa only [Metric.mem_sphere,dist_zero_right] using p.property
    have H := congrArg norm he
    rw [hn,norm_smul,Real.norm_eq_abs,abs_of_nonneg hA,hu,mul_one] at H
    have h2 : (p:Pt)=u := by simpa only [←H,one_smul] using he
    exact h2
  · intro hp
    have hp' : (p:Pt)=u := hp
    exact ⟨1,0,0,by norm_num,le_rfl,le_rfl,by simpa only [one_smul,smul_zero,add_zero] using hp'⟩

private theorem sphere_common_face (a b c d e f u v w : Pt)
    (H : nonnegativeThreeCone a b c ∩ nonnegativeThreeCone d e f=nonnegativeThreeCone u v w) :
    sphericalMinorTriangle a b c ∩ sphericalMinorTriangle d e f=sphericalMinorTriangle u v w := by
  ext p
  change (p:Pt)∈nonnegativeThreeCone a b c ∩ nonnegativeThreeCone d e f ↔
    (p:Pt)∈nonnegativeThreeCone u v w
  rw [H]

theorem actual_proper_split_two_pos_spherical_common_faces (L : Pt →ₗ[ℝ] ℝ) (a b c : Pt)
    (h : ActualProperConeTriangle a b c) (ha : 0<L a) (hb : 0<L b) (hc : L c<0) :
    let x := planeEdgeCutPoint L a c
    let y := planeEdgeCutPoint L b c
    (sphericalMinorTriangle a b x ∩ sphericalMinorTriangle b x y=
      {p:UnitDirections|(p:Pt)∈minorArc b x}) ∧
    (sphericalMinorTriangle a b x ∩ sphericalMinorTriangle c x y=
      {p:UnitDirections|(p:Pt)=x}) ∧
    (sphericalMinorTriangle b x y ∩ sphericalMinorTriangle c x y=
      {p:UnitDirections|(p:Pt)∈minorArc x y}) := by
  obtain ⟨H1,H2,H3⟩ := actual_proper_split_two_pos_common_faces L a b c h ha hb hc
  have G1 := sphere_common_face _ _ _ _ _ _ _ _ _ H1
  have G2 := sphere_common_face _ _ _ _ _ _ _ _ _ H2
  have G3 := sphere_common_face _ _ _ _ _ _ _ _ _ H3
  rw [sphericalMinorTriangle_zero_edge] at G1 G3
  rw [sphericalMinorTriangle_zero_vertex _
    (planeEdgeCutPoint_norm L a c h.norm_a h.norm_c h.inner_ac ha hc)] at G2
  exact ⟨G1,G2,G3⟩

theorem actual_proper_split_zero_spherical_common_face (L : Pt →ₗ[ℝ] ℝ) (a b c : Pt)
    (h : ActualProperConeTriangle a b c) (ha : 0<L a) (hc : L c<0) :
    let x := planeEdgeCutPoint L a c
    sphericalMinorTriangle a b x ∩ sphericalMinorTriangle c b x=
      {p:UnitDirections|(p:Pt)∈minorArc b x} := by
  have H := sphere_common_face _ _ _ _ _ _ _ _ _
    (actual_proper_split_zero_common_face L a b c h ha hc)
  rwa [sphericalMinorTriangle_zero_edge] at H

#print axioms sphericalMinorTriangle_zero_edge
#print axioms sphericalMinorTriangle_zero_vertex
#print axioms actual_proper_split_two_pos_spherical_common_faces
#print axioms actual_proper_split_zero_spherical_common_face
end
end Erdos1084.PaperBCompletion
