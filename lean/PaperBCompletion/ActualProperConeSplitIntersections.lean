import PaperBCompletion.ActualDartRegionInjectiveCommonFacesLinear
import PaperBCompletion.ActualProperConeSplitSphere

/-! Actual normalized sibling common faces. All cutting points are the
literal symmetric planeEdgeCutPoint; boundaries and zero are retained. -/
namespace Erdos1084.PaperBCompletion
open Erdos1084.Chain3D Erdos1084.Chain3D.PaperB Set
noncomputable section

private theorem cone_rayPoint_first (a b c : Pt) (ha : 0<‖a‖) :
    nonnegativeThreeCone (rayPoint a) b c=nonnegativeThreeCone a b c := by
  simpa only [one_smul,rayPoint] using properSplit_cone_smul a b c (‖a‖⁻¹) 1 1
    (inv_pos.mpr ha) (by norm_num) (by norm_num)

private theorem cone_rayPoint_middle (a b c : Pt) (hb : 0<‖b‖) :
    nonnegativeThreeCone a (rayPoint b) c=nonnegativeThreeCone a b c := by
  simpa only [one_smul,rayPoint] using properSplit_cone_smul a b c 1 (‖b‖⁻¹) 1
    (by norm_num) (inv_pos.mpr hb) (by norm_num)

private theorem cone_rayPoint_last (a b c : Pt) (hc : 0<‖c‖) :
    nonnegativeThreeCone a b (rayPoint c)=nonnegativeThreeCone a b c := by
  simpa only [one_smul,rayPoint] using properSplit_cone_smul a b c 1 1 (‖c‖⁻¹)
    (by norm_num) (by norm_num) (inv_pos.mpr hc)

theorem actual_proper_split_two_pos_common_faces (L : Pt →ₗ[ℝ] ℝ) (a b c : Pt)
    (h : ActualProperConeTriangle a b c) (ha : 0<L a) (hb : 0<L b) (hc : L c<0) :
    let x := planeEdgeCutPoint L a c
    let y := planeEdgeCutPoint L b c
    (nonnegativeThreeCone a b x ∩ nonnegativeThreeCone b x y=nonnegativeThreeCone b x 0) ∧
    (nonnegativeThreeCone a b x ∩ nonnegativeThreeCone c x y=nonnegativeThreeCone x 0 0) ∧
    (nonnegativeThreeCone b x y ∩ nonnegativeThreeCone c x y=nonnegativeThreeCone x y 0) := by
  let x := coneClipCrossing L a c
  let y := coneClipCrossing L b c
  have hx : 0<‖x‖ := (properSplit_li_norm_pos a b x
    (properSplit_li_abx a b c h.independent (-L c) (L a) ha.ne')).2.2
  have hy : 0<‖y‖ := (properSplit_li_norm_pos b x y
    (properSplit_li_bxy a b c h.independent (-L c) (L a) (L b)
      (neg_pos.mpr hc).ne' hb.ne')).2.2
  have H1 := properSplit_common_face_abx_bxy a b c h.independent (-L c) (L a) (L b)
    (neg_pos.mpr hc) ha hb
  have H2 := properSplit_common_face_abx_cxy a b c h.independent (-L c) (L a) (L b)
    (neg_pos.mpr hc) ha hb
  have H3 := properSplit_common_face_bxy_cxy a b c h.independent (-L c) (L a) (L b)
    (neg_pos.mpr hc) ha hb
  change (nonnegativeThreeCone a b (planeEdgeCutPoint L a c) ∩
      nonnegativeThreeCone b (planeEdgeCutPoint L a c) (planeEdgeCutPoint L b c)=
        nonnegativeThreeCone b (planeEdgeCutPoint L a c) 0) ∧ _
  rw [←properSplit_crossing_rayPoint L a c ha hc,←properSplit_crossing_rayPoint L b c hb hc]
  change (nonnegativeThreeCone a b (rayPoint x) ∩ nonnegativeThreeCone b (rayPoint x) (rayPoint y)=
      nonnegativeThreeCone b (rayPoint x) 0) ∧
    (nonnegativeThreeCone a b (rayPoint x) ∩ nonnegativeThreeCone c (rayPoint x) (rayPoint y)=
      nonnegativeThreeCone (rayPoint x) 0 0) ∧
    (nonnegativeThreeCone b (rayPoint x) (rayPoint y) ∩ nonnegativeThreeCone c (rayPoint x) (rayPoint y)=
      nonnegativeThreeCone (rayPoint x) (rayPoint y) 0)
  simp only [cone_rayPoint_first x _ _ hx,cone_rayPoint_middle _ x _ hx,
    cone_rayPoint_last _ _ x hx,cone_rayPoint_middle _ y _ hy,cone_rayPoint_last _ _ y hy]
  exact ⟨H1,H2,H3⟩

theorem actual_proper_split_zero_common_face (L : Pt →ₗ[ℝ] ℝ) (a b c : Pt)
    (h : ActualProperConeTriangle a b c) (ha : 0<L a) (hc : L c<0) :
    let x := planeEdgeCutPoint L a c
    nonnegativeThreeCone a b x ∩ nonnegativeThreeCone c b x=nonnegativeThreeCone b x 0 := by
  let x := coneClipCrossing L a c
  have hx : 0<‖x‖ := (properSplit_li_norm_pos a b x
    (properSplit_li_abx a b c h.independent (-L c) (L a) ha.ne')).2.2
  have H := properSplit_common_face_zero a b c h.independent (-L c) (L a) (neg_pos.mpr hc) ha
  change nonnegativeThreeCone a b (planeEdgeCutPoint L a c) ∩
    nonnegativeThreeCone c b (planeEdgeCutPoint L a c)=nonnegativeThreeCone b (planeEdgeCutPoint L a c) 0
  rw [←properSplit_crossing_rayPoint L a c ha hc]
  change nonnegativeThreeCone a b (rayPoint x) ∩
    nonnegativeThreeCone c b (rayPoint x)=nonnegativeThreeCone b (rayPoint x) 0
  simp only [cone_rayPoint_last _ _ x hx,cone_rayPoint_middle _ x _ hx]
  exact H

#print axioms actual_proper_split_two_pos_common_faces
#print axioms actual_proper_split_zero_common_face
end
end Erdos1084.PaperBCompletion
